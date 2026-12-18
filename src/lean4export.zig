//! lean4export NDJSON parsing.

const std = @import("std");
const Allocator = std.mem.Allocator;
const Environment = @import("environment.zig");
const Name = Environment.Name;
const Level = Environment.Level;
const BinderInfo = Environment.BinderInfo;
const Binder = Environment.Binder;
const ExpressionNode = Environment.ExpressionNode;
const ReducibilityHints = Environment.ReducibilityHints;
const QuotientKind = Environment.QuotientKind;
const InductiveType = Environment.InductiveType;
const Constructor = Environment.Constructor;
const Recursor = Environment.Recursor;
const RecursorRule = Environment.RecursorRule;
const Declaration = Environment.Declaration;
const DeclarationKind = Environment.DeclarationKind;
const zero_level = Environment.zero_level;

/// Errors while parsing an export. This is the parse contract:
/// main maps Invalid to reject and the rest to decline. Builder
/// helpers below declare narrower sets where they cannot produce
/// every variant.
pub const Error = error{
    /// The input is malformed or ill-formed.
    Invalid,
    /// The input is well-formed but beyond this checker.
    Unsupported,
    OutOfMemory,
};

// Parsing is typed: `LineSchema` is the schema and std.json generates the
// parser at comptime. Each line is parsed into a scratch arena reset
// per line, then converted into the node graph.
/// Parse lean4export NDJSON (format 3.1.0) into names, levels,
/// expressions and declarations.
pub fn parse(alloc: Allocator, src: []const u8) Error!Environment {
    var builder = Builder.init(alloc, src);
    try builder.seedPredefined();

    var scratch = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer scratch.deinit();

    var format_version: []const u8 = "";
    var lean_version: []const u8 = "";
    var seen_meta = false;
    var seen_any = false;

    var lines = std.mem.splitScalar(u8, src, '\n');
    while (lines.next()) |raw| {
        const text = std.mem.trim(u8, raw, " \t\r");
        if (text.len == 0) continue;
        try checkValueDepth(text);

        _ = scratch.reset(.retain_capacity);
        const line = std.json.parseFromSliceLeaky(
            LineSchema,
            scratch.allocator(),
            text,
            .{},
        ) catch |err| switch (err) {
            // Unknown shapes are declined, never silently ignored.
            error.UnknownField, error.InvalidEnumTag => return error.Unsupported,
            error.OutOfMemory => return error.OutOfMemory,
            error.ValueTooLong => return error.Unsupported,
            else => return error.Invalid,
        };
        if (line.payloadCount() != 1) return error.Invalid;

        if (line.meta) |meta| {
            if (seen_any or line.in != null or line.il != null or
                line.ie != null) return error.Invalid;
            format_version = try builder.keepString(meta.format.version);
            if (!std.mem.startsWith(u8, format_version, "3."))
                return error.Unsupported;
            lean_version = try builder.keepString(meta.lean.version);
            seen_meta = true;
        } else if (line.in) |index| {
            if (line.il != null or line.ie != null) return error.Invalid;
            try builder.addName(index, &line);
        } else if (line.il) |index| {
            if (line.ie != null) return error.Invalid;
            try builder.addLevel(index, &line);
        } else if (line.ie) |index| {
            try builder.addExpression(index, &line);
        } else {
            try builder.addDeclaration(&line);
        }
        seen_any = true;
    }
    if (!seen_meta) return error.Unsupported;

    return .{
        .names = builder.names.items,
        .levels = builder.levels.items,
        .expressions = builder.expressions.items,
        .declarations = builder.declarations.items,
        .format_version = format_version,
        .lean_version = lean_version,
    };
}

const meta_line =
    \\{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"x","version":"4.36.0"}}}
    \\
;

test parse {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const environment = try parse(arena.allocator(), meta_line ++
        \\{"in":1,"str":{"pre":0,"str":"basicDef"}}
        \\{"il":1,"succ":0}
        \\{"ie":0,"sort":1}
        \\{"ie":1,"sort":0}
        \\{"def":{"all":[1],"hints":"opaque","levelParams":[],"name":1,"safety":"safe","type":0,"value":1}}
        \\
    );
    try std.testing.expectEqual(@as(usize, 1), environment.declarations.len);
    try std.testing.expectEqual(@as(usize, 2), environment.expressions.len);
    try std.testing.expectEqual(DeclarationKind.definition, std.meta.activeTag(environment.declarations[0]));
}

test "parse rejects a duplicate index" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    try std.testing.expectError(error.Invalid, parse(arena.allocator(), meta_line ++
        \\{"ie":0,"sort":0}
        \\{"ie":0,"sort":0}
        \\
    ));
}

test "parse rejects a dangling reference" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    try std.testing.expectError(error.Invalid, parse(arena.allocator(), meta_line ++
        \\{"ie":0,"app":{"fn":9,"arg":9}}
        \\
    ));
}

test "renamed duplicate declaration collides" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    try std.testing.expectError(
        error.Invalid,
        parse(arena.allocator(), meta_line ++
            \\{"in":1,"str":{"pre":0,"str":"dup"}}
            \\{"in":2,"str":{"pre":0,"str":"dup"}}
            \\{"ie":0,"sort":0}
            \\{"def":{"all":[1],"hints":"opaque","levelParams":[],"name":1,"safety":"safe","type":0,"value":0}}
            \\{"def":{"all":[2],"hints":"opaque","levelParams":[],"name":2,"safety":"safe","type":0,"value":0}}
            \\
        ),
    );
}

test "unknown declaration kind declines, not rejects" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    try std.testing.expectError(
        error.Unsupported,
        parse(arena.allocator(), meta_line ++
            \\{"futureDecl":{"name":1}}
            \\
        ),
    );
}

test "escaped name strings survive the scratch reset" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const environment = try parse(arena.allocator(), meta_line ++
        \\{"in":1,"str":{"pre":0,"str":"aé"}}
        \\{"in":2,"str":{"pre":0,"str":"plain"}}
        \\
    );
    try std.testing.expectEqualStrings("a\xc3\xa9", environment.names[1].string.string);
    try std.testing.expectEqualStrings("plain", environment.names[2].string.string);
}

test "deeply nested hints value declines instead of overflowing" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const deep = "{\"def\":{\"all\":[],\"hints\":" ++ @as([300]u8, @splat('[')) ++ @as([300]u8, @splat(']')) ++
        ",\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":0}}\n";
    try std.testing.expectError(
        error.Unsupported,
        parse(arena.allocator(), meta_line ++ deep),
    );
}

test "names are interned: same components, same pointer" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    // Foo.bar defined twice under different indices is one name;
    // Bar.bar and Foo.1 are different names.
    const environment = try parse(arena.allocator(), meta_line ++
        \\{"in":1,"str":{"pre":0,"str":"Foo"}}
        \\{"in":2,"str":{"pre":1,"str":"bar"}}
        \\{"in":3,"str":{"pre":1,"str":"bar"}}
        \\{"in":4,"str":{"pre":0,"str":"Bar"}}
        \\{"in":5,"str":{"pre":4,"str":"bar"}}
        \\{"in":6,"num":{"pre":1,"i":1}}
        \\
    );
    try std.testing.expectEqual(environment.names[2], environment.names[3]);
    try std.testing.expect(environment.names[2] != environment.names[5]);
    try std.testing.expect(environment.names[2] != environment.names[6]);
    try std.testing.expectEqual(environment.names[1], environment.names[2].string.prefix);
}

test "metadata expressions alias the inner expression" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const environment = try parse(arena.allocator(), meta_line ++
        \\{"ie":0,"sort":0}
        \\{"ie":1,"mdata":{"expr":0,"data":{"kind":"note"}}}
        \\
    );
    try std.testing.expectEqual(environment.expressions[0], environment.expressions[1]);
}

test "binder info converts from export spelling" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    // fun [inst : Prop] => inst, with an instance-implicit binder.
    const environment = try parse(arena.allocator(), meta_line ++
        \\{"in":1,"str":{"pre":0,"str":"inst"}}
        \\{"ie":0,"sort":0}
        \\{"bvar":0,"ie":1}
        \\{"ie":2,"lam":{"binderInfo":"instImplicit","body":1,"name":1,"type":0}}
        \\
    );
    try std.testing.expectEqual(
        BinderInfo.instance_implicit,
        environment.expressions[2].lambda.binder_info,
    );
}

test "parse rejects a repeated level parameter" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    // universe u u in one declaration
    try std.testing.expectError(error.Invalid, parse(arena.allocator(), meta_line ++
        \\{"in":1,"str":{"pre":0,"str":"f"}}
        \\{"in":2,"str":{"pre":0,"str":"u"}}
        \\{"ie":0,"sort":0}
        \\{"def":{"all":[1],"hints":"opaque","levelParams":[2,2],"name":1,"safety":"safe","type":0,"value":0}}
        \\
    ));
}

test "parse rejects a malformed natural literal" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    try std.testing.expectError(error.Invalid, parse(arena.allocator(), meta_line ++
        \\{"ie":0,"natVal":"12a3"}
        \\
    ));
}

test "parse reads a natural literal" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const environment = try parse(arena.allocator(), meta_line ++
        \\{"ie":0,"natVal":"123"}
        \\
    );
    try std.testing.expectEqualStrings("123", environment.expressions[0].natural_literal);
}

test "parse a theorem and a definition in declaration order" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    // theorem trivial : Prop := Prop
    // def alsoTrivial : Prop := Prop
    const environment = try parse(arena.allocator(), meta_line ++
        \\{"in":1,"str":{"pre":0,"str":"trivial"}}
        \\{"ie":0,"sort":0}
        \\{"thm":{"all":[1],"levelParams":[],"name":1,"type":0,"value":0}}
        \\{"in":2,"str":{"pre":0,"str":"alsoTrivial"}}
        \\{"def":{"all":[2],"hints":{"regular":1},"levelParams":[],"name":2,"safety":"safe","type":0,"value":0}}
        \\
    );
    try std.testing.expectEqual(@as(usize, 1), environment.declarationCount(.theorem));
    try std.testing.expectEqual(@as(usize, 1), environment.declarationCount(.definition));
    try std.testing.expectEqualStrings("trivial", environment.declarations[0].name().string.string);
    try std.testing.expectEqual(
        ReducibilityHints{ .regular = 1 },
        environment.declarations[1].definition.reducibility_hints,
    );
}

test "parse an inductive declaration with its recursor" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    // inductive Empty : Type, with Empty.rec.{u}
    const environment = try parse(arena.allocator(), meta_line ++
        \\{"in":1,"str":{"pre":0,"str":"Empty"}}
        \\{"il":1,"succ":0}
        \\{"ie":0,"sort":1}
        \\{"in":2,"str":{"pre":1,"str":"rec"}}
        \\{"in":3,"str":{"pre":0,"str":"u"}}
        \\{"inductive":{"ctors":[],"recs":[{"all":[1],"isUnsafe":false,"k":false,"levelParams":[3],"name":2,"numIndices":0,"numMinors":0,"numMotives":1,"numParams":0,"rules":[],"type":0}],"types":[{"all":[1],"ctors":[],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}
        \\
    );
    const inductive = environment.declarations[0].inductive;
    try std.testing.expectEqual(@as(usize, 1), inductive.types.len);
    try std.testing.expectEqualStrings("Empty", inductive.types[0].name.string.string);
    try std.testing.expectEqual(@as(usize, 0), inductive.constructors.len);
    try std.testing.expectEqual(@as(usize, 1), inductive.recursors.len);
    try std.testing.expectEqual(@as(u32, 1), inductive.recursors[0].number_of_motives);
    try std.testing.expectEqual(inductive.types[0].name, environment.declarations[0].name());
}

const SafetySchema = enum { unsafe, safe, partial };

// Tag names are dictated by the export format; convert to the
// internal type when building nodes.
const BinderInfoSchema = enum {
    default,
    implicit,
    strictImplicit,
    instImplicit,

    fn toBinderInfo(self: BinderInfoSchema) BinderInfo {
        return switch (self) {
            .default => .default,
            .implicit => .implicit,
            .strictImplicit => .strict_implicit,
            .instImplicit => .instance_implicit,
        };
    }
};

// Tag names are dictated by the export format; convert to the
// internal type when building nodes.
const QuotientKindSchema = enum {
    type,
    ctor,
    lift,
    ind,

    fn toQuotientKind(self: QuotientKindSchema) QuotientKind {
        return switch (self) {
            .type => .type,
            .ctor => .constructor,
            .lift => .lift,
            .ind => .induction,
        };
    }
};

const NameStringSchema = struct { pre: u32, str: []const u8 };
const NameNumberSchema = struct { pre: u32, i: u32 };
const ConstantSchema = struct { name: u32, us: []const u32 };
const ApplicationSchema = struct { @"fn": u32, arg: u32 };
const BinderSchema = struct {
    name: u32,
    type: u32,
    body: u32,
    binderInfo: BinderInfoSchema,
};

const LetSchema = struct {
    name: u32,
    type: u32,
    value: u32,
    body: u32,
    nondep: bool,
};

const ProjectionSchema = struct { typeName: u32, idx: u32, @"struct": u32 };
const MetadataSchema = struct { expr: u32, data: std.json.Value };
const AxiomSchema = struct {
    name: u32,
    levelParams: []const u32,
    type: u32,
    isUnsafe: bool,
};

const DefinitionSchema = struct {
    name: u32,
    levelParams: []const u32,
    type: u32,
    value: u32,
    hints: std.json.Value,
    safety: SafetySchema,
    all: []const u32,
};

const TheoremSchema = struct {
    name: u32,
    levelParams: []const u32,
    type: u32,
    value: u32,
    all: []const u32,
};

const OpaqueSchema = struct {
    name: u32,
    levelParams: []const u32,
    type: u32,
    value: u32,
    isUnsafe: bool,
    all: []const u32,
};

const QuotientSchema = struct {
    name: u32,
    levelParams: []const u32,
    type: u32,
    kind: QuotientKindSchema,
};

const InductiveTypeSchema = struct {
    name: u32,
    levelParams: []const u32,
    type: u32,
    numParams: u32,
    numIndices: u32,
    all: []const u32,
    ctors: []const u32,
    numNested: u32,
    isRec: bool,
    isUnsafe: bool,
    isReflexive: bool,
};

const ConstructorSchema = struct {
    name: u32,
    levelParams: []const u32,
    type: u32,
    induct: u32,
    cidx: u32,
    numParams: u32,
    numFields: u32,
    isUnsafe: bool,
};

const RecursorRuleSchema = struct { ctor: u32, nfields: u32, rhs: u32 };
const RecursorSchema = struct {
    name: u32,
    levelParams: []const u32,
    type: u32,
    all: []const u32,
    numParams: u32,
    numIndices: u32,
    numMotives: u32,
    numMinors: u32,
    rules: []const RecursorRuleSchema,
    k: bool,
    isUnsafe: bool,
};

const InductiveSchema = struct {
    types: []const InductiveTypeSchema,
    ctors: []const ConstructorSchema,
    recs: []const RecursorSchema,
};

const MetaSchema = struct {
    exporter: struct { name: []const u8, version: []const u8 },
    format: struct { version: []const u8 },
    lean: struct { githash: []const u8, version: []const u8 },
};

// The schema for one export line: an index field (`in`/`il`/`ie`) plus
// exactly one payload, or a declaration / meta payload alone. `hints`
// and `mdata.data` have no fixed shape, so they stay as `std.json.Value`
// and are validated by hand. Field order is roughly by frequency in
// real exports, because std.json dispatches struct fields by linear
// scan in declaration order.
const LineSchema = struct {
    meta: ?MetaSchema = null,
    // Names
    in: ?u32 = null,
    str: ?NameStringSchema = null,
    num: ?NameNumberSchema = null,
    // Levels
    il: ?u32 = null,
    succ: ?u32 = null,
    max: ?[2]u32 = null,
    imax: ?[2]u32 = null,
    param: ?u32 = null,
    // Expressions
    ie: ?u32 = null,
    bvar: ?u32 = null,
    sort: ?u32 = null,
    @"const": ?ConstantSchema = null,
    app: ?ApplicationSchema = null,
    lam: ?BinderSchema = null,
    forallE: ?BinderSchema = null,
    letE: ?LetSchema = null,
    proj: ?ProjectionSchema = null,
    natVal: ?[]const u8 = null,
    strVal: ?[]const u8 = null,
    mdata: ?MetadataSchema = null,
    // Declarations
    axiom: ?AxiomSchema = null,
    def: ?DefinitionSchema = null,
    @"opaque": ?OpaqueSchema = null,
    thm: ?TheoremSchema = null,
    quot: ?QuotientSchema = null,
    inductive: ?InductiveSchema = null,

    fn payloadCount(self: *const LineSchema) usize {
        var count: usize = 0;
        inline for (@typeInfo(LineSchema).@"struct".field_names) |name| {
            if (comptime !std.mem.eql(u8, name, "ie") and
                !std.mem.eql(u8, name, "in") and
                !std.mem.eql(u8, name, "il"))
            {
                if (@field(self, name) != null) count += 1;
            }
        }
        return count;
    }
};

// Hash/equality for name interning. Prefixes are already interned when
// a name is built, so comparing them by pointer is structural equality.
const NameContext = struct {
    pub fn hash(_: NameContext, name: Name) u64 {
        var hasher = std.hash.Wyhash.init(0);
        switch (name) {
            .anonymous => hasher.update("anonymous"),
            .string => |string| {
                hasher.update("string");
                std.hash.autoHash(&hasher, @intFromPtr(string.prefix));
                hasher.update(string.string);
            },
            .number => |number| {
                hasher.update("number");
                std.hash.autoHash(&hasher, @intFromPtr(number.prefix));
                std.hash.autoHash(&hasher, number.value);
            },
        }
        return hasher.final();
    }

    pub fn eql(_: NameContext, a: Name, b: Name) bool {
        if (std.meta.activeTag(a) != std.meta.activeTag(b)) return false;
        return switch (a) {
            .anonymous => true,
            .string => |string| string.prefix == b.string.prefix and std.mem.eql(u8, string.string, b.string.string),
            .number => |number| number.prefix == b.number.prefix and number.value == b.number.value,
        };
    }
};

const Builder = struct {
    alloc: Allocator,
    src: []const u8,

    // The export's indices are translated through maps, so a sparse or
    // huge index cannot force a huge allocation. Indices must be
    // defined before use and may not be redefined.
    name_index: std.AutoHashMap(u32, *const Name),
    level_index: std.AutoHashMap(u32, *const Level),
    expr_index: std.AutoHashMap(u32, *const ExpressionNode),
    interned_names: std.HashMap(Name, *const Name, NameContext, 80),

    names: std.ArrayList(*const Name) = .empty,
    levels: std.ArrayList(*const Level) = .empty,
    expressions: std.ArrayList(*const ExpressionNode) = .empty,
    declarations: std.ArrayList(Declaration) = .empty,
    declared_names: std.AutoHashMap(*const Name, void),

    fn init(alloc: Allocator, src: []const u8) Builder {
        return .{
            .alloc = alloc,
            .src = src,
            .name_index = .init(alloc),
            .level_index = .init(alloc),
            .expr_index = .init(alloc),
            .interned_names = .init(alloc),
            .declared_names = .init(alloc),
        };
    }

    fn addName(self: *Builder, index: u32, line: *const LineSchema) error{ Invalid, OutOfMemory }!void {
        if (self.name_index.contains(index)) return error.Invalid;

        const name = if (line.str) |s|
            try self.internName(.{ .string = .{
                .prefix = try self.nameReference(s.pre),
                .string = try self.keepString(s.str),
            } })
        else if (line.num) |n|
            try self.internName(.{ .number = .{
                .prefix = try self.nameReference(n.pre),
                .value = n.i,
            } })
        else
            return error.Invalid;

        try self.names.append(self.alloc, name);
        try self.name_index.put(index, name);
    }

    fn addLevel(self: *Builder, index: u32, line: *const LineSchema) error{ Invalid, OutOfMemory }!void {
        if (self.level_index.contains(index)) return error.Invalid;

        const level = try self.createLevel(
            if (line.succ) |v|
                .{ .successor = try self.levelReference(v) }
            else if (line.max) |v|
                .{ .max = .{
                    .lhs = try self.levelReference(v[0]),
                    .rhs = try self.levelReference(v[1]),
                } }
            else if (line.imax) |v|
                .{ .imax = .{
                    .lhs = try self.levelReference(v[0]),
                    .rhs = try self.levelReference(v[1]),
                } }
            else if (line.param) |v|
                .{ .parameter = try self.nameReference(v) }
            else
                return error.Invalid,
        );

        try self.levels.append(self.alloc, level);
        try self.level_index.put(index, level);
    }

    fn addExpression(self: *Builder, index: u32, line: *const LineSchema) error{ Invalid, OutOfMemory }!void {
        if (self.expr_index.contains(index)) return error.Invalid;

        const expression = if (line.bvar) |v|
            try self.createExpression(.{ .bound_variable = v })
        else if (line.sort) |v|
            try self.createExpression(.{ .sort = try self.levelReference(v) })
        else if (line.@"const") |v| blk: {
            const levels = try self.alloc.alloc(*const Level, v.us.len);
            for (v.us, levels) |u, *level| level.* = try self.levelReference(u);
            break :blk try self.createExpression(.{ .constant = .{
                .name = try self.nameReference(v.name),
                .levels = levels,
            } });
        } else if (line.app) |v|
            try self.createExpression(.{ .application = .{
                .function = try self.expressionReference(v.@"fn"),
                .argument = try self.expressionReference(v.arg),
            } })
        else if (line.lam) |v|
            try self.createExpression(.{ .lambda = try self.binder(v) })
        else if (line.forallE) |v|
            try self.createExpression(.{ .forall = try self.binder(v) })
        else if (line.letE) |v|
            try self.createExpression(.{ .let = .{
                .name = try self.nameReference(v.name),
                .type = try self.expressionReference(v.type),
                .value = try self.expressionReference(v.value),
                .body = try self.expressionReference(v.body),
                .non_dependent = v.nondep,
            } })
        else if (line.proj) |v|
            try self.createExpression(.{ .projection = .{
                .type_name = try self.nameReference(v.typeName),
                .index = v.idx,
                .structure = try self.expressionReference(v.@"struct"),
            } })
        else if (line.natVal) |v| blk: {
            const data = try self.keepString(v);
            if (data.len == 0) return error.Invalid;
            for (data) |ch| {
                if (!std.ascii.isDigit(ch)) return error.Invalid;
            }
            break :blk try self.createExpression(.{ .natural_literal = data });
        } else if (line.strVal) |v|
            try self.createExpression(.{ .string_literal = try self.keepString(v) })
        else if (line.mdata) |v|
            // Metadata does not affect checking; alias the inner expression.
            try self.expressionReference(v.expr)
        else
            return error.Invalid;

        try self.expressions.append(self.alloc, expression);
        try self.expr_index.put(index, expression);
    }

    fn binder(self: *Builder, v: BinderSchema) error{Invalid}!Binder {
        return .{
            .name = try self.nameReference(v.name),
            .type = try self.expressionReference(v.type),
            .body = try self.expressionReference(v.body),
            .binder_info = v.binderInfo.toBinderInfo(),
        };
    }

    fn addDeclaration(self: *Builder, line: *const LineSchema) Error!void {
        if (line.axiom) |v| {
            const head = try self.declarationHead(v.name, v.levelParams, v.type, null);
            try self.declarations.append(self.alloc, .{ .axiom = .{
                .name = head.name,
                .level_parameters = head.level_parameters,
                .type = head.type,
                .is_unsafe = v.isUnsafe,
            } });
        } else if (line.def) |v| {
            _ = try self.nameReferences(v.all);
            const reducibility_hints = try parseReducibilityHints(v.hints);
            const head = try self.declarationHead(v.name, v.levelParams, v.type, v.value);
            try self.declarations.append(self.alloc, .{ .definition = .{
                .name = head.name,
                .level_parameters = head.level_parameters,
                .type = head.type,
                .value = head.value.?,
                .reducibility_hints = reducibility_hints,
                .is_unsafe = v.safety != .safe,
                .mutual_group_size = @intCast(v.all.len),
            } });
        } else if (line.thm) |v| {
            _ = try self.nameReferences(v.all);
            const head = try self.declarationHead(v.name, v.levelParams, v.type, v.value);
            try self.declarations.append(self.alloc, .{ .theorem = .{
                .name = head.name,
                .level_parameters = head.level_parameters,
                .type = head.type,
                .value = head.value.?,
                .mutual_group_size = @intCast(v.all.len),
            } });
        } else if (line.@"opaque") |v| {
            _ = try self.nameReferences(v.all);
            const head = try self.declarationHead(v.name, v.levelParams, v.type, v.value);
            try self.declarations.append(self.alloc, .{ .@"opaque" = .{
                .name = head.name,
                .level_parameters = head.level_parameters,
                .type = head.type,
                .value = head.value.?,
                .is_unsafe = v.isUnsafe,
                .mutual_group_size = @intCast(v.all.len),
            } });
        } else if (line.quot) |v| {
            const head = try self.declarationHead(v.name, v.levelParams, v.type, null);
            try self.declarations.append(self.alloc, .{ .quotient = .{
                .name = head.name,
                .level_parameters = head.level_parameters,
                .type = head.type,
                .kind = v.kind.toQuotientKind(),
            } });
        } else if (line.inductive) |v| {
            try self.addInductive(v);
        } else return error.Invalid;
    }

    // The parts every simple declaration shares, validated in one
    // place: fresh name, no repeated level parameters, existing indices.
    const DeclarationHead = struct {
        name: *const Name,
        level_parameters: []const *const Name,
        type: *const ExpressionNode,
        value: ?*const ExpressionNode,
    };

    fn declarationHead(
        self: *Builder,
        name_index: u32,
        level_parameter_indices: []const u32,
        type_index: u32,
        value_index: ?u32,
    ) error{ Invalid, OutOfMemory }!DeclarationHead {
        const name = try self.nameReference(name_index);
        try self.declareName(name);
        return .{
            .name = name,
            .level_parameters = try self.levelParameters(level_parameter_indices),
            .type = try self.expressionReference(type_index),
            .value = if (value_index) |v| try self.expressionReference(v) else null,
        };
    }

    fn addInductive(self: *Builder, v: InductiveSchema) error{ Invalid, OutOfMemory }!void {
        if (v.types.len == 0) return error.Invalid;

        const types = try self.alloc.alloc(InductiveType, v.types.len);
        for (v.types, types) |inductive_type, *out| {
            const name = try self.nameReference(inductive_type.name);
            try self.declareName(name);
            out.* = .{
                .name = name,
                .level_parameters = try self.levelParameters(inductive_type.levelParams),
                .type = try self.expressionReference(inductive_type.type),
                .number_of_parameters = inductive_type.numParams,
                .number_of_indices = inductive_type.numIndices,
                .all = try self.nameReferences(inductive_type.all),
                .constructors = try self.nameReferences(inductive_type.ctors),
                .number_of_nested = inductive_type.numNested,
                .is_recursive = inductive_type.isRec,
                .is_unsafe = inductive_type.isUnsafe,
                .is_reflexive = inductive_type.isReflexive,
            };
        }
        const constructors = try self.alloc.alloc(Constructor, v.ctors.len);
        for (v.ctors, constructors) |constructor, *out| {
            const name = try self.nameReference(constructor.name);
            try self.declareName(name);
            out.* = .{
                .name = name,
                .level_parameters = try self.levelParameters(constructor.levelParams),
                .type = try self.expressionReference(constructor.type),
                .inductive_name = try self.nameReference(constructor.induct),
                .index = constructor.cidx,
                .number_of_parameters = constructor.numParams,
                .number_of_fields = constructor.numFields,
                .is_unsafe = constructor.isUnsafe,
            };
        }
        const recursors = try self.alloc.alloc(Recursor, v.recs.len);
        for (v.recs, recursors) |recursor, *out| {
            const name = try self.nameReference(recursor.name);
            try self.declareName(name);
            const rules = try self.alloc.alloc(RecursorRule, recursor.rules.len);
            for (recursor.rules, rules) |rule, *rule_out| {
                rule_out.* = .{
                    .constructor_name = try self.nameReference(rule.ctor),
                    .number_of_fields = rule.nfields,
                    .right_hand_side = try self.expressionReference(rule.rhs),
                };
            }
            out.* = .{
                .name = name,
                .level_parameters = try self.levelParameters(recursor.levelParams),
                .type = try self.expressionReference(recursor.type),
                .all = try self.nameReferences(recursor.all),
                .number_of_parameters = recursor.numParams,
                .number_of_indices = recursor.numIndices,
                .number_of_motives = recursor.numMotives,
                .number_of_minors = recursor.numMinors,
                .rules = rules,
                .is_k = recursor.k,
                .is_unsafe = recursor.isUnsafe,
            };
        }

        try self.declarations.append(self.alloc, .{ .inductive = .{
            .types = types,
            .constructors = constructors,
            .recursors = recursors,
        } });
    }

    fn seedPredefined(self: *Builder) error{OutOfMemory}!void {
        const anonymous = try self.internName(.anonymous);
        try self.name_index.put(0, anonymous);
        try self.names.append(self.alloc, anonymous);

        try self.level_index.put(0, &zero_level);
        try self.levels.append(self.alloc, &zero_level);
    }

    // Names are interned structurally, so name identity is pointer
    // equality. That is what makes renamed-duplicate declaration
    // collisions detectable in declareName.
    fn internName(self: *Builder, name: Name) error{OutOfMemory}!*const Name {
        const gop = try self.interned_names.getOrPut(name);
        if (!gop.found_existing) {
            const node = try self.alloc.create(Name);
            node.* = name;
            gop.key_ptr.* = name;
            gop.value_ptr.* = node;
        }
        return gop.value_ptr.*;
    }

    fn createLevel(self: *Builder, level: Level) Allocator.Error!*const Level {
        const node = try self.alloc.create(Level);
        node.* = level;
        return node;
    }

    fn createExpression(self: *Builder, expression: ExpressionNode) Allocator.Error!*const ExpressionNode {
        const node = try self.alloc.create(ExpressionNode);
        node.* = expression;
        return node;
    }

    // Strings parsed without escapes borrow from `src`; escaped ones
    // live in the per-line scratch arena and must be copied out.
    fn keepString(self: *Builder, s: []const u8) Allocator.Error![]const u8 {
        const base = @intFromPtr(self.src.ptr);
        const p = @intFromPtr(s.ptr);
        if (p >= base and p + s.len <= base + self.src.len) return s;
        return self.alloc.dupe(u8, s);
    }

    fn nameReference(self: *Builder, index: u32) error{Invalid}!*const Name {
        return self.name_index.get(index) orelse error.Invalid;
    }

    fn levelReference(self: *Builder, index: u32) error{Invalid}!*const Level {
        return self.level_index.get(index) orelse error.Invalid;
    }

    fn expressionReference(self: *Builder, index: u32) error{Invalid}!*const ExpressionNode {
        return self.expr_index.get(index) orelse error.Invalid;
    }

    fn nameReferences(
        self: *Builder,
        indices: []const u32,
    ) error{ Invalid, OutOfMemory }![]const *const Name {
        const names = try self.alloc.alloc(*const Name, indices.len);
        for (indices, names) |index, *name| name.* = try self.nameReference(index);
        return names;
    }

    fn levelParameters(
        self: *Builder,
        indices: []const u32,
    ) error{ Invalid, OutOfMemory }![]const *const Name {
        const parameters = try self.alloc.alloc(*const Name, indices.len);
        for (indices, parameters) |index, *parameter| parameter.* = try self.nameReference(index);
        for (parameters, 0..) |parameter, i| {
            for (parameters[i + 1 ..]) |other_parameter| {
                if (parameter == other_parameter) return error.Invalid;
            }
        }
        return parameters;
    }

    fn declareName(self: *Builder, name: *const Name) error{ Invalid, OutOfMemory }!void {
        if (name.* == .anonymous) return error.Invalid;
        const gop = try self.declared_names.getOrPut(name);
        if (gop.found_existing) return error.Invalid;
    }
};

fn parseReducibilityHints(v: std.json.Value) error{ Invalid, Unsupported }!ReducibilityHints {
    switch (v) {
        .string => |s| {
            if (std.mem.eql(u8, s, "opaque")) return .@"opaque";
            if (std.mem.eql(u8, s, "abbrev")) return .abbreviation;
            return error.Unsupported;
        },
        .object => |object| {
            if (object.count() != 1) return error.Invalid;
            const regular = object.get("regular") orelse
                return error.Unsupported;
            if (regular != .integer or regular.integer < 0 or
                regular.integer > std.math.maxInt(u32))
                return error.Invalid;
            return .{ .regular = @intCast(regular.integer) };
        },
        else => return error.Invalid,
    }
}

test parseReducibilityHints {
    // A plain def exports {"regular": n} with its unfolding height.
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const value = try std.json.parseFromSliceLeaky(
        std.json.Value,
        arena.allocator(),
        "{\"regular\":3}",
        .{},
    );
    try std.testing.expectEqual(
        ReducibilityHints{ .regular = 3 },
        try parseReducibilityHints(value),
    );
}

test "parseReducibilityHints reads opaque" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const value = try std.json.parseFromSliceLeaky(
        std.json.Value,
        arena.allocator(),
        "\"opaque\"",
        .{},
    );
    try std.testing.expectEqual(
        ReducibilityHints.@"opaque",
        try parseReducibilityHints(value),
    );
}

test "parseReducibilityHints reads abbrev as abbreviation" {
    // def f := ... with @[reducible] exports "abbrev".
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const value = try std.json.parseFromSliceLeaky(
        std.json.Value,
        arena.allocator(),
        "\"abbrev\"",
        .{},
    );
    try std.testing.expectEqual(
        ReducibilityHints.abbreviation,
        try parseReducibilityHints(value),
    );
}

test "parseReducibilityHints declines an unknown hint" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const value = try std.json.parseFromSliceLeaky(
        std.json.Value,
        arena.allocator(),
        "\"semireducible\"",
        .{},
    );
    try std.testing.expectError(error.Unsupported, parseReducibilityHints(value));
}

test "parseReducibilityHints rejects a negative regular height" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const value = try std.json.parseFromSliceLeaky(
        std.json.Value,
        arena.allocator(),
        "{\"regular\":-1}",
        .{},
    );
    try std.testing.expectError(error.Invalid, parseReducibilityHints(value));
}

// The two `std.json.Value` fields (`hints`, `mdata.data`) are parsed
// recursively by std.json, so a deeply nested value there could
// overflow the stack. Lines containing them get a bracket-depth
// pre-scan; every other line's nesting is bounded by the schema.
fn checkValueDepth(line: []const u8) error{Unsupported}!void {
    if (std.mem.indexOf(u8, line, "\"hints\"") == null and
        std.mem.indexOf(u8, line, "\"mdata\"") == null) return;
    var depth: usize = 0;
    var in_string = false;
    var escaped = false;
    for (line) |ch| {
        if (in_string) {
            if (escaped) {
                escaped = false;
            } else if (ch == '\\') {
                escaped = true;
            } else if (ch == '"') {
                in_string = false;
            }
            continue;
        }
        switch (ch) {
            '"' => in_string = true,
            '{', '[' => {
                depth += 1;
                if (depth > 256) return error.Unsupported;
            },
            '}', ']' => depth -|= 1,
            else => {},
        }
    }
}

test checkValueDepth {
    const deep = "{\"hints\":" ++ @as([300]u8, @splat('[')) ++ @as([300]u8, @splat(']')) ++ "}";
    try std.testing.expectError(error.Unsupported, checkValueDepth(deep));
}

test "checkValueDepth ignores brackets inside strings" {
    try checkValueDepth("{\"mdata\":{\"data\":\"[[[[\"}}");
}

test "checkValueDepth skips lines without hints or mdata" {
    try checkValueDepth("{\"ie\":0,\"sort\":0}");
}
