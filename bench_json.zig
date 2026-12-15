// Throwaway benchmark: lean4export.parse (std.json typed + node graph) vs typed-only vs dynamic Value.
// Usage: zig build-exe -O ReleaseFast bench_json.zig -- <mode> <file> <iterations>
//   mode = export | typed | value
const std = @import("std");
const lean4export = @import("src/lean4export.zig");

const NameStringSchema = struct { pre: u32, str: []const u8 };
const NameNumberSchema = struct { pre: u32, i: u32 };
const ConstantSchema = struct { name: u32, us: []const u32 };
const ApplicationSchema = struct { @"fn": u32, arg: u32 };
// Tag names are dictated by the export format.
const BinderInfoSchema = enum { default, implicit, strictImplicit, instImplicit };
const BinderSchema = struct {
    name: u32,
    type: u32,
    body: u32,
    binderInfo: BinderInfoSchema,
};
const LetSchema = struct { name: u32, type: u32, value: u32, body: u32, nondep: bool };
const ProjectionSchema = struct { typeName: u32, index: u32, @"struct": u32 };
const MetadataSchema = struct { expr: u32, data: std.json.Value };
const AxiomSchema = struct { name: u32, levelParams: []const u32, type: u32, isUnsafe: bool };
const DefinitionSchema = struct {
    name: u32,
    levelParams: []const u32,
    type: u32,
    value: u32,
    hints: std.json.Value,
    safety: enum { unsafe, safe, partial },
    all: []const u32,
};
const TheoremSchema = struct { name: u32, levelParams: []const u32, type: u32, value: u32, all: []const u32 };
const OpaqueSchema = struct {
    name: u32,
    levelParams: []const u32,
    type: u32,
    value: u32,
    isUnsafe: bool,
    all: []const u32,
};
// Tag names are dictated by the export format.
const QuotientKindSchema = enum { type, ctor, lift, ind };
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

// Ordered roughly by frequency in real exports: std.json dispatches
// struct fields by linear scan in declaration order.
const LineSchema = struct {
    ie: ?u32 = null,
    app: ?ApplicationSchema = null,
    lam: ?BinderSchema = null,
    in: ?u32 = null,
    forallE: ?BinderSchema = null,
    str: ?NameStringSchema = null,
    num: ?NameNumberSchema = null,
    @"const": ?ConstantSchema = null,
    bvar: ?u32 = null,
    def: ?DefinitionSchema = null,
    thm: ?TheoremSchema = null,
    letE: ?LetSchema = null,
    inductive: ?InductiveSchema = null,
    proj: ?ProjectionSchema = null,
    il: ?u32 = null,
    sort: ?u32 = null,
    natVal: ?[]const u8 = null,
    succ: ?u32 = null,
    param: ?u32 = null,
    max: ?[2]u32 = null,
    strVal: ?[]const u8 = null,
    imax: ?[2]u32 = null,
    quot: ?QuotientSchema = null,
    axiom: ?AxiomSchema = null,
    @"opaque": ?OpaqueSchema = null,
    mdata: ?MetadataSchema = null,
    meta: ?MetaSchema = null,
};

pub fn main(init: std.process.Init) !void {
    const alloc = init.arena.allocator();
    const args = try init.minimal.args.toSlice(alloc);
    const mode = args[1];
    const src = try std.Io.Dir.cwd().readFileAlloc(init.io, args[2], alloc, .limited(1 << 31));
    const iterations = try std.fmt.parseInt(usize, args[3], 10);

    var total: usize = 0;
    for (0..iterations) |_| {
        var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
        defer arena.deinit();
        const allocator = arena.allocator();
        if (std.mem.eql(u8, mode, "export")) {
            const environment = try lean4export.parse(allocator, src);
            total += environment.expressions.len + environment.declarations.len;
        } else if (std.mem.eql(u8, mode, "typed")) {
            var lines = std.mem.splitScalar(u8, src, '\n');
            while (lines.next()) |line| {
                if (line.len == 0) continue;
                const parsed_line = try std.json.parseFromSliceLeaky(LineSchema, allocator, line, .{});
                total += @intFromBool(parsed_line.app != null) + @intFromBool(parsed_line.def != null);
            }
        } else if (std.mem.eql(u8, mode, "value")) {
            var lines = std.mem.splitScalar(u8, src, '\n');
            while (lines.next()) |line| {
                if (line.len == 0) continue;
                const parsed_value = try std.json.parseFromSliceLeaky(std.json.Value, allocator, line, .{});
                total += parsed_value.object.count();
            }
        } else return error.UnknownMode;
    }
    std.debug.print("{s}: total={d}\n", .{ mode, total });
}
