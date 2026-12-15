//! lean4export NDJSON -> names, levels, expressions, declarations.
//!
//! The export format (version 3.1.0) is one JSON object per line: a `meta`
//! header, then Name / Level / Expr definitions carrying explicit indices
//! (`in` / `il` / `ie`), interleaved with declarations. Indices must be
//! defined before use and may not be redefined.
//!
//! Parsing is typed: `Line` below is the schema, and
//! `std.json.parseFromSliceLeaky` generates a parser for it at comptime.
//! Each line is parsed into a scratch arena that is reset per line, then
//! converted into the node graph; strings without escapes stay as slices
//! into the input buffer, so `Env` borrows from `src` and must not
//! outlive it.
//!
//! Error discipline, following the Arena scoring (a wrong accept is far
//! worse than a decline):
//!   - `error.Invalid`     -> the input is malformed / ill-formed: reject (1)
//!   - `error.Unsupported` -> well-formed but beyond this checker: decline (2)
//!
//! Nodes are arena-allocated tagged unions referenced by pointer. The
//! export's own indices are translated through hash maps, so a sparse or
//! huge index in adversarial input cannot force a huge allocation. Names
//! are interned structurally, so two occurrences of the same name are the
//! same pointer and name identity is pointer equality; that is what makes
//! renamed-duplicate declaration collisions detectable.

const std = @import("std");
const Allocator = std.mem.Allocator;

pub const Error = error{ Invalid, Unsupported, OutOfMemory };

pub const Name = union(enum) {
    anonymous,
    str: struct { pre: *const Name, str: []const u8 },
    num: struct { pre: *const Name, i: u64 },
};

pub const anonymous_name: Name = .anonymous;

pub const LevelPair = struct { lhs: *const Level, rhs: *const Level };

pub const Level = union(enum) {
    zero,
    succ: *const Level,
    max: LevelPair,
    imax: LevelPair,
    param: *const Name,
};

pub const zero_level: Level = .zero;

pub const BinderInfo = enum { default, implicit, strictImplicit, instImplicit };

pub const Binder = struct {
    name: *const Name,
    type: *const Expr,
    body: *const Expr,
    binder_info: BinderInfo,
};

pub const Expr = union(enum) {
    /// de Bruijn index. Wider than the export's u32 because shifting a
    /// term under binders can push an index past the exported range.
    bvar: u64,
    sort: *const Level,
    @"const": struct {
        name: *const Name,
        levels: []const *const Level,
    },
    app: struct { @"fn": *const Expr, arg: *const Expr },
    lam: Binder,
    forall_e: Binder,
    let_e: struct {
        name: *const Name,
        type: *const Expr,
        value: *const Expr,
        body: *const Expr,
        nondep: bool,
    },
    proj: struct {
        type_name: *const Name,
        idx: u32,
        @"struct": *const Expr,
    },
    nat_val: []const u8,
    str_val: []const u8,
    // No mdata variant: metadata is transparent to the kernel, so the
    // parser resolves an mdata index directly to the inner expression.
};

pub const Hints = union(enum) {
    @"opaque",
    abbrev,
    regular: u32,
};

pub const QuotKind = enum { type, ctor, lift, ind };

pub const Decl = union(enum) {
    axiom: struct {
        name: *const Name,
        level_params: []const *const Name,
        type: *const Expr,
        is_unsafe: bool,
    },
    def: struct {
        name: *const Name,
        level_params: []const *const Name,
        type: *const Expr,
        value: *const Expr,
        hints: Hints,
        /// Unsafe and partial definitions both count here: safe
        /// declarations may not reference them.
        is_unsafe: bool,
        /// Size of the mutual group (`all`); >1 is not yet supported.
        all_len: u32,
    },
    thm: struct {
        name: *const Name,
        level_params: []const *const Name,
        type: *const Expr,
        value: *const Expr,
        all_len: u32,
    },
    @"opaque": struct {
        name: *const Name,
        level_params: []const *const Name,
        type: *const Expr,
        value: *const Expr,
        is_unsafe: bool,
        all_len: u32,
    },
    quot: struct {
        name: *const Name,
        level_params: []const *const Name,
        type: *const Expr,
        kind: QuotKind,
    },
    /// Only the first type's name and the group sizes are kept for now;
    /// the checker declines inductive declarations wholesale.
    inductive: struct {
        name: *const Name,
        num_types: u32,
        num_ctors: u32,
        num_recs: u32,
    },

    pub fn name(self: Decl) *const Name {
        return switch (self) {
            inline else => |d| d.name,
        };
    }
};

pub const DeclKind = std.meta.Tag(Decl);

pub const Env = struct {
    /// Every defined name in definition order; `names[0]` is anonymous.
    names: []const *const Name,
    /// Every defined level in definition order; `levels[0]` is zero.
    levels: []const *const Level,
    /// Every defined expression in definition order.
    exprs: []const *const Expr,
    decls: []const Decl,
    format_version: []const u8,
    lean_version: []const u8,

    pub fn declCount(self: *const Env, kind: DeclKind) usize {
        var n: usize = 0;
        for (self.decls) |d| {
            if (std.meta.activeTag(d) == kind) n += 1;
        }
        return n;
    }
};

// -- export schema --------------------------------------------------------
//
// One struct per line shape. `hints` and `mdata.data` are the only fields
// without a fixed shape (string-or-object, and arbitrary metadata), so
// they stay as `std.json.Value` and are validated by hand.

const Safety = enum { unsafe, safe, partial };

const NameStr = struct { pre: u32, str: []const u8 };
const NameNum = struct { pre: u32, i: u32 };
const Const = struct { name: u32, us: []const u32 };
const App = struct { @"fn": u32, arg: u32 };
const BinderLine = struct {
    name: u32,
    type: u32,
    body: u32,
    binderInfo: BinderInfo,
};
const Let = struct {
    name: u32,
    type: u32,
    value: u32,
    body: u32,
    nondep: bool,
};
const Proj = struct { typeName: u32, idx: u32, @"struct": u32 };
const Mdata = struct { expr: u32, data: std.json.Value };
const Axiom = struct {
    name: u32,
    levelParams: []const u32,
    type: u32,
    isUnsafe: bool,
};
const Def = struct {
    name: u32,
    levelParams: []const u32,
    type: u32,
    value: u32,
    hints: std.json.Value,
    safety: Safety,
    all: []const u32,
};
const Thm = struct {
    name: u32,
    levelParams: []const u32,
    type: u32,
    value: u32,
    all: []const u32,
};
const Opaque = struct {
    name: u32,
    levelParams: []const u32,
    type: u32,
    value: u32,
    isUnsafe: bool,
    all: []const u32,
};
const Quot = struct {
    name: u32,
    levelParams: []const u32,
    type: u32,
    kind: QuotKind,
};
const IndType = struct {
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
const Ctor = struct {
    name: u32,
    levelParams: []const u32,
    type: u32,
    induct: u32,
    cidx: u32,
    numParams: u32,
    numFields: u32,
    isUnsafe: bool,
};
const Rule = struct { ctor: u32, nfields: u32, rhs: u32 };
const Rec = struct {
    name: u32,
    levelParams: []const u32,
    type: u32,
    all: []const u32,
    numParams: u32,
    numIndices: u32,
    numMotives: u32,
    numMinors: u32,
    rules: []const Rule,
    k: bool,
    isUnsafe: bool,
};
const Inductive = struct {
    types: []const IndType,
    ctors: []const Ctor,
    recs: []const Rec,
};
const Meta = struct {
    exporter: struct { name: []const u8, version: []const u8 },
    format: struct { version: []const u8 },
    lean: struct { githash: []const u8, version: []const u8 },
};

/// A whole export line: an index field (`in`/`il`/`ie`) plus exactly one
/// payload, or a declaration / meta payload alone. Field order is roughly
/// by frequency in real exports, because std.json dispatches struct
/// fields by linear scan in declaration order.
const Line = struct {
    ie: ?u32 = null,
    app: ?App = null,
    lam: ?BinderLine = null,
    in: ?u32 = null,
    forallE: ?BinderLine = null,
    str: ?NameStr = null,
    num: ?NameNum = null,
    @"const": ?Const = null,
    bvar: ?u32 = null,
    def: ?Def = null,
    thm: ?Thm = null,
    letE: ?Let = null,
    inductive: ?Inductive = null,
    proj: ?Proj = null,
    il: ?u32 = null,
    sort: ?u32 = null,
    natVal: ?[]const u8 = null,
    succ: ?u32 = null,
    param: ?u32 = null,
    max: ?[2]u32 = null,
    strVal: ?[]const u8 = null,
    imax: ?[2]u32 = null,
    quot: ?Quot = null,
    axiom: ?Axiom = null,
    @"opaque": ?Opaque = null,
    mdata: ?Mdata = null,
    meta: ?Meta = null,

    fn payloadCount(self: *const Line) usize {
        var n: usize = 0;
        inline for (@typeInfo(Line).@"struct".field_names) |name| {
            if (comptime !std.mem.eql(u8, name, "ie") and
                !std.mem.eql(u8, name, "in") and
                !std.mem.eql(u8, name, "il"))
            {
                if (@field(self, name) != null) n += 1;
            }
        }
        return n;
    }
};

// -- builder ---------------------------------------------------------------

/// Hash/equality for name interning. Prefixes are already interned when a
/// name is built, so comparing them by pointer is structural equality.
const NameContext = struct {
    pub fn hash(_: NameContext, name: Name) u64 {
        var hasher = std.hash.Wyhash.init(0);
        switch (name) {
            .anonymous => hasher.update("anonymous"),
            .str => |s| {
                hasher.update("str");
                std.hash.autoHash(&hasher, @intFromPtr(s.pre));
                hasher.update(s.str);
            },
            .num => |n| {
                hasher.update("num");
                std.hash.autoHash(&hasher, @intFromPtr(n.pre));
                std.hash.autoHash(&hasher, n.i);
            },
        }
        return hasher.final();
    }

    pub fn eql(_: NameContext, a: Name, b: Name) bool {
        if (std.meta.activeTag(a) != std.meta.activeTag(b)) return false;
        return switch (a) {
            .anonymous => true,
            .str => |s| s.pre == b.str.pre and std.mem.eql(u8, s.str, b.str.str),
            .num => |n| n.pre == b.num.pre and n.i == b.num.i,
        };
    }
};

const Builder = struct {
    alloc: Allocator,
    src: []const u8,

    name_index: std.AutoHashMap(u32, *const Name),
    level_index: std.AutoHashMap(u32, *const Level),
    expr_index: std.AutoHashMap(u32, *const Expr),
    interned_names: std.HashMap(Name, *const Name, NameContext, 80),

    names: std.ArrayList(*const Name) = .empty,
    levels: std.ArrayList(*const Level) = .empty,
    exprs: std.ArrayList(*const Expr) = .empty,
    decls: std.ArrayList(Decl) = .empty,
    declared: std.AutoHashMap(*const Name, void),

    fn init(alloc: Allocator, src: []const u8) Builder {
        return .{
            .alloc = alloc,
            .src = src,
            .name_index = .init(alloc),
            .level_index = .init(alloc),
            .expr_index = .init(alloc),
            .interned_names = .init(alloc),
            .declared = .init(alloc),
        };
    }

    fn seedPredefined(self: *Builder) Error!void {
        const anon = try self.internName(.anonymous);
        try self.name_index.put(0, anon);
        try self.names.append(self.alloc, anon);

        try self.level_index.put(0, &zero_level);
        try self.levels.append(self.alloc, &zero_level);
    }

    fn internName(self: *Builder, name: Name) Error!*const Name {
        const gop = try self.interned_names.getOrPut(name);
        if (!gop.found_existing) {
            const node = try self.alloc.create(Name);
            node.* = name;
            gop.key_ptr.* = name;
            gop.value_ptr.* = node;
        }
        return gop.value_ptr.*;
    }

    fn createLevel(self: *Builder, level: Level) Error!*const Level {
        const node = try self.alloc.create(Level);
        node.* = level;
        return node;
    }

    fn createExpr(self: *Builder, expr: Expr) Error!*const Expr {
        const node = try self.alloc.create(Expr);
        node.* = expr;
        return node;
    }

    /// Strings parsed without escapes borrow from `src`; escaped ones
    /// live in the per-line scratch arena and must be copied out.
    fn keepStr(self: *Builder, s: []const u8) Error![]const u8 {
        const base = @intFromPtr(self.src.ptr);
        const p = @intFromPtr(s.ptr);
        if (p >= base and p + s.len <= base + self.src.len) return s;
        return self.alloc.dupe(u8, s);
    }

    fn nameRef(self: *Builder, idx: u32) Error!*const Name {
        return self.name_index.get(idx) orelse error.Invalid;
    }

    fn levelRef(self: *Builder, idx: u32) Error!*const Level {
        return self.level_index.get(idx) orelse error.Invalid;
    }

    fn exprRef(self: *Builder, idx: u32) Error!*const Expr {
        return self.expr_index.get(idx) orelse error.Invalid;
    }

    fn checkNameRefs(self: *Builder, idxs: []const u32) Error!void {
        for (idxs) |idx| _ = try self.nameRef(idx);
    }

    fn levelParams(
        self: *Builder,
        idxs: []const u32,
    ) Error![]const *const Name {
        const params = try self.alloc.alloc(*const Name, idxs.len);
        for (idxs, params) |idx, *param| param.* = try self.nameRef(idx);
        for (params, 0..) |p, i| {
            for (params[i + 1 ..]) |q| {
                if (p == q) return error.Invalid; // duplicate universe parameter
            }
        }
        return params;
    }

    fn declareName(self: *Builder, name: *const Name) Error!void {
        if (name.* == .anonymous) return error.Invalid;
        const gop = try self.declared.getOrPut(name);
        if (gop.found_existing) return error.Invalid; // name collision
    }

    // -- names -------------------------------------------------------------

    fn addName(self: *Builder, idx: u32, line: *const Line) Error!void {
        if (self.name_index.contains(idx)) return error.Invalid;

        const name = if (line.str) |s|
            try self.internName(.{ .str = .{
                .pre = try self.nameRef(s.pre),
                .str = try self.keepStr(s.str),
            } })
        else if (line.num) |n|
            try self.internName(.{ .num = .{
                .pre = try self.nameRef(n.pre),
                .i = n.i,
            } })
        else
            return error.Invalid;

        try self.names.append(self.alloc, name);
        try self.name_index.put(idx, name);
    }

    // -- levels ------------------------------------------------------------

    fn addLevel(self: *Builder, idx: u32, line: *const Line) Error!void {
        if (self.level_index.contains(idx)) return error.Invalid;

        const level = try self.createLevel(
            if (line.succ) |v|
                .{ .succ = try self.levelRef(v) }
            else if (line.max) |v|
                .{ .max = .{
                    .lhs = try self.levelRef(v[0]),
                    .rhs = try self.levelRef(v[1]),
                } }
            else if (line.imax) |v|
                .{ .imax = .{
                    .lhs = try self.levelRef(v[0]),
                    .rhs = try self.levelRef(v[1]),
                } }
            else if (line.param) |v|
                .{ .param = try self.nameRef(v) }
            else
                return error.Invalid,
        );

        try self.levels.append(self.alloc, level);
        try self.level_index.put(idx, level);
    }

    // -- expressions ---------------------------------------------------------

    fn addExpr(self: *Builder, idx: u32, line: *const Line) Error!void {
        if (self.expr_index.contains(idx)) return error.Invalid;

        const expr = if (line.bvar) |v|
            try self.createExpr(.{ .bvar = v })
        else if (line.sort) |v|
            try self.createExpr(.{ .sort = try self.levelRef(v) })
        else if (line.@"const") |v| blk: {
            const levels = try self.alloc.alloc(*const Level, v.us.len);
            for (v.us, levels) |u, *level| level.* = try self.levelRef(u);
            break :blk try self.createExpr(.{ .@"const" = .{
                .name = try self.nameRef(v.name),
                .levels = levels,
            } });
        } else if (line.app) |v|
            try self.createExpr(.{ .app = .{
                .@"fn" = try self.exprRef(v.@"fn"),
                .arg = try self.exprRef(v.arg),
            } })
        else if (line.lam) |v|
            try self.createExpr(.{ .lam = try self.binder(v) })
        else if (line.forallE) |v|
            try self.createExpr(.{ .forall_e = try self.binder(v) })
        else if (line.letE) |v|
            try self.createExpr(.{ .let_e = .{
                .name = try self.nameRef(v.name),
                .type = try self.exprRef(v.type),
                .value = try self.exprRef(v.value),
                .body = try self.exprRef(v.body),
                .nondep = v.nondep,
            } })
        else if (line.proj) |v|
            try self.createExpr(.{ .proj = .{
                .type_name = try self.nameRef(v.typeName),
                .idx = v.idx,
                .@"struct" = try self.exprRef(v.@"struct"),
            } })
        else if (line.natVal) |v| blk: {
            const data = try self.keepStr(v);
            if (data.len == 0) return error.Invalid;
            for (data) |ch| {
                if (!std.ascii.isDigit(ch)) return error.Invalid;
            }
            break :blk try self.createExpr(.{ .nat_val = data });
        } else if (line.strVal) |v|
            try self.createExpr(.{ .str_val = try self.keepStr(v) })
        else if (line.mdata) |v|
            // Metadata does not affect checking; alias the inner expr.
            try self.exprRef(v.expr)
        else
            return error.Invalid;

        try self.exprs.append(self.alloc, expr);
        try self.expr_index.put(idx, expr);
    }

    fn binder(self: *Builder, v: BinderLine) Error!Binder {
        return .{
            .name = try self.nameRef(v.name),
            .type = try self.exprRef(v.type),
            .body = try self.exprRef(v.body),
            .binder_info = v.binderInfo,
        };
    }

    // -- declarations --------------------------------------------------------

    /// The parts every simple declaration shares, validated in one place:
    /// the name must be fresh, level parameters must not repeat, and all
    /// referenced indices must exist.
    const DeclHead = struct {
        name: *const Name,
        level_params: []const *const Name,
        type: *const Expr,
        value: ?*const Expr,
    };

    fn declHead(
        self: *Builder,
        name_idx: u32,
        level_param_idxs: []const u32,
        type_idx: u32,
        value_idx: ?u32,
    ) Error!DeclHead {
        const name = try self.nameRef(name_idx);
        try self.declareName(name);
        return .{
            .name = name,
            .level_params = try self.levelParams(level_param_idxs),
            .type = try self.exprRef(type_idx),
            .value = if (value_idx) |v| try self.exprRef(v) else null,
        };
    }

    fn parseHints(v: std.json.Value) Error!Hints {
        switch (v) {
            .string => |s| {
                if (std.mem.eql(u8, s, "opaque")) return .@"opaque";
                if (std.mem.eql(u8, s, "abbrev")) return .abbrev;
                return error.Unsupported;
            },
            .object => |obj| {
                if (obj.count() != 1) return error.Invalid;
                const regular = obj.get("regular") orelse
                    return error.Unsupported;
                if (regular != .integer or regular.integer < 0 or
                    regular.integer > std.math.maxInt(u32))
                    return error.Invalid;
                return .{ .regular = @intCast(regular.integer) };
            },
            else => return error.Invalid,
        }
    }

    fn addDecl(self: *Builder, line: *const Line) Error!void {
        if (line.axiom) |v| {
            const head = try self.declHead(v.name, v.levelParams, v.type, null);
            try self.decls.append(self.alloc, .{ .axiom = .{
                .name = head.name,
                .level_params = head.level_params,
                .type = head.type,
                .is_unsafe = v.isUnsafe,
            } });
        } else if (line.def) |v| {
            try self.checkNameRefs(v.all);
            const hints = try parseHints(v.hints);
            const head = try self.declHead(v.name, v.levelParams, v.type, v.value);
            try self.decls.append(self.alloc, .{ .def = .{
                .name = head.name,
                .level_params = head.level_params,
                .type = head.type,
                .value = head.value.?,
                .hints = hints,
                .is_unsafe = v.safety != .safe,
                .all_len = @intCast(v.all.len),
            } });
        } else if (line.thm) |v| {
            try self.checkNameRefs(v.all);
            const head = try self.declHead(v.name, v.levelParams, v.type, v.value);
            try self.decls.append(self.alloc, .{ .thm = .{
                .name = head.name,
                .level_params = head.level_params,
                .type = head.type,
                .value = head.value.?,
                .all_len = @intCast(v.all.len),
            } });
        } else if (line.@"opaque") |v| {
            try self.checkNameRefs(v.all);
            const head = try self.declHead(v.name, v.levelParams, v.type, v.value);
            try self.decls.append(self.alloc, .{ .@"opaque" = .{
                .name = head.name,
                .level_params = head.level_params,
                .type = head.type,
                .value = head.value.?,
                .is_unsafe = v.isUnsafe,
                .all_len = @intCast(v.all.len),
            } });
        } else if (line.quot) |v| {
            const head = try self.declHead(v.name, v.levelParams, v.type, null);
            try self.decls.append(self.alloc, .{ .quot = .{
                .name = head.name,
                .level_params = head.level_params,
                .type = head.type,
                .kind = v.kind,
            } });
        } else if (line.inductive) |v| {
            try self.addInductive(v);
        } else return error.Invalid;
    }

    fn addInductive(self: *Builder, v: Inductive) Error!void {
        if (v.types.len == 0) return error.Invalid;

        var first_name: ?*const Name = null;
        for (v.types) |t| {
            const name = try self.nameRef(t.name);
            try self.declareName(name);
            if (first_name == null) first_name = name;
            _ = try self.levelParams(t.levelParams);
            _ = try self.exprRef(t.type);
            try self.checkNameRefs(t.all);
            try self.checkNameRefs(t.ctors);
        }
        for (v.ctors) |ct| {
            try self.declareName(try self.nameRef(ct.name));
            _ = try self.levelParams(ct.levelParams);
            _ = try self.exprRef(ct.type);
            _ = try self.nameRef(ct.induct);
        }
        for (v.recs) |r| {
            try self.declareName(try self.nameRef(r.name));
            _ = try self.levelParams(r.levelParams);
            _ = try self.exprRef(r.type);
            try self.checkNameRefs(r.all);
            for (r.rules) |rule| {
                _ = try self.nameRef(rule.ctor);
                _ = try self.exprRef(rule.rhs);
            }
        }

        try self.decls.append(self.alloc, .{ .inductive = .{
            .name = first_name.?,
            .num_types = @intCast(v.types.len),
            .num_ctors = @intCast(v.ctors.len),
            .num_recs = @intCast(v.recs.len),
        } });
    }
};

/// The two `std.json.Value` fields (`hints`, `mdata.data`) are parsed
/// recursively by std.json, so a deeply nested value there could overflow
/// the stack. Lines containing them get a bracket-depth pre-scan; every
/// other line's nesting is bounded by the schema itself.
fn checkValueDepth(line: []const u8) Error!void {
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

pub fn parse(alloc: Allocator, src: []const u8) Error!Env {
    var b = Builder.init(alloc, src);
    try b.seedPredefined();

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
            Line,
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
            format_version = try b.keepStr(meta.format.version);
            if (!std.mem.startsWith(u8, format_version, "3."))
                return error.Unsupported;
            lean_version = try b.keepStr(meta.lean.version);
            seen_meta = true;
        } else if (line.in) |idx| {
            if (line.il != null or line.ie != null) return error.Invalid;
            try b.addName(idx, &line);
        } else if (line.il) |idx| {
            if (line.ie != null) return error.Invalid;
            try b.addLevel(idx, &line);
        } else if (line.ie) |idx| {
            try b.addExpr(idx, &line);
        } else {
            try b.addDecl(&line);
        }
        seen_any = true;
    }
    if (!seen_meta) return error.Unsupported;

    return .{
        .names = b.names.items,
        .levels = b.levels.items,
        .exprs = b.exprs.items,
        .decls = b.decls.items,
        .format_version = format_version,
        .lean_version = lean_version,
    };
}

const meta_line =
    \\{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"x","version":"4.36.0"}}}
    \\
;

test "parse basicDef" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const env = try parse(arena.allocator(), meta_line ++
        \\{"in":1,"str":{"pre":0,"str":"basicDef"}}
        \\{"il":1,"succ":0}
        \\{"ie":0,"sort":1}
        \\{"ie":1,"sort":0}
        \\{"def":{"all":[1],"hints":"opaque","levelParams":[],"name":1,"safety":"safe","type":0,"value":1}}
        \\
    );
    try std.testing.expectEqual(@as(usize, 1), env.decls.len);
    try std.testing.expectEqual(@as(usize, 2), env.exprs.len);
    try std.testing.expectEqual(DeclKind.def, std.meta.activeTag(env.decls[0]));
}

test "duplicate index and dangling reference are invalid" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try std.testing.expectError(error.Invalid, parse(a, meta_line ++
        \\{"ie":0,"sort":0}
        \\{"ie":0,"sort":0}
        \\
    ));
    try std.testing.expectError(error.Invalid, parse(a, meta_line ++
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
    const env = try parse(arena.allocator(), meta_line ++
        \\{"in":1,"str":{"pre":0,"str":"aé"}}
        \\{"in":2,"str":{"pre":0,"str":"plain"}}
        \\
    );
    try std.testing.expectEqualStrings("a\xc3\xa9", env.names[1].str.str);
    try std.testing.expectEqualStrings("plain", env.names[2].str.str);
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
