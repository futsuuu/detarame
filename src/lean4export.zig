//! Parse lean4export NDJSON (format 3.1.0) into names, levels,
//! expressions and declarations.
//!
//! `Env` borrows from the input buffer and must not outlive it.
//! `error.Invalid` means the input is malformed or ill-formed;
//! `error.Unsupported` means it is well-formed but beyond this checker.

const std = @import("std");
const Allocator = std.mem.Allocator;

/// Errors reported by `parse`. The caller maps `Invalid` to a reject
/// and `Unsupported` to a decline; neither is ever an accept.
pub const Error = error{
    /// The input is malformed or ill-formed: bad JSON, duplicate or
    /// dangling indices, colliding declaration names, and the like.
    Invalid,
    /// The input is well-formed but beyond this checker: an unknown
    /// shape, an unsupported format version, or nesting too deep to
    /// parse safely.
    Unsupported,
    /// The allocator passed to `parse` ran out of memory.
    OutOfMemory,
};

/// A Lean name. Parsed names are interned, so within one `Env` name
/// identity is pointer equality: two occurrences of the same name are
/// the same `*const Name`. Nodes are immutable and live as long as
/// the allocator passed to `parse`.
pub const Name = union(enum) {
    /// The root name, prefix of every top-level name.
    anonymous,
    /// `pre` extended by one string component. `str` borrows from the
    /// input buffer or from the parse allocator; either way it lives
    /// as long as the `Env`.
    str: struct { pre: *const Name, str: []const u8 },
    /// `pre` extended by one numeric component.
    num: struct { pre: *const Name, i: u64 },
};

/// A standalone anonymous name for constructing names outside a
/// parse. It is not pointer-identical to the interned anonymous
/// name inside an `Env` (`env.names[0]`).
pub const anonymous_name: Name = .anonymous;

/// The two operands of a `max` or `imax` level.
pub const LevelPair = struct { lhs: *const Level, rhs: *const Level };

/// A universe level. Levels are not interned: pointer equality only
/// means the same node, and semantic equality is the checker's
/// decision procedure, not structural equality. Nodes are immutable
/// and live as long as the allocator passed to `parse`.
pub const Level = union(enum) {
    /// Level 0, the level of `Prop`.
    zero,
    /// The successor of a level.
    succ: *const Level,
    /// The maximum of two levels.
    max: LevelPair,
    /// `imax lhs rhs`: `max lhs rhs` when `rhs` is nonzero, else 0.
    imax: LevelPair,
    /// A universe parameter, identified by its interned name.
    param: *const Name,
};

/// The shared zero level. `parse` seeds `env.levels[0]` with a
/// pointer to this value, so parsed references to level index 0 are
/// pointer-identical to it.
pub const zero_level: Level = .zero;

/// How a binder's argument is supplied, as exported. Carried through
/// checking unchanged; definitional equality ignores it.
pub const BinderInfo = enum {
    /// Explicit argument.
    default,
    /// Implicit argument, inferred by unification.
    implicit,
    /// Strict implicit argument.
    strictImplicit,
    /// Instance-implicit argument, found by typeclass resolution.
    instImplicit,
};

/// The shared shape of `lam` and `forall_e`: one binder over `body`.
/// `body` is in the scope of the binder, so `bvar 0` there refers to
/// this binder.
pub const Binder = struct {
    /// The binder's name. It carries no identity for checking; two
    /// binders differing only in name are definitionally equal.
    name: *const Name,
    /// The binder's type, in the scope outside the binder.
    type: *const Expr,
    /// The body, in the scope of the binder.
    body: *const Expr,
    binder_info: BinderInfo,
};

/// An expression. Nodes are immutable, shared freely (the graph is a
/// DAG, not a tree), and live as long as the allocator passed to
/// `parse`. There is no mdata variant: metadata is transparent to
/// the kernel, so the parser resolves an mdata index directly to the
/// inner expression, and callers never see it.
pub const Expr = union(enum) {
    /// A de Bruijn index: 0 is the innermost enclosing binder. Wider
    /// than the export's u32 because shifting a term under binders
    /// can push an index past the exported range.
    bvar: u64,
    /// `Sort level`; `sort` of zero is `Prop`.
    sort: *const Level,
    /// A declaration reference. `levels` instantiates the
    /// declaration's level parameters in order; its length must
    /// match the declaration's parameter count, which the checker
    /// verifies, not the parser.
    @"const": struct {
        name: *const Name,
        levels: []const *const Level,
    },
    /// Function application.
    app: struct { @"fn": *const Expr, arg: *const Expr },
    /// Lambda abstraction.
    lam: Binder,
    /// Dependent function type.
    forall_e: Binder,
    /// Let binding. `body` is in the scope of the binder; `value`
    /// and `type` are not.
    let_e: struct {
        name: *const Name,
        type: *const Expr,
        value: *const Expr,
        body: *const Expr,
        /// The let's value does not occur in the body's type, so
        /// checking may substitute it away (zeta reduction).
        nondep: bool,
    },
    /// Projection of field `idx` from a structure value. The checker
    /// currently declines expressions containing projections.
    proj: struct {
        /// The structure type's name.
        type_name: *const Name,
        /// Zero-based field index.
        idx: u32,
        /// The structure value being projected.
        @"struct": *const Expr,
    },
    /// A Nat literal as decimal digits, validated by the parser.
    /// The checker currently declines Nat literals.
    nat_val: []const u8,
    /// A String literal. The checker currently declines String
    /// literals.
    str_val: []const u8,
};

/// Reducibility hints for a definition, as exported. Carried for
/// completeness; the checker does not consult them when unfolding.
pub const Hints = union(enum) {
    /// Unfold only when nothing else applies.
    @"opaque",
    /// Unfold eagerly.
    abbrev,
    /// Unfold at the given height; higher unfolds earlier.
    regular: u32,
};

/// Which of the four quotient declarations this is. The checker
/// currently declines quotient declarations wholesale, so this is
/// only carried through.
pub const QuotKind = enum {
    /// `Quot` itself.
    type,
    /// `Quot.mk`.
    ctor,
    /// `Quot.lift`.
    lift,
    /// `Quot.ind`.
    ind,
};

/// One declaration. Every variant's `name` is interned and unique
/// within the `Env` (collisions, including renamed duplicates, are
/// `error.Invalid` at parse time), and `level_params` has no
/// repeats. `type` and `value` are in the scope of `level_params`
/// only. The checker declines `quot` and `inductive` declarations
/// and mutual groups (`all_len > 1`); everything else it checks.
pub const Decl = union(enum) {
    /// A declaration without a value. Safe declarations may not
    /// reference it when `is_unsafe` is set.
    axiom: struct {
        name: *const Name,
        level_params: []const *const Name,
        type: *const Expr,
        is_unsafe: bool,
    },
    /// A definition. When `is_unsafe` is set (unsafe or partial),
    /// the value is recorded but not checked and never unfolded,
    /// and safe declarations may not reference it.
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
    /// A theorem: like `def`, but `type` must be a `Prop` and the
    /// value is a proof. Theorems are never unsafe.
    thm: struct {
        name: *const Name,
        level_params: []const *const Name,
        type: *const Expr,
        value: *const Expr,
        /// Size of the mutual group (`all`); >1 is not yet supported.
        all_len: u32,
    },
    /// An opaque definition: the value exists but is never unfolded
    /// during checking.
    @"opaque": struct {
        name: *const Name,
        level_params: []const *const Name,
        type: *const Expr,
        value: *const Expr,
        /// Safe declarations may not reference it when set.
        is_unsafe: bool,
        /// Size of the mutual group (`all`); >1 is not yet supported.
        all_len: u32,
    },
    /// One of the four quotient declarations. Declined by the
    /// checker; only the head information is kept.
    quot: struct {
        name: *const Name,
        level_params: []const *const Name,
        type: *const Expr,
        kind: QuotKind,
    },
    /// Only the first type's name and the group sizes are kept for now;
    /// the checker declines inductive declarations wholesale. The
    /// names of all types, constructors and recursors are still
    /// registered, so later declarations colliding with them are
    /// `error.Invalid`.
    inductive: struct {
        /// Name of the first type in the group.
        name: *const Name,
        /// Number of types in the mutual group.
        num_types: u32,
        /// Total constructors across the group.
        num_ctors: u32,
        /// Total recursors across the group.
        num_recs: u32,
    },

    /// The declaration's name, whichever variant it is.
    pub fn name(self: Decl) *const Name {
        return switch (self) {
            inline else => |d| d.name,
        };
    }
};

/// The tag of a `Decl`, for counting and dispatch without the
/// payload.
pub const DeclKind = std.meta.Tag(Decl);

/// A parsed export. Everything reachable from an `Env` lives as
/// long as the allocator passed to `parse`, and string fields may
/// borrow from the input buffer, so the `Env` must not outlive
/// either. There is no deinit; release is the allocator's business
/// (callers use an arena).
pub const Env = struct {
    /// Every defined name in definition order; `names[0]` is anonymous.
    names: []const *const Name,
    /// Every defined level in definition order; `levels[0]` is zero.
    levels: []const *const Level,
    /// Every defined expression in definition order.
    exprs: []const *const Expr,
    /// Every declaration in definition order. A declaration only
    /// references names, levels and expressions defined before it,
    /// so checking in order never needs a later declaration, except
    /// within a mutual group.
    decls: []const Decl,
    /// The export format version from the meta header, e.g. "3.1.0".
    /// `parse` only accepts 3.x.
    format_version: []const u8,
    /// The Lean version that produced the export, from the meta
    /// header. Informational only.
    lean_version: []const u8,

    /// How many declarations of the given kind the export contains.
    pub fn declCount(self: *const Env, kind: DeclKind) usize {
        var n: usize = 0;
        for (self.decls) |d| {
            if (std.meta.activeTag(d) == kind) n += 1;
        }
        return n;
    }
};

/// The `safety` field of an exported definition. Anything but
/// `safe` becomes `is_unsafe` on the parsed `Decl`.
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

/// The schema for one export line: an index field (`in`/`il`/`ie`)
/// plus exactly one payload, or a declaration / meta payload alone.
/// `hints` and `mdata.data` have no fixed shape, so they stay as
/// `std.json.Value` and are validated by hand. Field order is
/// roughly by frequency in real exports, because std.json
/// dispatches struct fields by linear scan in declaration order.
/// The payload structs above mirror the export's JSON field names;
/// their `u32` fields are export indices, resolved by `Builder`.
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

// Hash/equality for name interning. Prefixes are already interned when
// a name is built, so comparing them by pointer is structural equality.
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

    // The export's indices are translated through maps, so a sparse or
    // huge index cannot force a huge allocation. Indices must be
    // defined before use and may not be redefined.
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

    // Names are interned structurally, so name identity is pointer
    // equality. That is what makes renamed-duplicate declaration
    // collisions detectable in declareName.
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

    // Strings parsed without escapes borrow from `src`; escaped ones
    // live in the per-line scratch arena and must be copied out.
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
                if (p == q) return error.Invalid;
            }
        }
        return params;
    }

    fn declareName(self: *Builder, name: *const Name) Error!void {
        if (name.* == .anonymous) return error.Invalid;
        const gop = try self.declared.getOrPut(name);
        if (gop.found_existing) return error.Invalid;
    }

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

    // The parts every simple declaration shares, validated in one
    // place: fresh name, no repeated level parameters, existing indices.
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

// The two `std.json.Value` fields (`hints`, `mdata.data`) are parsed
// recursively by std.json, so a deeply nested value there could
// overflow the stack. Lines containing them get a bracket-depth
// pre-scan; every other line's nesting is bounded by the schema.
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

/// Parse a whole lean4export NDJSON document into an `Env`.
///
/// The meta header must come first and declare a 3.x format
/// version. Indices must be defined before use and may not be
/// redefined; declaration names must not collide. Violations are
/// `error.Invalid`; unknown shapes and unsupported format versions
/// are `error.Unsupported`.
///
/// Everything in the returned `Env` is allocated from `alloc`,
/// which should be an arena: there is no per-node freeing, and on
/// error the partial graph is simply abandoned to the allocator.
/// The `Env` borrows from `src` and must not outlive it.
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
