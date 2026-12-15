//! lean4export NDJSON -> struct-of-arrays tables.
//!
//! The export format (version 3.1.0) is one JSON object per line: a `meta`
//! header, then Name / Level / Expr definitions carrying explicit indices
//! (`in` / `il` / `ie`), interleaved with declarations. Indices must be
//! defined before use and may not be redefined.
//!
//! Parsing is typed: `Line` below is the schema, and
//! `std.json.parseFromSliceLeaky` generates a parser for it at comptime.
//! Each line is parsed into a scratch arena that is reset per line, then
//! converted into the SoA tables; strings without escapes stay as slices
//! into the input buffer, so `Env` borrows from `src` and must not
//! outlive it.
//!
//! Error discipline, following the Arena scoring (a wrong accept is far
//! worse than a decline):
//!   - `error.Invalid`     -> the input is malformed / ill-formed: reject (1)
//!   - `error.Unsupported` -> well-formed but beyond this checker: decline (2)
//!
//! Terms live in SoA tables addressed by u32 slots. The export's own
//! indices are translated through hash maps, so a sparse or huge index in
//! adversarial input cannot force a huge allocation.

const std = @import("std");
const Allocator = std.mem.Allocator;

pub const Error = error{ Invalid, Unsupported, OutOfMemory };

pub const NameKind = enum { anonymous, str, num };
pub const LevelKind = enum { zero, succ, max, imax, param };
pub const ExprKind = enum {
    bvar,
    sort,
    @"const",
    app,
    lam,
    forall_e,
    let_e,
    proj,
    nat_val,
    str_val,
    mdata,
};
pub const DeclKind = enum { axiom, def, thm, @"opaque", quot, inductive };

pub const Hints = union(enum) {
    @"opaque",
    abbrev,
    regular: u32,
};

pub const Decl = struct {
    kind: DeclKind,
    /// Canonical (structural) name id; 0 is the anonymous name.
    name: u32,
    name_slot: u32 = 0,
    level_params: []const u32 = &.{}, // name slots
    type_expr: ?u32 = null,
    value_expr: ?u32 = null,
    /// Unsafe / partial declarations: safe declarations may not use them.
    is_unsafe: bool = false,
    hints: Hints = .@"opaque",
    /// Size of the mutual group (`all`); >1 is not yet supported.
    all_len: u32 = 1,
    /// For inductives: counts of types / ctors / recs.
    aux: [3]u32 = .{ 0, 0, 0 },
};

pub const Env = struct {
    // Names (SoA). Slot 0 is the predefined anonymous name.
    name_kind: []const NameKind,
    name_pre: []const u32, // slot of the prefix name
    name_canon: []const u32, // structural identity, for collision checks
    name_str: []const []const u8,
    name_num: []const u64,

    // Levels (SoA). Slot 0 is the predefined level zero.
    level_kind: []const LevelKind,
    level_a: []const u32,
    level_b: []const u32,

    // Expressions (SoA). Field meaning depends on kind:
    //   bvar:  aux = de Bruijn index
    //   sort:  a = level slot
    //   const: a = name slot, pool[off..off+len] = universe level slots
    //   app:   a = fn, b = arg
    //   lam / forall_e: a = binder name slot, b = type, c = body,
    //                   aux = binderInfo (0 default, 1 implicit,
    //                         2 strictImplicit, 3 instImplicit)
    //   let_e: a = name slot, b = type, c = value, d = body, aux = nondep
    //   proj:  a = type name slot, b = struct expr, aux = field index
    //   nat_val / str_val: data = literal text
    //   mdata: a = inner expr
    expr_kind: []const ExprKind,
    expr_a: []const u32,
    expr_b: []const u32,
    expr_c: []const u32,
    expr_d: []const u32,
    expr_aux: []const u64,
    expr_data: []const []const u8,
    expr_pool_off: []const u32,
    expr_pool_len: []const u32,
    pool: []const u32,

    decls: []const Decl,
    format_version: []const u8,
    lean_version: []const u8,

    pub fn declCount(self: *const Env, kind: DeclKind) usize {
        var n: usize = 0;
        for (self.decls) |d| {
            if (d.kind == kind) n += 1;
        }
        return n;
    }
};

// -- export schema --------------------------------------------------------
//
// One struct per line shape. `hints` and `mdata.data` are the only fields
// without a fixed shape (string-or-object, and arbitrary metadata), so
// they stay as `std.json.Value` and are validated by hand.

const BinderInfo = enum { default, implicit, strictImplicit, instImplicit };
const Safety = enum { unsafe, safe, partial };

const NameStr = struct { pre: u32, str: []const u8 };
const NameNum = struct { pre: u32, i: u32 };
const Const = struct { name: u32, us: []const u32 };
const App = struct { @"fn": u32, arg: u32 };
const Binder = struct {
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
    kind: enum { type, ctor, lift, ind },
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
    lam: ?Binder = null,
    in: ?u32 = null,
    forallE: ?Binder = null,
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

const Builder = struct {
    alloc: Allocator,
    src: []const u8,

    name_index: std.AutoHashMap(u32, u32),
    level_index: std.AutoHashMap(u32, u32),
    expr_index: std.AutoHashMap(u32, u32),

    name_kind: std.ArrayList(NameKind) = .empty,
    name_pre: std.ArrayList(u32) = .empty,
    name_canon: std.ArrayList(u32) = .empty,
    name_str: std.ArrayList([]const u8) = .empty,
    name_num: std.ArrayList(u64) = .empty,
    canon_of: std.StringHashMap(u32),
    next_canon: u32 = 1, // 0 = anonymous

    level_kind: std.ArrayList(LevelKind) = .empty,
    level_a: std.ArrayList(u32) = .empty,
    level_b: std.ArrayList(u32) = .empty,

    expr_kind: std.ArrayList(ExprKind) = .empty,
    expr_a: std.ArrayList(u32) = .empty,
    expr_b: std.ArrayList(u32) = .empty,
    expr_c: std.ArrayList(u32) = .empty,
    expr_d: std.ArrayList(u32) = .empty,
    expr_aux: std.ArrayList(u64) = .empty,
    expr_data: std.ArrayList([]const u8) = .empty,
    expr_pool_off: std.ArrayList(u32) = .empty,
    expr_pool_len: std.ArrayList(u32) = .empty,
    pool: std.ArrayList(u32) = .empty,

    decls: std.ArrayList(Decl) = .empty,
    declared: std.AutoHashMap(u32, void),

    fn init(alloc: Allocator, src: []const u8) Builder {
        return .{
            .alloc = alloc,
            .src = src,
            .name_index = .init(alloc),
            .level_index = .init(alloc),
            .expr_index = .init(alloc),
            .canon_of = .init(alloc),
            .declared = .init(alloc),
        };
    }

    fn seedPredefined(self: *Builder) Error!void {
        try self.name_index.put(0, 0);
        try self.name_kind.append(self.alloc, .anonymous);
        try self.name_pre.append(self.alloc, 0);
        try self.name_canon.append(self.alloc, 0);
        try self.name_str.append(self.alloc, "");
        try self.name_num.append(self.alloc, 0);

        try self.level_index.put(0, 0);
        try self.level_kind.append(self.alloc, .zero);
        try self.level_a.append(self.alloc, 0);
        try self.level_b.append(self.alloc, 0);
    }

    /// Strings parsed without escapes borrow from `src`; escaped ones
    /// live in the per-line scratch arena and must be copied out.
    fn keepStr(self: *Builder, s: []const u8) Error![]const u8 {
        const base = @intFromPtr(self.src.ptr);
        const p = @intFromPtr(s.ptr);
        if (p >= base and p + s.len <= base + self.src.len) return s;
        return self.alloc.dupe(u8, s);
    }

    fn nameRef(self: *Builder, idx: u32) Error!u32 {
        return self.name_index.get(idx) orelse error.Invalid;
    }

    fn levelRef(self: *Builder, idx: u32) Error!u32 {
        return self.level_index.get(idx) orelse error.Invalid;
    }

    fn exprRef(self: *Builder, idx: u32) Error!u32 {
        return self.expr_index.get(idx) orelse error.Invalid;
    }

    fn nameRefList(self: *Builder, idxs: []const u32) Error![]const u32 {
        const out = try self.alloc.alloc(u32, idxs.len);
        for (idxs, out) |idx, *slot| slot.* = try self.nameRef(idx);
        return out;
    }

    fn checkNameRefs(self: *Builder, idxs: []const u32) Error!void {
        for (idxs) |idx| _ = try self.nameRef(idx);
    }

    fn levelParams(self: *Builder, idxs: []const u32) Error![]const u32 {
        const params = try self.nameRefList(idxs);
        for (params, 0..) |p, i| {
            for (params[i + 1 ..]) |q| {
                if (self.name_canon.items[p] == self.name_canon.items[q])
                    return error.Invalid; // duplicate universe parameter
            }
        }
        return params;
    }

    fn declareName(self: *Builder, name_slot: u32) Error!u32 {
        const canon = self.name_canon.items[name_slot];
        if (canon == 0) return error.Invalid; // anonymous declaration name
        const gop = try self.declared.getOrPut(canon);
        if (gop.found_existing) return error.Invalid; // name collision
        return canon;
    }

    // -- names -------------------------------------------------------------

    fn addName(self: *Builder, idx: u32, line: *const Line) Error!void {
        if (self.name_index.contains(idx)) return error.Invalid;
        const slot: u32 = @intCast(self.name_kind.items.len);

        if (line.str) |s| {
            const pre = try self.nameRef(s.pre);
            const str = try self.keepStr(s.str);
            const canon = try self.internCanon(pre, .str, str, 0);
            try self.name_kind.append(self.alloc, .str);
            try self.name_pre.append(self.alloc, pre);
            try self.name_canon.append(self.alloc, canon);
            try self.name_str.append(self.alloc, str);
            try self.name_num.append(self.alloc, 0);
        } else if (line.num) |n| {
            const pre = try self.nameRef(n.pre);
            const canon = try self.internCanon(pre, .num, "", n.i);
            try self.name_kind.append(self.alloc, .num);
            try self.name_pre.append(self.alloc, pre);
            try self.name_canon.append(self.alloc, canon);
            try self.name_str.append(self.alloc, "");
            try self.name_num.append(self.alloc, n.i);
        } else return error.Invalid;

        try self.name_index.put(idx, slot);
    }

    fn internCanon(
        self: *Builder,
        pre_slot: u32,
        kind: NameKind,
        str: []const u8,
        num: u64,
    ) Error!u32 {
        const pre_canon = self.name_canon.items[pre_slot];
        const key = switch (kind) {
            .str => try std.fmt.allocPrint(
                self.alloc,
                "{d}\x00s{s}",
                .{ pre_canon, str },
            ),
            .num => try std.fmt.allocPrint(
                self.alloc,
                "{d}\x00n{d}",
                .{ pre_canon, num },
            ),
            .anonymous => unreachable,
        };
        const gop = try self.canon_of.getOrPut(key);
        if (!gop.found_existing) {
            gop.value_ptr.* = self.next_canon;
            self.next_canon += 1;
        }
        return gop.value_ptr.*;
    }

    // -- levels ------------------------------------------------------------

    fn addLevel(self: *Builder, idx: u32, line: *const Line) Error!void {
        if (self.level_index.contains(idx)) return error.Invalid;
        const slot: u32 = @intCast(self.level_kind.items.len);

        var kind: LevelKind = undefined;
        var a: u32 = 0;
        var b: u32 = 0;
        if (line.succ) |v| {
            kind = .succ;
            a = try self.levelRef(v);
        } else if (line.max) |v| {
            kind = .max;
            a = try self.levelRef(v[0]);
            b = try self.levelRef(v[1]);
        } else if (line.imax) |v| {
            kind = .imax;
            a = try self.levelRef(v[0]);
            b = try self.levelRef(v[1]);
        } else if (line.param) |v| {
            kind = .param;
            a = try self.nameRef(v);
        } else return error.Invalid;

        try self.level_kind.append(self.alloc, kind);
        try self.level_a.append(self.alloc, a);
        try self.level_b.append(self.alloc, b);
        try self.level_index.put(idx, slot);
    }

    // -- expressions ---------------------------------------------------------

    fn addExpr(self: *Builder, idx: u32, line: *const Line) Error!void {
        if (self.expr_index.contains(idx)) return error.Invalid;
        const slot: u32 = @intCast(self.expr_kind.items.len);

        var kind: ExprKind = undefined;
        var a: u32 = 0;
        var b: u32 = 0;
        var c: u32 = 0;
        var d: u32 = 0;
        var aux: u64 = 0;
        var data: []const u8 = "";
        var pool_off: u32 = @intCast(self.pool.items.len);
        var pool_len: u32 = 0;

        if (line.bvar) |v| {
            kind = .bvar;
            aux = v;
        } else if (line.sort) |v| {
            kind = .sort;
            a = try self.levelRef(v);
        } else if (line.@"const") |v| {
            kind = .@"const";
            a = try self.nameRef(v.name);
            for (v.us) |u| {
                try self.pool.append(self.alloc, try self.levelRef(u));
                pool_len += 1;
            }
        } else if (line.app) |v| {
            kind = .app;
            a = try self.exprRef(v.@"fn");
            b = try self.exprRef(v.arg);
        } else if (line.lam) |v| {
            kind = .lam;
            a = try self.nameRef(v.name);
            b = try self.exprRef(v.type);
            c = try self.exprRef(v.body);
            aux = @intFromEnum(v.binderInfo);
        } else if (line.forallE) |v| {
            kind = .forall_e;
            a = try self.nameRef(v.name);
            b = try self.exprRef(v.type);
            c = try self.exprRef(v.body);
            aux = @intFromEnum(v.binderInfo);
        } else if (line.letE) |v| {
            kind = .let_e;
            a = try self.nameRef(v.name);
            b = try self.exprRef(v.type);
            c = try self.exprRef(v.value);
            d = try self.exprRef(v.body);
            aux = @intFromBool(v.nondep);
        } else if (line.proj) |v| {
            kind = .proj;
            a = try self.nameRef(v.typeName);
            b = try self.exprRef(v.@"struct");
            aux = v.idx;
        } else if (line.natVal) |v| {
            kind = .nat_val;
            data = try self.keepStr(v);
            if (data.len == 0) return error.Invalid;
            for (data) |ch| {
                if (!std.ascii.isDigit(ch)) return error.Invalid;
            }
        } else if (line.strVal) |v| {
            kind = .str_val;
            data = try self.keepStr(v);
        } else if (line.mdata) |v| {
            kind = .mdata;
            a = try self.exprRef(v.expr);
        } else return error.Invalid;

        if (kind != .@"const") pool_off = 0;
        try self.expr_kind.append(self.alloc, kind);
        try self.expr_a.append(self.alloc, a);
        try self.expr_b.append(self.alloc, b);
        try self.expr_c.append(self.alloc, c);
        try self.expr_d.append(self.alloc, d);
        try self.expr_aux.append(self.alloc, aux);
        try self.expr_data.append(self.alloc, data);
        try self.expr_pool_off.append(self.alloc, pool_off);
        try self.expr_pool_len.append(self.alloc, pool_len);
        try self.expr_index.put(idx, slot);
    }

    // -- declarations --------------------------------------------------------

    const DeclOpts = struct {
        is_unsafe: bool = false,
        hints: Hints = .@"opaque",
        all_len: u32 = 1,
    };

    fn addSimpleDecl(
        self: *Builder,
        kind: DeclKind,
        name_idx: u32,
        level_params: []const u32,
        type_idx: u32,
        value_idx: ?u32,
        opts: DeclOpts,
    ) Error!void {
        const name_slot = try self.nameRef(name_idx);
        try self.decls.append(self.alloc, .{
            .kind = kind,
            .name = try self.declareName(name_slot),
            .name_slot = name_slot,
            .level_params = try self.levelParams(level_params),
            .type_expr = try self.exprRef(type_idx),
            .value_expr = if (value_idx) |v| try self.exprRef(v) else null,
            .is_unsafe = opts.is_unsafe,
            .hints = opts.hints,
            .all_len = opts.all_len,
        });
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
            try self.addSimpleDecl(.axiom, v.name, v.levelParams, v.type, null, .{
                .is_unsafe = v.isUnsafe,
            });
        } else if (line.def) |v| {
            try self.checkNameRefs(v.all);
            try self.addSimpleDecl(.def, v.name, v.levelParams, v.type, v.value, .{
                .is_unsafe = v.safety != .safe,
                .hints = try parseHints(v.hints),
                .all_len = @intCast(v.all.len),
            });
        } else if (line.thm) |v| {
            try self.checkNameRefs(v.all);
            try self.addSimpleDecl(.thm, v.name, v.levelParams, v.type, v.value, .{
                .all_len = @intCast(v.all.len),
            });
        } else if (line.@"opaque") |v| {
            try self.checkNameRefs(v.all);
            try self.addSimpleDecl(.@"opaque", v.name, v.levelParams, v.type, v.value, .{
                .is_unsafe = v.isUnsafe,
                .all_len = @intCast(v.all.len),
            });
        } else if (line.quot) |v| {
            try self.addSimpleDecl(.quot, v.name, v.levelParams, v.type, null, .{});
        } else if (line.inductive) |v| {
            try self.addInductive(v);
        } else return error.Invalid;
    }

    fn addInductive(self: *Builder, v: Inductive) Error!void {
        if (v.types.len == 0) return error.Invalid;

        var first_name: ?u32 = null;
        for (v.types) |t| {
            const canon = try self.declareName(try self.nameRef(t.name));
            if (first_name == null) first_name = canon;
            _ = try self.levelParams(t.levelParams);
            _ = try self.exprRef(t.type);
            try self.checkNameRefs(t.all);
            try self.checkNameRefs(t.ctors);
        }
        for (v.ctors) |ct| {
            _ = try self.declareName(try self.nameRef(ct.name));
            _ = try self.levelParams(ct.levelParams);
            _ = try self.exprRef(ct.type);
            _ = try self.nameRef(ct.induct);
        }
        for (v.recs) |r| {
            _ = try self.declareName(try self.nameRef(r.name));
            _ = try self.levelParams(r.levelParams);
            _ = try self.exprRef(r.type);
            try self.checkNameRefs(r.all);
            for (r.rules) |rule| {
                _ = try self.nameRef(rule.ctor);
                _ = try self.exprRef(rule.rhs);
            }
        }

        try self.decls.append(self.alloc, .{
            .kind = .inductive,
            .name = first_name.?,
            .aux = .{
                @intCast(v.types.len),
                @intCast(v.ctors.len),
                @intCast(v.recs.len),
            },
        });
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
        .name_kind = b.name_kind.items,
        .name_pre = b.name_pre.items,
        .name_canon = b.name_canon.items,
        .name_str = b.name_str.items,
        .name_num = b.name_num.items,
        .level_kind = b.level_kind.items,
        .level_a = b.level_a.items,
        .level_b = b.level_b.items,
        .expr_kind = b.expr_kind.items,
        .expr_a = b.expr_a.items,
        .expr_b = b.expr_b.items,
        .expr_c = b.expr_c.items,
        .expr_d = b.expr_d.items,
        .expr_aux = b.expr_aux.items,
        .expr_data = b.expr_data.items,
        .expr_pool_off = b.expr_pool_off.items,
        .expr_pool_len = b.expr_pool_len.items,
        .pool = b.pool.items,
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
    try std.testing.expectEqual(@as(usize, 2), env.expr_kind.len);
    try std.testing.expectEqual(DeclKind.def, env.decls[0].kind);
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
    try std.testing.expectEqualStrings("a\xc3\xa9", env.name_str[1]);
    try std.testing.expectEqualStrings("plain", env.name_str[2]);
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
