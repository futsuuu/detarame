//! Type checker core (milestone 2).
//!
//! Supported: axiom / def / thm / opaque declarations over
//! sort / const / app / lam / forall / let / bvar, with universe levels
//! (succ / max / imax / param), beta / delta / zeta reduction, eta and
//! proof irrelevance in definitional equality.
//!
//! Not yet supported (declined, never accepted): inductive and quotient
//! declarations, projections, Nat/String literals, mutual groups.
//! Unsafe / partial declarations are recorded but not checked, and safe
//! declarations may not reference them.
//!
//! Terms are hash-consed DAG nodes in SoA tables, converted from the
//! export's expression slots. Substitution and shifting are memoized.
//! A fuel budget and a recursion-depth limit turn non-terminating or
//! adversarial inputs into declines instead of hangs or stack overflows.

const std = @import("std");
const Allocator = std.mem.Allocator;
const export_mod = @import("export.zig");
const Env = export_mod.Env;
const Error = export_mod.Error;

// -- levels -----------------------------------------------------------------

const LevelKind = enum { zero, succ, max, imax, param };
const LevelNode = struct {
    kind: LevelKind,
    a: u32 = 0,
    b: u32 = 0,
    param: u32 = 0, // canonical name id, for .param
};

// -- terms ------------------------------------------------------------------

const TermKind = enum { bvar, sort, @"const", app, lam, forall_e, let_e };
const TermNode = struct {
    kind: TermKind,
    a: u32 = 0,
    b: u32 = 0,
    c: u32 = 0,
    aux: u64 = 0,
    // bvar: aux = index
    // sort: a = level id
    // const: a = canonical name id, b = level-pool offset,
    //        c = level-pool length, aux = name slot (for diagnostics)
    // app: a = fn, b = arg
    // lam / forall_e: a = domain, b = body, aux = binderInfo
    // let_e: a = type, b = value, c = body, aux = nondep
};

const DeclInfo = struct {
    kind: export_mod.DeclKind,
    level_params: []const u32, // canonical name ids
    type_term: u32,
    value_term: ?u32,
    is_unsafe: bool,
};

const max_depth = 8192;
const fuel_limit: u64 = 50_000_000;

pub const Checker = struct {
    alloc: Allocator,
    env: *const Env,

    levels: std.ArrayList(LevelNode) = .empty,
    level_intern: std.AutoHashMap(LevelNode, u32),
    level_slot_memo: std.AutoHashMap(u32, u32),

    terms: std.ArrayList(TermNode) = .empty,
    term_intern: std.AutoHashMap(TermNode, u32),
    expr_memo: std.AutoHashMap(u32, u32),
    level_pool: std.ArrayList(u32) = .empty,
    level_list_intern: std.StringHashMap(u32),

    decls: std.AutoHashMap(u32, DeclInfo),

    shift_memo: std.AutoHashMap(ShiftKey, u32),
    subst_memo: std.AutoHashMap(SubstKey, u32),
    whnf_memo: std.AutoHashMap(u32, u32),

    ctx: std.ArrayList(u32) = .empty, // binder types, innermost last
    current_unsafe: bool = false,
    fuel: u64 = fuel_limit,
    depth: usize = 0,

    const ShiftKey = struct { term: u32, delta: u32, cutoff: u32 };
    const SubstKey = struct { term: u32, index: u32, repl: u32 };

    pub fn init(alloc: Allocator, env: *const Env) Checker {
        return .{
            .alloc = alloc,
            .env = env,
            .level_intern = .init(alloc),
            .level_slot_memo = .init(alloc),
            .term_intern = .init(alloc),
            .expr_memo = .init(alloc),
            .level_list_intern = .init(alloc),
            .decls = .init(alloc),
            .shift_memo = .init(alloc),
            .subst_memo = .init(alloc),
            .whnf_memo = .init(alloc),
        };
    }

    fn burn(self: *Checker) Error!void {
        if (self.fuel == 0) return error.Unsupported;
        self.fuel -= 1;
    }

    fn enter(self: *Checker) Error!void {
        try self.burn();
        self.depth += 1;
        if (self.depth > max_depth) return error.Unsupported;
    }

    fn leave(self: *Checker) void {
        self.depth -= 1;
    }

    // -- interning ---------------------------------------------------------

    fn internLevel(self: *Checker, node: LevelNode) Error!u32 {
        const gop = try self.level_intern.getOrPut(node);
        if (!gop.found_existing) {
            gop.value_ptr.* = @intCast(self.levels.items.len);
            try self.levels.append(self.alloc, node);
        }
        return gop.value_ptr.*;
    }

    fn levelZero(self: *Checker) Error!u32 {
        return self.internLevel(.{ .kind = .zero });
    }

    fn levelSucc(self: *Checker, a: u32) Error!u32 {
        return self.internLevel(.{ .kind = .succ, .a = a });
    }

    fn internTerm(self: *Checker, node: TermNode) Error!u32 {
        const gop = try self.term_intern.getOrPut(node);
        if (!gop.found_existing) {
            gop.value_ptr.* = @intCast(self.terms.items.len);
            try self.terms.append(self.alloc, node);
        }
        return gop.value_ptr.*;
    }

    fn internLevelList(self: *Checker, list: []const u32) Error!u32 {
        const bytes = std.mem.sliceAsBytes(list);
        const gop = try self.level_list_intern.getOrPut(bytes);
        if (!gop.found_existing) {
            gop.key_ptr.* = try self.alloc.dupe(u8, bytes);
            gop.value_ptr.* = @intCast(self.level_pool.items.len);
            try self.level_pool.appendSlice(self.alloc, list);
        }
        return gop.value_ptr.*;
    }

    // -- conversion from export tables ---------------------------------------

    fn convertLevel(self: *Checker, slot: u32) Error!u32 {
        if (self.level_slot_memo.get(slot)) |id| return id;
        try self.enter();
        defer self.leave();
        const env = self.env;
        const id = switch (env.level_kind[slot]) {
            .zero => try self.levelZero(),
            .succ => try self.levelSucc(try self.convertLevel(env.level_a[slot])),
            .max => try self.internLevel(.{
                .kind = .max,
                .a = try self.convertLevel(env.level_a[slot]),
                .b = try self.convertLevel(env.level_b[slot]),
            }),
            .imax => try self.internLevel(.{
                .kind = .imax,
                .a = try self.convertLevel(env.level_a[slot]),
                .b = try self.convertLevel(env.level_b[slot]),
            }),
            .param => try self.internLevel(.{
                .kind = .param,
                .param = env.name_canon[env.level_a[slot]],
            }),
        };
        try self.level_slot_memo.put(slot, id);
        return id;
    }

    fn convertExpr(self: *Checker, slot: u32) Error!u32 {
        if (self.expr_memo.get(slot)) |id| return id;
        try self.enter();
        defer self.leave();
        const env = self.env;
        const a = env.expr_a[slot];
        const b = env.expr_b[slot];
        const c = env.expr_c[slot];
        const id = switch (env.expr_kind[slot]) {
            .bvar => try self.internTerm(.{
                .kind = .bvar,
                .aux = env.expr_aux[slot],
            }),
            .sort => try self.internTerm(.{
                .kind = .sort,
                .a = try self.convertLevel(a),
            }),
            .@"const" => blk: {
                const off = env.expr_pool_off[slot];
                const len = env.expr_pool_len[slot];
                const us = try self.alloc.alloc(u32, len);
                for (env.pool[off .. off + len], us) |lvl_slot, *out| {
                    out.* = try self.convertLevel(lvl_slot);
                }
                break :blk try self.internTerm(.{
                    .kind = .@"const",
                    .a = env.name_canon[a],
                    .b = try self.internLevelList(us),
                    .c = len,
                    .aux = a,
                });
            },
            .app => try self.internTerm(.{
                .kind = .app,
                .a = try self.convertExpr(a),
                .b = try self.convertExpr(b),
            }),
            .lam => try self.internTerm(.{
                .kind = .lam,
                .a = try self.convertExpr(b),
                .b = try self.convertExpr(c),
                .aux = env.expr_aux[slot],
            }),
            .forall_e => try self.internTerm(.{
                .kind = .forall_e,
                .a = try self.convertExpr(b),
                .b = try self.convertExpr(c),
                .aux = env.expr_aux[slot],
            }),
            .let_e => try self.internTerm(.{
                .kind = .let_e,
                .a = try self.convertExpr(b),
                .b = try self.convertExpr(c),
                .c = try self.convertExpr(env.expr_d[slot]),
                .aux = env.expr_aux[slot],
            }),
            .mdata => try self.convertExpr(a),
            .proj, .nat_val, .str_val => return error.Unsupported,
        };
        try self.expr_memo.put(slot, id);
        return id;
    }

    // -- level equality -------------------------------------------------------
    //
    // A level denotes a function from parameter assignments to naturals.
    // Decide equality by case split on which parameters are zero (the
    // only thing `imax` branches on): under a fixed zero set, every
    // level flattens to a max of atoms `param + offset` and constants,
    // and such max-affine functions compare atom by atom.

    const Atom = struct { param: ?u32, offset: u32 };

    fn collectParams(
        self: *Checker,
        level: u32,
        out: *std.ArrayList(u32),
    ) Error!void {
        try self.enter();
        defer self.leave();
        const node = self.levels.items[level];
        switch (node.kind) {
            .zero => {},
            .succ => try self.collectParams(node.a, out),
            .max, .imax => {
                try self.collectParams(node.a, out);
                try self.collectParams(node.b, out);
            },
            .param => {
                for (out.items) |p| {
                    if (p == node.param) return;
                }
                try out.append(self.alloc, node.param);
            },
        }
    }

    fn levelIsZero(self: *Checker, level: u32, zero_set: []const u32) Error!bool {
        try self.enter();
        defer self.leave();
        const node = self.levels.items[level];
        return switch (node.kind) {
            .zero => true,
            .succ => false,
            .param => std.mem.indexOfScalar(u32, zero_set, node.param) != null,
            .max => try self.levelIsZero(node.a, zero_set) and
                try self.levelIsZero(node.b, zero_set),
            .imax => try self.levelIsZero(node.b, zero_set),
        };
    }

    fn flattenLevel(
        self: *Checker,
        level: u32,
        zero_set: []const u32,
        offset: u32,
        out: *std.ArrayList(Atom),
    ) Error!void {
        try self.enter();
        defer self.leave();
        const node = self.levels.items[level];
        switch (node.kind) {
            .zero => try out.append(self.alloc, .{ .param = null, .offset = offset }),
            .succ => try self.flattenLevel(node.a, zero_set, offset + 1, out),
            .param => try out.append(self.alloc, .{
                .param = node.param,
                .offset = offset,
            }),
            .max => {
                try self.flattenLevel(node.a, zero_set, offset, out);
                try self.flattenLevel(node.b, zero_set, offset, out);
            },
            .imax => {
                if (try self.levelIsZero(node.b, zero_set)) {
                    try out.append(self.alloc, .{ .param = null, .offset = offset });
                } else {
                    try self.flattenLevel(node.a, zero_set, offset, out);
                    try self.flattenLevel(node.b, zero_set, offset, out);
                }
            },
        }
    }

    fn atomsLeq(f: []const Atom, g: []const Atom, zero_set: []const u32) bool {
        // Minimum possible value of g (max of its atoms' minima).
        var g_min: u32 = 0;
        for (g) |atom| {
            const m = if (atom.param) |p|
                atom.offset + @intFromBool(
                    std.mem.indexOfScalar(u32, zero_set, p) == null,
                )
            else
                atom.offset;
            g_min = @max(g_min, m);
        }
        for (f) |atom| {
            if (atom.param) |p| {
                if (std.mem.indexOfScalar(u32, zero_set, p) == null) {
                    // Unbounded in p: needs a dominating p-atom in g.
                    var dominated = false;
                    for (g) |other| {
                        if (other.param == p and other.offset >= atom.offset)
                            dominated = true;
                    }
                    if (!dominated) return false;
                    continue;
                }
            }
            if (atom.offset > g_min) return false;
        }
        return true;
    }

    fn levelDefEq(self: *Checker, x: u32, y: u32) Error!bool {
        if (x == y) return true;
        try self.burn();
        var params: std.ArrayList(u32) = .empty;
        try self.collectParams(x, &params);
        try self.collectParams(y, &params);
        if (params.items.len > 12) return error.Unsupported;

        const subsets = @as(usize, 1) << @intCast(params.items.len);
        for (0..subsets) |mask| {
            var zero_set: std.ArrayList(u32) = .empty;
            for (params.items, 0..) |p, i| {
                if (mask & (@as(usize, 1) << @intCast(i)) != 0)
                    try zero_set.append(self.alloc, p);
            }
            var fx: std.ArrayList(Atom) = .empty;
            var fy: std.ArrayList(Atom) = .empty;
            try self.flattenLevel(x, zero_set.items, 0, &fx);
            try self.flattenLevel(y, zero_set.items, 0, &fy);
            if (!atomsLeq(fx.items, fy.items, zero_set.items)) return false;
            if (!atomsLeq(fy.items, fx.items, zero_set.items)) return false;
        }
        return true;
    }

    fn substLevel(
        self: *Checker,
        level: u32,
        params: []const u32,
        args: []const u32,
    ) Error!u32 {
        try self.enter();
        defer self.leave();
        const node = self.levels.items[level];
        return switch (node.kind) {
            .zero => level,
            .succ => try self.levelSucc(try self.substLevel(node.a, params, args)),
            .max => try self.internLevel(.{
                .kind = .max,
                .a = try self.substLevel(node.a, params, args),
                .b = try self.substLevel(node.b, params, args),
            }),
            .imax => try self.internLevel(.{
                .kind = .imax,
                .a = try self.substLevel(node.a, params, args),
                .b = try self.substLevel(node.b, params, args),
            }),
            .param => blk: {
                for (params, args) |p, arg| {
                    if (p == node.param) break :blk arg;
                }
                break :blk level;
            },
        };
    }

    /// Instantiate a declaration's type/value with universe arguments.
    fn substLevelsInTerm(
        self: *Checker,
        term: u32,
        params: []const u32,
        args: []const u32,
    ) Error!u32 {
        if (params.len == 0) return term;
        try self.enter();
        defer self.leave();
        const node = self.terms.items[term];
        return switch (node.kind) {
            .bvar => term,
            .sort => try self.internTerm(.{
                .kind = .sort,
                .a = try self.substLevel(node.a, params, args),
            }),
            .@"const" => blk: {
                const us = self.level_pool.items[node.b .. node.b + node.c];
                const new_us = try self.alloc.alloc(u32, us.len);
                for (us, new_us) |u, *out| {
                    out.* = try self.substLevel(u, params, args);
                }
                break :blk try self.internTerm(.{
                    .kind = .@"const",
                    .a = node.a,
                    .b = try self.internLevelList(new_us),
                    .c = node.c,
                    .aux = node.aux,
                });
            },
            .app => try self.internTerm(.{
                .kind = .app,
                .a = try self.substLevelsInTerm(node.a, params, args),
                .b = try self.substLevelsInTerm(node.b, params, args),
            }),
            .lam, .forall_e => try self.internTerm(.{
                .kind = node.kind,
                .a = try self.substLevelsInTerm(node.a, params, args),
                .b = try self.substLevelsInTerm(node.b, params, args),
                .aux = node.aux,
            }),
            .let_e => try self.internTerm(.{
                .kind = .let_e,
                .a = try self.substLevelsInTerm(node.a, params, args),
                .b = try self.substLevelsInTerm(node.b, params, args),
                .c = try self.substLevelsInTerm(node.c, params, args),
                .aux = node.aux,
            }),
        };
    }

    // -- shifting and substitution ---------------------------------------------

    fn shift(self: *Checker, term: u32, delta: u32, cutoff: u32) Error!u32 {
        if (delta == 0) return term;
        const key = ShiftKey{ .term = term, .delta = delta, .cutoff = cutoff };
        if (self.shift_memo.get(key)) |id| return id;
        try self.enter();
        defer self.leave();
        const node = self.terms.items[term];
        const id = switch (node.kind) {
            .bvar => if (node.aux >= cutoff)
                try self.internTerm(.{ .kind = .bvar, .aux = node.aux + delta })
            else
                term,
            .sort, .@"const" => term,
            .app => try self.internTerm(.{
                .kind = .app,
                .a = try self.shift(node.a, delta, cutoff),
                .b = try self.shift(node.b, delta, cutoff),
            }),
            .lam, .forall_e => try self.internTerm(.{
                .kind = node.kind,
                .a = try self.shift(node.a, delta, cutoff),
                .b = try self.shift(node.b, delta, cutoff + 1),
                .aux = node.aux,
            }),
            .let_e => try self.internTerm(.{
                .kind = .let_e,
                .a = try self.shift(node.a, delta, cutoff),
                .b = try self.shift(node.b, delta, cutoff),
                .c = try self.shift(node.c, delta, cutoff + 1),
                .aux = node.aux,
            }),
        };
        try self.shift_memo.put(key, id);
        return id;
    }

    /// Replace bvar `index` by `repl` (shifted appropriately), decrement
    /// higher bvars. `repl` is given in the context outside the binder.
    fn subst(self: *Checker, term: u32, index: u32, repl: u32) Error!u32 {
        const key = SubstKey{ .term = term, .index = index, .repl = repl };
        if (self.subst_memo.get(key)) |id| return id;
        try self.enter();
        defer self.leave();
        const node = self.terms.items[term];
        const id = switch (node.kind) {
            .bvar => if (node.aux == index)
                try self.shift(repl, index, 0)
            else if (node.aux > index)
                try self.internTerm(.{ .kind = .bvar, .aux = node.aux - 1 })
            else
                term,
            .sort, .@"const" => term,
            .app => try self.internTerm(.{
                .kind = .app,
                .a = try self.subst(node.a, index, repl),
                .b = try self.subst(node.b, index, repl),
            }),
            .lam, .forall_e => try self.internTerm(.{
                .kind = node.kind,
                .a = try self.subst(node.a, index, repl),
                .b = try self.subst(node.b, index + 1, repl),
                .aux = node.aux,
            }),
            .let_e => try self.internTerm(.{
                .kind = .let_e,
                .a = try self.subst(node.a, index, repl),
                .b = try self.subst(node.b, index, repl),
                .c = try self.subst(node.c, index + 1, repl),
                .aux = node.aux,
            }),
        };
        try self.subst_memo.put(key, id);
        return id;
    }

    // -- weak head normalization ------------------------------------------------

    fn whnf(self: *Checker, term: u32) Error!u32 {
        if (self.whnf_memo.get(term)) |id| return id;
        try self.enter();
        defer self.leave();
        const node = self.terms.items[term];
        const result = switch (node.kind) {
            .app => blk: {
                const f = try self.whnf(node.a);
                const f_node = self.terms.items[f];
                if (f_node.kind == .lam) {
                    break :blk try self.whnf(try self.subst(f_node.b, 0, node.b));
                }
                break :blk if (f == node.a)
                    term
                else
                    try self.internTerm(.{ .kind = .app, .a = f, .b = node.b });
            },
            .let_e => if (node.aux == 0)
                try self.whnf(try self.subst(node.c, 0, node.b))
            else
                term,
            .@"const" => blk: {
                const info = self.decls.get(node.a) orelse break :blk term;
                if (info.kind != .def) break :blk term;
                const value = info.value_term orelse break :blk term;
                const us = self.level_pool.items[node.b .. node.b + node.c];
                if (us.len != info.level_params.len) break :blk term;
                const inst = try self.substLevelsInTerm(
                    value,
                    info.level_params,
                    us,
                );
                break :blk try self.whnf(inst);
            },
            else => term,
        };
        try self.whnf_memo.put(term, result);
        return result;
    }

    // -- definitional equality ----------------------------------------------------

    fn defEq(self: *Checker, x: u32, y: u32) Error!bool {
        if (x == y) return true;
        try self.enter();
        defer self.leave();

        const wx = try self.whnf(x);
        const wy = try self.whnf(y);
        if (wx == wy) return true;
        if (try self.defEqWhnf(wx, wy)) return true;

        // Eta for functions.
        const nx = self.terms.items[wx];
        const ny = self.terms.items[wy];
        if (nx.kind == .lam and ny.kind != .lam) {
            if (try self.defEqEta(nx, wy)) return true;
        }
        if (ny.kind == .lam and nx.kind != .lam) {
            if (try self.defEqEta(ny, wx)) return true;
        }

        // Proof irrelevance.
        return self.defEqProofIrrel(x, y);
    }

    fn defEqEta(self: *Checker, lam: TermNode, other: u32) Error!bool {
        const shifted = try self.shift(other, 1, 0);
        const bvar0 = try self.internTerm(.{ .kind = .bvar, .aux = 0 });
        const applied = try self.internTerm(.{
            .kind = .app,
            .a = shifted,
            .b = bvar0,
        });
        try self.ctx.append(self.alloc, lam.a);
        defer _ = self.ctx.pop();
        return self.defEq(lam.b, applied);
    }

    fn defEqProofIrrel(self: *Checker, x: u32, y: u32) Error!bool {
        const tx = self.infer(x) catch |err| switch (err) {
            error.Invalid => return false,
            else => return err,
        };
        const sort_of_tx = self.infer(tx) catch |err| switch (err) {
            error.Invalid => return false,
            else => return err,
        };
        const s_node = self.terms.items[try self.whnf(sort_of_tx)];
        if (s_node.kind != .sort) return false;
        if (!try self.levelDefEq(s_node.a, try self.levelZero())) return false;
        const ty = self.infer(y) catch |err| switch (err) {
            error.Invalid => return false,
            else => return err,
        };
        return self.defEq(tx, ty);
    }

    fn defEqWhnf(self: *Checker, x: u32, y: u32) Error!bool {
        const nx = self.terms.items[x];
        const ny = self.terms.items[y];
        if (nx.kind != ny.kind) return false;
        return switch (nx.kind) {
            .bvar => nx.aux == ny.aux,
            .sort => try self.levelDefEq(nx.a, ny.a),
            .@"const" => blk: {
                if (nx.a != ny.a or nx.c != ny.c) break :blk false;
                const us_x = self.level_pool.items[nx.b .. nx.b + nx.c];
                const us_y = self.level_pool.items[ny.b .. ny.b + ny.c];
                for (us_x, us_y) |lx, ly| {
                    if (!try self.levelDefEq(lx, ly)) break :blk false;
                }
                break :blk true;
            },
            .app => try self.defEq(nx.a, ny.a) and
                try self.defEq(nx.b, ny.b),
            .lam, .forall_e => blk: {
                if (!try self.defEq(nx.a, ny.a)) break :blk false;
                try self.ctx.append(self.alloc, nx.a);
                defer _ = self.ctx.pop();
                break :blk try self.defEq(nx.b, ny.b);
            },
            .let_e => blk: {
                if (nx.aux != ny.aux) break :blk false;
                if (!try self.defEq(nx.a, ny.a)) break :blk false;
                if (!try self.defEq(nx.b, ny.b)) break :blk false;
                try self.ctx.append(self.alloc, nx.a);
                defer _ = self.ctx.pop();
                break :blk try self.defEq(nx.c, ny.c);
            },
        };
    }

    // -- type inference -----------------------------------------------------------

    fn nameIs(self: *Checker, slot: u32, parts: []const []const u8) bool {
        var cur = slot;
        var i = parts.len;
        while (i > 0) {
            i -= 1;
            if (self.env.name_kind[cur] != .str) return false;
            if (!std.mem.eql(u8, self.env.name_str[cur], parts[i]))
                return false;
            cur = self.env.name_pre[cur];
        }
        return self.env.name_kind[cur] == .anonymous;
    }

    fn infer(self: *Checker, term: u32) Error!u32 {
        try self.enter();
        defer self.leave();
        const node = self.terms.items[term];
        return switch (node.kind) {
            .bvar => blk: {
                if (node.aux >= self.ctx.items.len) return error.Invalid;
                const ty = self.ctx.items[self.ctx.items.len - 1 - @as(usize, @intCast(node.aux))];
                break :blk try self.shift(ty, @intCast(node.aux + 1), 0);
            },
            .sort => try self.internTerm(.{
                .kind = .sort,
                .a = try self.levelSucc(node.a),
            }),
            .@"const" => blk: {
                // native_decide support is declined, as in the Arena's
                // own example of a legitimate decline.
                if (self.nameIs(@intCast(node.aux), &.{ "Lean", "trustCompiler" }) or
                    self.nameIs(@intCast(node.aux), &.{ "Lean", "ofReduceBool" }))
                    return error.Unsupported;
                const info = self.decls.get(node.a) orelse
                    return error.Invalid;
                if (info.is_unsafe and !self.current_unsafe)
                    return error.Invalid;
                const us = self.level_pool.items[node.b .. node.b + node.c];
                if (us.len != info.level_params.len) return error.Invalid;
                break :blk try self.substLevelsInTerm(
                    info.type_term,
                    info.level_params,
                    us,
                );
            },
            .app => blk: {
                const f_ty = try self.whnf(try self.infer(node.a));
                const f_node = self.terms.items[f_ty];
                if (f_node.kind != .forall_e) return error.Invalid;
                try self.check(node.b, f_node.a);
                break :blk try self.subst(f_node.b, 0, node.b);
            },
            .lam => blk: {
                try self.checkIsSort(node.a);
                try self.ctx.append(self.alloc, node.a);
                defer _ = self.ctx.pop();
                const body_ty = try self.infer(node.b);
                break :blk try self.internTerm(.{
                    .kind = .forall_e,
                    .a = node.a,
                    .b = body_ty,
                    .aux = node.aux,
                });
            },
            .forall_e => blk: {
                const dom_sort = try self.inferSort(node.a);
                try self.ctx.append(self.alloc, node.a);
                defer _ = self.ctx.pop();
                const body_sort = try self.inferSort(node.b);
                break :blk try self.internTerm(.{
                    .kind = .sort,
                    .a = try self.internLevel(.{
                        .kind = .imax,
                        .a = dom_sort,
                        .b = body_sort,
                    }),
                });
            },
            .let_e => blk: {
                try self.checkIsSort(node.a);
                try self.check(node.b, node.a);
                try self.ctx.append(self.alloc, node.a);
                defer _ = self.ctx.pop();
                const body_ty = try self.infer(node.c);
                break :blk try self.subst(body_ty, 0, node.b);
            },
        };
    }

    fn inferSort(self: *Checker, term: u32) Error!u32 {
        const ty = try self.whnf(try self.infer(term));
        const node = self.terms.items[ty];
        if (node.kind != .sort) return error.Invalid;
        return node.a;
    }

    fn checkIsSort(self: *Checker, term: u32) Error!void {
        _ = try self.inferSort(term);
    }

    fn check(self: *Checker, term: u32, expected: u32) Error!void {
        const actual = try self.infer(term);
        if (!try self.defEq(actual, expected)) return error.Invalid;
    }

    // -- declaration checking -------------------------------------------------------

    fn collectTermLevelParams(
        self: *Checker,
        term: u32,
        visited: *std.AutoHashMap(u32, void),
        out: *std.ArrayList(u32),
    ) Error!void {
        try self.enter();
        defer self.leave();
        if (visited.contains(term)) return;
        try visited.put(term, {});
        const node = self.terms.items[term];
        switch (node.kind) {
            .bvar => {},
            .sort => try self.collectParams(node.a, out),
            .@"const" => {
                for (self.level_pool.items[node.b .. node.b + node.c]) |u| {
                    try self.collectParams(u, out);
                }
            },
            .app => {
                try self.collectTermLevelParams(node.a, visited, out);
                try self.collectTermLevelParams(node.b, visited, out);
            },
            .lam, .forall_e => {
                try self.collectTermLevelParams(node.a, visited, out);
                try self.collectTermLevelParams(node.b, visited, out);
            },
            .let_e => {
                try self.collectTermLevelParams(node.a, visited, out);
                try self.collectTermLevelParams(node.b, visited, out);
                try self.collectTermLevelParams(node.c, visited, out);
            },
        }
    }

    fn checkLevelParamsDeclared(
        self: *Checker,
        decl: export_mod.Decl,
        terms: []const u32,
    ) Error!void {
        var visited: std.AutoHashMap(u32, void) = .init(self.alloc);
        var used: std.ArrayList(u32) = .empty;
        for (terms) |t| {
            try self.collectTermLevelParams(t, &visited, &used);
        }
        for (used.items) |p| {
            var declared = false;
            for (decl.level_params) |slot| {
                if (self.env.name_canon[slot] == p) declared = true;
            }
            if (!declared) return error.Invalid;
        }
    }

    pub fn checkEnv(self: *Checker) Error!void {
        for (self.env.decls) |decl| {
            try self.checkDecl(decl);
        }
    }

    fn checkDecl(self: *Checker, decl: export_mod.Decl) Error!void {
        switch (decl.kind) {
            .inductive, .quot => return error.Unsupported,
            else => {},
        }
        if (decl.all_len > 1) return error.Unsupported;

        const type_term = try self.convertExpr(decl.type_expr.?);
        const level_params = try self.alloc.alloc(u32, decl.level_params.len);
        for (decl.level_params, level_params) |slot, *out| {
            out.* = self.env.name_canon[slot];
        }

        self.current_unsafe = decl.is_unsafe;
        defer self.current_unsafe = false;

        // The declared type must itself be a type; for theorems, a Prop.
        const type_sort = try self.inferSort(type_term);
        if (decl.kind == .thm and
            !try self.levelDefEq(type_sort, try self.levelZero()))
            return error.Invalid;

        var value_term: ?u32 = null;
        if (decl.value_expr) |value_expr| {
            if (decl.is_unsafe) {
                // Recorded but not checked, and safe declarations may
                // not reference it. Its value is never unfolded.
            } else {
                value_term = try self.convertExpr(value_expr);
                try self.checkLevelParamsDeclared(
                    decl,
                    &.{ type_term, value_term.? },
                );
                try self.check(value_term.?, type_term);
            }
        } else {
            try self.checkLevelParamsDeclared(decl, &.{type_term});
        }

        try self.decls.put(decl.name, .{
            .kind = decl.kind,
            .level_params = level_params,
            .type_term = type_term,
            .value_term = value_term,
            .is_unsafe = decl.is_unsafe,
        });
    }
};

pub fn check(alloc: Allocator, env: *const Env) Error!void {
    var checker = Checker.init(alloc, env);
    try checker.checkEnv();
}

// -- tests ---------------------------------------------------------------------

const meta_line =
    \\{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"x","version":"4.36.0"}}}
    \\
;

fn checkSource(src: []const u8) Error!void {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const env = try export_mod.parse(arena.allocator(), src);
    return check(arena.allocator(), &env);
}

test "basicDef accepts, badDef rejects" {
    try checkSource(meta_line ++
        \\{"in":1,"str":{"pre":0,"str":"basicDef"}}
        \\{"il":1,"succ":0}
        \\{"ie":0,"sort":1}
        \\{"ie":1,"sort":0}
        \\{"def":{"all":[1],"hints":"opaque","levelParams":[],"name":1,"safety":"safe","type":0,"value":1}}
        \\
    );
    try std.testing.expectError(error.Invalid, checkSource(meta_line ++
        \\{"in":1,"str":{"pre":0,"str":"badDef"}}
        \\{"ie":0,"sort":0}
        \\{"il":1,"succ":0}
        \\{"ie":1,"sort":1}
        \\{"def":{"all":[1],"hints":"opaque","levelParams":[],"name":1,"safety":"safe","type":0,"value":1}}
        \\
    ));
}

test "beta reduction and dependent type" {
    // def constType : Type -> Type -> Type := fun x y => x
    // def betaReduction : constType Prop Prop := fun p => p
    try checkSource(meta_line ++
        \\{"in":1,"str":{"pre":0,"str":"constType"}}
        \\{"in":2,"str":{"pre":0,"str":"x"}}
        \\{"il":1,"succ":0}
        \\{"ie":0,"sort":1}
        \\{"forallE":{"binderInfo":"default","body":0,"name":2,"type":0},"ie":1}
        \\{"forallE":{"binderInfo":"default","body":1,"name":2,"type":0},"ie":2}
        \\{"bvar":1,"ie":3}
        \\{"ie":4,"lam":{"binderInfo":"default","body":3,"name":2,"type":0}}
        \\{"ie":5,"lam":{"binderInfo":"default","body":4,"name":2,"type":0}}
        \\{"def":{"all":[1],"hints":{"regular":1},"levelParams":[],"name":1,"safety":"safe","type":2,"value":5}}
        \\{"in":3,"str":{"pre":0,"str":"betaReduction"}}
        \\{"const":{"name":1,"us":[]},"ie":6}
        \\{"ie":7,"sort":0}
        \\{"app":{"arg":7,"fn":6},"ie":8}
        \\{"forallE":{"binderInfo":"default","body":7,"name":2,"type":7},"ie":9}
        \\{"app":{"arg":9,"fn":8},"ie":10}
        \\{"bvar":0,"ie":11}
        \\{"forallE":{"binderInfo":"default","body":11,"name":2,"type":7},"ie":12}
        \\{"def":{"all":[3],"hints":"opaque","levelParams":[],"name":3,"safety":"safe","type":10,"value":12}}
        \\
    );
}

test "self reference rejects, inductive declines" {
    try std.testing.expectError(error.Invalid, checkSource(meta_line ++
        \\{"in":1,"str":{"pre":0,"str":"p"}}
        \\{"ie":0,"sort":0}
        \\{"const":{"name":1,"us":[]},"ie":1}
        \\{"thm":{"all":[1],"levelParams":[],"name":1,"type":0,"value":1}}
        \\
    ));
    try std.testing.expectError(error.Unsupported, checkSource(meta_line ++
        \\{"in":1,"str":{"pre":0,"str":"Empty"}}
        \\{"ie":0,"sort":0}
        \\{"in":2,"str":{"pre":1,"str":"rec"}}
        \\{"in":3,"str":{"pre":0,"str":"u"}}
        \\{"il":1,"param":3}
        \\{"il":2,"succ":1}
        \\{"ie":1,"sort":2}
        \\{"in":4,"str":{"pre":0,"str":"motive"}}
        \\{"const":{"name":1,"us":[]},"ie":2}
        \\{"forallE":{"binderInfo":"default","body":1,"name":4,"type":2},"ie":3}
        \\{"bvar":0,"ie":4}
        \\{"forallE":{"binderInfo":"default","body":4,"name":4,"type":2},"ie":5}
        \\{"forallE":{"binderInfo":"default","body":5,"name":4,"type":3},"ie":6}
        \\{"inductive":{"ctors":[],"recs":[{"all":[1],"isUnsafe":false,"k":false,"levelParams":[3],"name":2,"numIndices":0,"numMinors":0,"numMotives":1,"numParams":0,"rules":[],"type":6}],"types":[{"all":[1],"ctors":[],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}
        \\
    ));
}

test "level equality: max commutes, imax collapses at zero" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const env = try export_mod.parse(arena.allocator(), meta_line);
    var checker = Checker.init(arena.allocator(), &env);
    const zero = try checker.levelZero();
    const one = try checker.levelSucc(zero);
    const u = try checker.internLevel(.{ .kind = .param, .param = 42 });
    const v = try checker.internLevel(.{ .kind = .param, .param = 43 });
    const max_uv = try checker.internLevel(.{ .kind = .max, .a = u, .b = v });
    const max_vu = try checker.internLevel(.{ .kind = .max, .a = v, .b = u });
    try std.testing.expect(try checker.levelDefEq(max_uv, max_vu));
    // imax u 0 = 0, imax u 1 = max u 1
    const imax_u0 = try checker.internLevel(.{ .kind = .imax, .a = u, .b = zero });
    try std.testing.expect(try checker.levelDefEq(imax_u0, zero));
    const imax_u1 = try checker.internLevel(.{ .kind = .imax, .a = u, .b = one });
    const max_u1 = try checker.internLevel(.{ .kind = .max, .a = u, .b = one });
    try std.testing.expect(try checker.levelDefEq(imax_u1, max_u1));
    // max u 1 != succ u
    try std.testing.expect(!try checker.levelDefEq(max_u1, try checker.levelSucc(u)));
}
