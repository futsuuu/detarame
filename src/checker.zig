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
//! The checker works directly on the export's expression graph by
//! structural recursion. A fuel budget and a recursion-depth limit turn
//! non-terminating or adversarial inputs into declines instead of hangs
//! or stack overflows.

const std = @import("std");
const Allocator = std.mem.Allocator;
const export_mod = @import("export.zig");
const Env = export_mod.Env;
const Error = export_mod.Error;
const Name = export_mod.Name;
const Level = export_mod.Level;
const Expr = export_mod.Expr;

const DeclInfo = struct {
    kind: export_mod.DeclKind,
    level_params: []const *const Name,
    type: *const Expr,
    value: ?*const Expr,
    is_unsafe: bool,
};

const max_depth = 8192;
const fuel_limit: u64 = 50_000_000;

pub const Checker = struct {
    alloc: Allocator,
    env: *const Env,

    /// Checked declarations by name. Names are interned, so the pointer
    /// is the identity.
    decls: std.AutoHashMap(*const Name, DeclInfo),

    ctx: std.ArrayList(*const Expr) = .empty, // binder types, innermost last
    current_unsafe: bool = false,
    fuel: u64 = fuel_limit,
    depth: usize = 0,

    pub fn init(alloc: Allocator, env: *const Env) Checker {
        return .{
            .alloc = alloc,
            .env = env,
            .decls = .init(alloc),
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

    // -- node construction ---------------------------------------------------

    fn mkLevel(self: *Checker, level: Level) Error!*const Level {
        const node = try self.alloc.create(Level);
        node.* = level;
        return node;
    }

    fn mkExpr(self: *Checker, expr: Expr) Error!*const Expr {
        const node = try self.alloc.create(Expr);
        node.* = expr;
        return node;
    }

    // -- level equality -------------------------------------------------------
    //
    // A level denotes a function from parameter assignments to naturals.
    // Decide equality by case split on which parameters are zero (the
    // only thing `imax` branches on): under a fixed zero set, every
    // level flattens to a max of atoms `param + offset` and constants,
    // and such max-affine functions compare atom by atom.

    const Atom = struct { param: ?*const Name, offset: u32 };

    fn collectParams(
        self: *Checker,
        level: *const Level,
        out: *std.ArrayList(*const Name),
    ) Error!void {
        try self.enter();
        defer self.leave();
        switch (level.*) {
            .zero => {},
            .succ => |inner| try self.collectParams(inner, out),
            .max, .imax => |both| {
                try self.collectParams(both.lhs, out);
                try self.collectParams(both.rhs, out);
            },
            .param => |name| {
                for (out.items) |p| {
                    if (p == name) return;
                }
                try out.append(self.alloc, name);
            },
        }
    }

    fn levelIsZero(
        self: *Checker,
        level: *const Level,
        zero_set: []const *const Name,
    ) Error!bool {
        try self.enter();
        defer self.leave();
        return switch (level.*) {
            .zero => true,
            .succ => false,
            .param => |name| containsName(zero_set, name),
            .max => |both| try self.levelIsZero(both.lhs, zero_set) and
                try self.levelIsZero(both.rhs, zero_set),
            .imax => |both| try self.levelIsZero(both.rhs, zero_set),
        };
    }

    fn flattenLevel(
        self: *Checker,
        level: *const Level,
        zero_set: []const *const Name,
        offset: u32,
        out: *std.ArrayList(Atom),
    ) Error!void {
        try self.enter();
        defer self.leave();
        switch (level.*) {
            .zero => try out.append(self.alloc, .{ .param = null, .offset = offset }),
            .succ => |inner| try self.flattenLevel(inner, zero_set, offset + 1, out),
            .param => |name| try out.append(self.alloc, .{
                .param = name,
                .offset = offset,
            }),
            .max => |both| {
                try self.flattenLevel(both.lhs, zero_set, offset, out);
                try self.flattenLevel(both.rhs, zero_set, offset, out);
            },
            .imax => |both| {
                if (try self.levelIsZero(both.rhs, zero_set)) {
                    try out.append(self.alloc, .{ .param = null, .offset = offset });
                } else {
                    try self.flattenLevel(both.lhs, zero_set, offset, out);
                    try self.flattenLevel(both.rhs, zero_set, offset, out);
                }
            },
        }
    }

    fn containsName(names: []const *const Name, name: *const Name) bool {
        for (names) |n| {
            if (n == name) return true;
        }
        return false;
    }

    fn atomsLeq(
        f: []const Atom,
        g: []const Atom,
        zero_set: []const *const Name,
    ) bool {
        // Minimum possible value of g (max of its atoms' minima).
        var g_min: u32 = 0;
        for (g) |atom| {
            const m = if (atom.param) |p|
                atom.offset + @intFromBool(!containsName(zero_set, p))
            else
                atom.offset;
            g_min = @max(g_min, m);
        }
        for (f) |atom| {
            if (atom.param) |p| {
                if (!containsName(zero_set, p)) {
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

    fn levelDefEq(self: *Checker, x: *const Level, y: *const Level) Error!bool {
        if (x == y) return true;
        try self.burn();
        var params: std.ArrayList(*const Name) = .empty;
        try self.collectParams(x, &params);
        try self.collectParams(y, &params);
        if (params.items.len > 12) return error.Unsupported;

        const subsets = @as(usize, 1) << @intCast(params.items.len);
        for (0..subsets) |mask| {
            var zero_set: std.ArrayList(*const Name) = .empty;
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
        level: *const Level,
        params: []const *const Name,
        args: []const *const Level,
    ) Error!*const Level {
        try self.enter();
        defer self.leave();
        return switch (level.*) {
            .zero => level,
            .succ => |inner| try self.mkLevel(.{
                .succ = try self.substLevel(inner, params, args),
            }),
            .max => |both| try self.mkLevel(.{ .max = .{
                .lhs = try self.substLevel(both.lhs, params, args),
                .rhs = try self.substLevel(both.rhs, params, args),
            } }),
            .imax => |both| try self.mkLevel(.{ .imax = .{
                .lhs = try self.substLevel(both.lhs, params, args),
                .rhs = try self.substLevel(both.rhs, params, args),
            } }),
            .param => |name| blk: {
                for (params, args) |p, arg| {
                    if (p == name) break :blk arg;
                }
                break :blk level;
            },
        };
    }

    /// Instantiate a declaration's type/value with universe arguments.
    fn substLevelsInExpr(
        self: *Checker,
        expr: *const Expr,
        params: []const *const Name,
        args: []const *const Level,
    ) Error!*const Expr {
        if (params.len == 0) return expr;
        try self.enter();
        defer self.leave();
        return switch (expr.*) {
            .bvar => expr,
            .sort => |level| try self.mkExpr(.{
                .sort = try self.substLevel(level, params, args),
            }),
            .@"const" => |c| blk: {
                const levels = try self.alloc.alloc(*const Level, c.levels.len);
                for (c.levels, levels) |level, *out| {
                    out.* = try self.substLevel(level, params, args);
                }
                break :blk try self.mkExpr(.{ .@"const" = .{
                    .name = c.name,
                    .levels = levels,
                } });
            },
            .app => |app| try self.mkExpr(.{ .app = .{
                .@"fn" = try self.substLevelsInExpr(app.@"fn", params, args),
                .arg = try self.substLevelsInExpr(app.arg, params, args),
            } }),
            .lam => |binder| try self.mkExpr(.{
                .lam = try self.substLevelsInBinder(binder, params, args),
            }),
            .forall_e => |binder| try self.mkExpr(.{
                .forall_e = try self.substLevelsInBinder(binder, params, args),
            }),
            .let_e => |let_e| try self.mkExpr(.{ .let_e = .{
                .name = let_e.name,
                .type = try self.substLevelsInExpr(let_e.type, params, args),
                .value = try self.substLevelsInExpr(let_e.value, params, args),
                .body = try self.substLevelsInExpr(let_e.body, params, args),
                .nondep = let_e.nondep,
            } }),
            .proj, .nat_val, .str_val => return error.Unsupported,
        };
    }

    fn substLevelsInBinder(
        self: *Checker,
        binder: export_mod.Binder,
        params: []const *const Name,
        args: []const *const Level,
    ) Error!export_mod.Binder {
        return .{
            .name = binder.name,
            .type = try self.substLevelsInExpr(binder.type, params, args),
            .body = try self.substLevelsInExpr(binder.body, params, args),
            .binder_info = binder.binder_info,
        };
    }

    // -- shifting and substitution ---------------------------------------------

    fn shift(
        self: *Checker,
        expr: *const Expr,
        delta: u32,
        cutoff: u32,
    ) Error!*const Expr {
        if (delta == 0) return expr;
        try self.enter();
        defer self.leave();
        return switch (expr.*) {
            .bvar => |index| if (index >= cutoff)
                try self.mkExpr(.{ .bvar = index + delta })
            else
                expr,
            .sort, .@"const" => expr,
            .app => |app| try self.mkExpr(.{ .app = .{
                .@"fn" = try self.shift(app.@"fn", delta, cutoff),
                .arg = try self.shift(app.arg, delta, cutoff),
            } }),
            .lam => |binder| try self.mkExpr(.{
                .lam = try self.shiftBinder(binder, delta, cutoff),
            }),
            .forall_e => |binder| try self.mkExpr(.{
                .forall_e = try self.shiftBinder(binder, delta, cutoff),
            }),
            .let_e => |let_e| try self.mkExpr(.{ .let_e = .{
                .name = let_e.name,
                .type = try self.shift(let_e.type, delta, cutoff),
                .value = try self.shift(let_e.value, delta, cutoff),
                .body = try self.shift(let_e.body, delta, cutoff + 1),
                .nondep = let_e.nondep,
            } }),
            .proj, .nat_val, .str_val => return error.Unsupported,
        };
    }

    fn shiftBinder(
        self: *Checker,
        binder: export_mod.Binder,
        delta: u32,
        cutoff: u32,
    ) Error!export_mod.Binder {
        return .{
            .name = binder.name,
            .type = try self.shift(binder.type, delta, cutoff),
            .body = try self.shift(binder.body, delta, cutoff + 1),
            .binder_info = binder.binder_info,
        };
    }

    /// Replace bvar `index` by `repl` (shifted appropriately), decrement
    /// higher bvars. `repl` is given in the context outside the binder.
    fn subst(
        self: *Checker,
        expr: *const Expr,
        index: u32,
        repl: *const Expr,
    ) Error!*const Expr {
        try self.enter();
        defer self.leave();
        return switch (expr.*) {
            .bvar => |i| if (i == index)
                try self.shift(repl, index, 0)
            else if (i > index)
                try self.mkExpr(.{ .bvar = i - 1 })
            else
                expr,
            .sort, .@"const" => expr,
            .app => |app| try self.mkExpr(.{ .app = .{
                .@"fn" = try self.subst(app.@"fn", index, repl),
                .arg = try self.subst(app.arg, index, repl),
            } }),
            .lam => |binder| try self.mkExpr(.{
                .lam = try self.substBinder(binder, index, repl),
            }),
            .forall_e => |binder| try self.mkExpr(.{
                .forall_e = try self.substBinder(binder, index, repl),
            }),
            .let_e => |let_e| try self.mkExpr(.{ .let_e = .{
                .name = let_e.name,
                .type = try self.subst(let_e.type, index, repl),
                .value = try self.subst(let_e.value, index, repl),
                .body = try self.subst(let_e.body, index + 1, repl),
                .nondep = let_e.nondep,
            } }),
            .proj, .nat_val, .str_val => return error.Unsupported,
        };
    }

    fn substBinder(
        self: *Checker,
        binder: export_mod.Binder,
        index: u32,
        repl: *const Expr,
    ) Error!export_mod.Binder {
        return .{
            .name = binder.name,
            .type = try self.subst(binder.type, index, repl),
            .body = try self.subst(binder.body, index + 1, repl),
            .binder_info = binder.binder_info,
        };
    }

    // -- weak head normalization ------------------------------------------------

    fn whnf(self: *Checker, expr: *const Expr) Error!*const Expr {
        try self.enter();
        defer self.leave();
        return switch (expr.*) {
            .app => |app| blk: {
                const f = try self.whnf(app.@"fn");
                if (f.* == .lam) {
                    break :blk try self.whnf(try self.subst(f.lam.body, 0, app.arg));
                }
                break :blk if (f == app.@"fn")
                    expr
                else
                    try self.mkExpr(.{ .app = .{ .@"fn" = f, .arg = app.arg } });
            },
            .let_e => |let_e| if (!let_e.nondep)
                try self.whnf(try self.subst(let_e.body, 0, let_e.value))
            else
                expr,
            .@"const" => |c| blk: {
                const info = self.decls.get(c.name) orelse break :blk expr;
                if (info.kind != .def) break :blk expr;
                const value = info.value orelse break :blk expr;
                if (c.levels.len != info.level_params.len) break :blk expr;
                const inst = try self.substLevelsInExpr(
                    value,
                    info.level_params,
                    c.levels,
                );
                break :blk try self.whnf(inst);
            },
            else => expr,
        };
    }

    // -- definitional equality ----------------------------------------------------

    fn defEq(self: *Checker, x: *const Expr, y: *const Expr) Error!bool {
        if (x == y) return true;
        try self.enter();
        defer self.leave();

        const wx = try self.whnf(x);
        const wy = try self.whnf(y);
        if (wx == wy) return true;
        if (try self.defEqWhnf(wx, wy)) return true;

        // Eta for functions.
        if (wx.* == .lam and wy.* != .lam) {
            if (try self.defEqEta(wx.lam, wy)) return true;
        }
        if (wy.* == .lam and wx.* != .lam) {
            if (try self.defEqEta(wy.lam, wx)) return true;
        }

        // Proof irrelevance.
        return self.defEqProofIrrel(x, y);
    }

    fn defEqEta(
        self: *Checker,
        lam: export_mod.Binder,
        other: *const Expr,
    ) Error!bool {
        const shifted = try self.shift(other, 1, 0);
        const bvar0 = try self.mkExpr(.{ .bvar = 0 });
        const applied = try self.mkExpr(.{
            .app = .{ .@"fn" = shifted, .arg = bvar0 },
        });
        try self.ctx.append(self.alloc, lam.type);
        defer _ = self.ctx.pop();
        return self.defEq(lam.body, applied);
    }

    fn defEqProofIrrel(self: *Checker, x: *const Expr, y: *const Expr) Error!bool {
        const tx = self.infer(x) catch |err| switch (err) {
            error.Invalid => return false,
            else => return err,
        };
        const sort_of_tx = self.infer(tx) catch |err| switch (err) {
            error.Invalid => return false,
            else => return err,
        };
        const s = try self.whnf(sort_of_tx);
        if (s.* != .sort) return false;
        if (!try self.levelDefEq(s.sort, &export_mod.zero_level)) return false;
        const ty = self.infer(y) catch |err| switch (err) {
            error.Invalid => return false,
            else => return err,
        };
        return self.defEq(tx, ty);
    }

    fn defEqWhnf(self: *Checker, x: *const Expr, y: *const Expr) Error!bool {
        if (std.meta.activeTag(x.*) != std.meta.activeTag(y.*)) return false;
        return switch (x.*) {
            .bvar => |index| index == y.bvar,
            .sort => |level| try self.levelDefEq(level, y.sort),
            .@"const" => |c| blk: {
                if (c.name != y.@"const".name) break :blk false;
                if (c.levels.len != y.@"const".levels.len) break :blk false;
                for (c.levels, y.@"const".levels) |lx, ly| {
                    if (!try self.levelDefEq(lx, ly)) break :blk false;
                }
                break :blk true;
            },
            .app => |app| try self.defEq(app.@"fn", y.app.@"fn") and
                try self.defEq(app.arg, y.app.arg),
            .lam => |binder| try self.defEqBinder(binder, y.lam),
            .forall_e => |binder| try self.defEqBinder(binder, y.forall_e),
            .let_e => |let_e| blk: {
                if (let_e.nondep != y.let_e.nondep) break :blk false;
                if (!try self.defEq(let_e.type, y.let_e.type)) break :blk false;
                if (!try self.defEq(let_e.value, y.let_e.value)) break :blk false;
                try self.ctx.append(self.alloc, let_e.type);
                defer _ = self.ctx.pop();
                break :blk try self.defEq(let_e.body, y.let_e.body);
            },
            // Unreachable in checked declarations (see checkSupported),
            // but decline rather than guess if one slips through.
            .proj, .nat_val, .str_val => return error.Unsupported,
        };
    }

    fn defEqBinder(
        self: *Checker,
        x: export_mod.Binder,
        y: export_mod.Binder,
    ) Error!bool {
        if (!try self.defEq(x.type, y.type)) return false;
        try self.ctx.append(self.alloc, x.type);
        defer _ = self.ctx.pop();
        return self.defEq(x.body, y.body);
    }

    // -- type inference -----------------------------------------------------------

    fn nameIs(name: *const Name, parts: []const []const u8) bool {
        var cur = name;
        var i = parts.len;
        while (i > 0) {
            i -= 1;
            if (cur.* != .str) return false;
            if (!std.mem.eql(u8, cur.str.str, parts[i])) return false;
            cur = cur.str.pre;
        }
        return cur.* == .anonymous;
    }

    fn infer(self: *Checker, expr: *const Expr) Error!*const Expr {
        try self.enter();
        defer self.leave();
        return switch (expr.*) {
            .bvar => |index| blk: {
                if (index >= self.ctx.items.len) return error.Invalid;
                const ty = self.ctx.items[self.ctx.items.len - 1 - @as(usize, @intCast(index))];
                break :blk try self.shift(ty, @intCast(index + 1), 0);
            },
            .sort => |level| try self.mkExpr(.{
                .sort = try self.mkLevel(.{ .succ = level }),
            }),
            .@"const" => |c| blk: {
                // native_decide support is declined, as in the Arena's
                // own example of a legitimate decline.
                if (nameIs(c.name, &.{ "Lean", "trustCompiler" }) or
                    nameIs(c.name, &.{ "Lean", "ofReduceBool" }))
                    return error.Unsupported;
                const info = self.decls.get(c.name) orelse
                    return error.Invalid;
                if (info.is_unsafe and !self.current_unsafe)
                    return error.Invalid;
                if (c.levels.len != info.level_params.len)
                    return error.Invalid;
                break :blk try self.substLevelsInExpr(
                    info.type,
                    info.level_params,
                    c.levels,
                );
            },
            .app => |app| blk: {
                const f_ty = try self.whnf(try self.infer(app.@"fn"));
                if (f_ty.* != .forall_e) return error.Invalid;
                try self.check(app.arg, f_ty.forall_e.type);
                break :blk try self.subst(f_ty.forall_e.body, 0, app.arg);
            },
            .lam => |binder| blk: {
                try self.checkIsSort(binder.type);
                try self.ctx.append(self.alloc, binder.type);
                defer _ = self.ctx.pop();
                const body_ty = try self.infer(binder.body);
                break :blk try self.mkExpr(.{ .forall_e = .{
                    .name = binder.name,
                    .type = binder.type,
                    .body = body_ty,
                    .binder_info = binder.binder_info,
                } });
            },
            .forall_e => |binder| blk: {
                const dom_sort = try self.inferSort(binder.type);
                try self.ctx.append(self.alloc, binder.type);
                defer _ = self.ctx.pop();
                const body_sort = try self.inferSort(binder.body);
                break :blk try self.mkExpr(.{ .sort = try self.mkLevel(.{
                    .imax = .{ .lhs = dom_sort, .rhs = body_sort },
                }) });
            },
            .let_e => |let_e| blk: {
                try self.checkIsSort(let_e.type);
                try self.check(let_e.value, let_e.type);
                try self.ctx.append(self.alloc, let_e.type);
                defer _ = self.ctx.pop();
                const body_ty = try self.infer(let_e.body);
                break :blk try self.subst(body_ty, 0, let_e.value);
            },
            .proj, .nat_val, .str_val => return error.Unsupported,
        };
    }

    fn inferSort(self: *Checker, expr: *const Expr) Error!*const Level {
        const ty = try self.whnf(try self.infer(expr));
        if (ty.* != .sort) return error.Invalid;
        return ty.sort;
    }

    fn checkIsSort(self: *Checker, expr: *const Expr) Error!void {
        _ = try self.inferSort(expr);
    }

    fn check(self: *Checker, expr: *const Expr, expected: *const Expr) Error!void {
        const actual = try self.infer(expr);
        if (!try self.defEq(actual, expected)) return error.Invalid;
    }

    // -- declaration checking -------------------------------------------------------

    /// Decline expressions outside the supported fragment, wherever they
    /// occur in a declaration's type or (checked) value, even under
    /// binders inference might never reach. The visited set keeps shared
    /// subexpressions from being walked repeatedly.
    fn checkSupported(
        self: *Checker,
        expr: *const Expr,
        visited: *std.AutoHashMap(*const Expr, void),
    ) Error!void {
        try self.enter();
        defer self.leave();
        if (visited.contains(expr)) return;
        try visited.put(expr, {});
        switch (expr.*) {
            .bvar, .sort, .@"const" => {},
            .app => |app| {
                try self.checkSupported(app.@"fn", visited);
                try self.checkSupported(app.arg, visited);
            },
            .lam, .forall_e => |binder| {
                try self.checkSupported(binder.type, visited);
                try self.checkSupported(binder.body, visited);
            },
            .let_e => |let_e| {
                try self.checkSupported(let_e.type, visited);
                try self.checkSupported(let_e.value, visited);
                try self.checkSupported(let_e.body, visited);
            },
            .proj, .nat_val, .str_val => return error.Unsupported,
        }
    }

    fn collectExprLevelParams(
        self: *Checker,
        expr: *const Expr,
        visited: *std.AutoHashMap(*const Expr, void),
        out: *std.ArrayList(*const Name),
    ) Error!void {
        try self.enter();
        defer self.leave();
        if (visited.contains(expr)) return;
        try visited.put(expr, {});
        switch (expr.*) {
            .bvar => {},
            .sort => |level| try self.collectParams(level, out),
            .@"const" => |c| {
                for (c.levels) |level| {
                    try self.collectParams(level, out);
                }
            },
            .app => |app| {
                try self.collectExprLevelParams(app.@"fn", visited, out);
                try self.collectExprLevelParams(app.arg, visited, out);
            },
            .lam, .forall_e => |binder| {
                try self.collectExprLevelParams(binder.type, visited, out);
                try self.collectExprLevelParams(binder.body, visited, out);
            },
            .let_e => |let_e| {
                try self.collectExprLevelParams(let_e.type, visited, out);
                try self.collectExprLevelParams(let_e.value, visited, out);
                try self.collectExprLevelParams(let_e.body, visited, out);
            },
            .proj, .nat_val, .str_val => return error.Unsupported,
        }
    }

    fn checkLevelParamsDeclared(
        self: *Checker,
        level_params: []const *const Name,
        exprs: []const *const Expr,
    ) Error!void {
        var visited: std.AutoHashMap(*const Expr, void) = .init(self.alloc);
        var used: std.ArrayList(*const Name) = .empty;
        for (exprs) |expr| {
            try self.collectExprLevelParams(expr, &visited, &used);
        }
        for (used.items) |p| {
            if (!containsName(level_params, p)) return error.Invalid;
        }
    }

    pub fn checkEnv(self: *Checker) Error!void {
        for (self.env.decls) |decl| {
            try self.checkDecl(decl);
        }
    }

    fn checkDecl(self: *Checker, decl: export_mod.Decl) Error!void {
        // Normalize the variants this milestone checks into one shape.
        const info: DeclInfo = switch (decl) {
            .axiom => |d| .{
                .kind = .axiom,
                .level_params = d.level_params,
                .type = d.type,
                .value = null,
                .is_unsafe = d.is_unsafe,
            },
            .def => |d| blk: {
                if (d.all_len > 1) return error.Unsupported;
                break :blk .{
                    .kind = .def,
                    .level_params = d.level_params,
                    .type = d.type,
                    .value = d.value,
                    .is_unsafe = d.is_unsafe,
                };
            },
            .thm => |d| blk: {
                if (d.all_len > 1) return error.Unsupported;
                break :blk .{
                    .kind = .thm,
                    .level_params = d.level_params,
                    .type = d.type,
                    .value = d.value,
                    .is_unsafe = false,
                };
            },
            .@"opaque" => |d| blk: {
                if (d.all_len > 1) return error.Unsupported;
                break :blk .{
                    .kind = .@"opaque",
                    .level_params = d.level_params,
                    .type = d.type,
                    .value = d.value,
                    .is_unsafe = d.is_unsafe,
                };
            },
            .quot, .inductive => return error.Unsupported,
        };

        var visited: std.AutoHashMap(*const Expr, void) = .init(self.alloc);
        try self.checkSupported(info.type, &visited);

        self.current_unsafe = info.is_unsafe;
        defer self.current_unsafe = false;

        // The declared type must itself be a type; for theorems, a Prop.
        const type_sort = try self.inferSort(info.type);
        if (info.kind == .thm and
            !try self.levelDefEq(type_sort, &export_mod.zero_level))
            return error.Invalid;

        var value: ?*const Expr = null;
        if (info.value) |value_expr| {
            if (info.is_unsafe) {
                // Recorded but not checked, and safe declarations may
                // not reference it. Its value is never unfolded.
            } else {
                value = value_expr;
                try self.checkSupported(value_expr, &visited);
                try self.checkLevelParamsDeclared(
                    info.level_params,
                    &.{ info.type, value_expr },
                );
                try self.check(value_expr, info.type);
            }
        } else {
            try self.checkLevelParamsDeclared(info.level_params, &.{info.type});
        }

        try self.decls.put(decl.name(), .{
            .kind = info.kind,
            .level_params = info.level_params,
            .type = info.type,
            .value = value,
            .is_unsafe = info.is_unsafe,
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

    const u_name: Name = .{ .str = .{
        .pre = &export_mod.anonymous_name,
        .str = "u",
    } };
    const v_name: Name = .{ .str = .{
        .pre = &export_mod.anonymous_name,
        .str = "v",
    } };
    const zero: Level = .zero;
    const one: Level = .{ .succ = &zero };
    const u: Level = .{ .param = &u_name };
    const v: Level = .{ .param = &v_name };
    const max_uv: Level = .{ .max = .{ .lhs = &u, .rhs = &v } };
    const max_vu: Level = .{ .max = .{ .lhs = &v, .rhs = &u } };
    try std.testing.expect(try checker.levelDefEq(&max_uv, &max_vu));
    // imax u 0 = 0, imax u 1 = max u 1
    const imax_u0: Level = .{ .imax = .{ .lhs = &u, .rhs = &zero } };
    try std.testing.expect(try checker.levelDefEq(&imax_u0, &zero));
    const imax_u1: Level = .{ .imax = .{ .lhs = &u, .rhs = &one } };
    const max_u1: Level = .{ .max = .{ .lhs = &u, .rhs = &one } };
    try std.testing.expect(try checker.levelDefEq(&imax_u1, &max_u1));
    // max u 1 != succ u
    const succ_u: Level = .{ .succ = &u };
    try std.testing.expect(!try checker.levelDefEq(&max_u1, &succ_u));
}
