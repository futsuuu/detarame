//! Type checker for a fragment of Lean declarations.
//!
//! Supported: axiom / definition / theorem / opaque declarations
//! over sort / constant / application / lambda / forall / let /
//! bound variable, with universe levels (successor / max / imax /
//! parameter), beta / delta / zeta
//! reduction, eta and proof irrelevance in definitional equality.
//!
//! Inductive and quotient declarations, projections, Nat/String
//! literals and mutual groups are declined (error.Unsupported),
//! never accepted. Unsafe / partial declarations are recorded but
//! not checked, and safe declarations may not reference them.

const std = @import("std");
const Allocator = std.mem.Allocator;
const lean4export = @import("lean4export.zig");
const Environment = lean4export.Environment;
const Error = lean4export.Error;
const Name = lean4export.Name;
const Level = lean4export.Level;
const ExpressionNode = lean4export.ExpressionNode;
const Budget = @import("budget.zig");
const Levels = @import("levels.zig");
const Terms = @import("terms.zig");

const DeclarationInfo = struct {
    kind: lean4export.DeclarationKind,
    level_parameters: []const *const Name,
    type: *const ExpressionNode,
    value: ?*const ExpressionNode,
    is_unsafe: bool,
};

pub const Checker = struct {
    alloc: Allocator,

    // Checked declarations by name; interned names make the pointer
    // the identity.
    declarations: std.AutoHashMap(*const Name, DeclarationInfo),

    context: std.ArrayList(*const ExpressionNode) = .empty, // binder types, innermost last
    current_unsafe: bool = false,

    // Shared by the level, term and checker operations. Allocated so
    // the pointers inside `levels` stay valid when the Checker value
    // itself moves.
    budget: *Budget,
    levels: Levels,
    terms: Terms,

    pub fn init(alloc: Allocator) Error!Checker {
        const budget = try alloc.create(Budget);
        budget.* = .{};
        return .{
            .alloc = alloc,
            .declarations = .init(alloc),
            .budget = budget,
            .levels = .{ .alloc = alloc, .budget = budget },
            .terms = .{
                .alloc = alloc,
                .budget = budget,
                .levels = .{ .alloc = alloc, .budget = budget },
            },
        };
    }

    fn weakHeadNormalForm(self: *Checker, expression: *const ExpressionNode) Error!*const ExpressionNode {
        try self.budget.enter();
        defer self.budget.leave();
        return switch (expression.*) {
            .application => |application| blk: {
                const function = try self.weakHeadNormalForm(application.function);
                if (function.* == .lambda) {
                    break :blk try self.weakHeadNormalForm(try self.terms.substitute(function.lambda.body, 0, application.argument));
                }
                break :blk if (function == application.function)
                    expression
                else
                    try self.terms.create(.{ .application = .{ .function = function, .argument = application.argument } });
            },
            .let => |let_expression| if (!let_expression.non_dependent)
                try self.weakHeadNormalForm(try self.terms.substitute(let_expression.body, 0, let_expression.value))
            else
                expression,
            .constant => |constant| blk: {
                const info = self.declarations.get(constant.name) orelse break :blk expression;
                if (info.kind != .definition) break :blk expression;
                const value = info.value orelse break :blk expression;
                if (constant.levels.len != info.level_parameters.len) break :blk expression;
                const instantiated = try self.terms.substituteLevels(
                    value,
                    info.level_parameters,
                    constant.levels,
                );
                break :blk try self.weakHeadNormalForm(instantiated);
            },
            else => expression,
        };
    }

    test weakHeadNormalForm {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        var checker = try Checker.init(arena.allocator());
        const x_name: Name = .{ .string = .{ .prefix = &lean4export.anonymous_name, .string = "x" } };
        const a_name: Name = .{ .string = .{ .prefix = &lean4export.anonymous_name, .string = "a" } };
        const prop: ExpressionNode = .{ .sort = &lean4export.zero_level };
        const bound_zero: ExpressionNode = .{ .bound_variable = 0 };
        const identity: ExpressionNode = .{ .lambda = .{
            .name = &x_name,
            .type = &prop,
            .body = &bound_zero,
            .binder_info = .default,
        } };
        const a: ExpressionNode = .{ .constant = .{ .name = &a_name, .levels = &.{} } };
        // (fun x => x) a reduces to a.
        const applied: ExpressionNode = .{
            .application = .{ .function = &identity, .argument = &a },
        };
        try std.testing.expectEqual(&a, try checker.weakHeadNormalForm(&applied));
    }

    test "weakHeadNormalForm zeta-reduces a let" {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        var checker = try Checker.init(arena.allocator());
        const x_name: Name = .{ .string = .{ .prefix = &lean4export.anonymous_name, .string = "x" } };
        const a_name: Name = .{ .string = .{ .prefix = &lean4export.anonymous_name, .string = "a" } };
        const prop: ExpressionNode = .{ .sort = &lean4export.zero_level };
        const bound_zero: ExpressionNode = .{ .bound_variable = 0 };
        const a: ExpressionNode = .{ .constant = .{ .name = &a_name, .levels = &.{} } };
        // let x : Prop := a; x reduces to a.
        const let_expression: ExpressionNode = .{ .let = .{
            .name = &x_name,
            .type = &prop,
            .value = &a,
            .body = &bound_zero,
            .non_dependent = false,
        } };
        try std.testing.expectEqual(&a, try checker.weakHeadNormalForm(&let_expression));
    }

    test "weakHeadNormalForm leaves a non-dependent let alone" {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        var checker = try Checker.init(arena.allocator());
        const x_name: Name = .{ .string = .{ .prefix = &lean4export.anonymous_name, .string = "x" } };
        const a_name: Name = .{ .string = .{ .prefix = &lean4export.anonymous_name, .string = "a" } };
        const prop: ExpressionNode = .{ .sort = &lean4export.zero_level };
        const bound_zero: ExpressionNode = .{ .bound_variable = 0 };
        const a: ExpressionNode = .{ .constant = .{ .name = &a_name, .levels = &.{} } };
        const let_expression: ExpressionNode = .{ .let = .{
            .name = &x_name,
            .type = &prop,
            .value = &a,
            .body = &bound_zero,
            .non_dependent = true,
        } };
        try std.testing.expectEqual(&let_expression, try checker.weakHeadNormalForm(&let_expression));
    }

    test "weakHeadNormalForm unfolds a definition" {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        var checker = try Checker.init(arena.allocator());
        const decl_name: Name = .{ .string = .{ .prefix = &lean4export.anonymous_name, .string = "answer" } };
        const prop: ExpressionNode = .{ .sort = &lean4export.zero_level };
        // definition answer : Prop := Prop
        try checker.declarations.put(&decl_name, .{
            .kind = .definition,
            .level_parameters = &.{},
            .type = &prop,
            .value = &prop,
            .is_unsafe = false,
        });
        const constant: ExpressionNode = .{ .constant = .{ .name = &decl_name, .levels = &.{} } };
        try std.testing.expectEqual(&prop, try checker.weakHeadNormalForm(&constant));
    }

    test "weakHeadNormalForm does not unfold an axiom" {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        var checker = try Checker.init(arena.allocator());
        const decl_name: Name = .{ .string = .{ .prefix = &lean4export.anonymous_name, .string = "assumed" } };
        const prop: ExpressionNode = .{ .sort = &lean4export.zero_level };
        // axiom assumed : Prop := Prop
        try checker.declarations.put(&decl_name, .{
            .kind = .axiom,
            .level_parameters = &.{},
            .type = &prop,
            .value = &prop,
            .is_unsafe = false,
        });
        const constant: ExpressionNode = .{ .constant = .{ .name = &decl_name, .levels = &.{} } };
        try std.testing.expectEqual(&constant, try checker.weakHeadNormalForm(&constant));
    }

    test "weakHeadNormalForm does not unfold a theorem" {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        var checker = try Checker.init(arena.allocator());
        const decl_name: Name = .{ .string = .{ .prefix = &lean4export.anonymous_name, .string = "proved" } };
        const prop: ExpressionNode = .{ .sort = &lean4export.zero_level };
        // theorem proved : Prop := Prop
        try checker.declarations.put(&decl_name, .{
            .kind = .theorem,
            .level_parameters = &.{},
            .type = &prop,
            .value = &prop,
            .is_unsafe = false,
        });
        const constant: ExpressionNode = .{ .constant = .{ .name = &decl_name, .levels = &.{} } };
        try std.testing.expectEqual(&constant, try checker.weakHeadNormalForm(&constant));
    }

    test "weakHeadNormalForm does not unfold an opaque" {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        var checker = try Checker.init(arena.allocator());
        const decl_name: Name = .{ .string = .{ .prefix = &lean4export.anonymous_name, .string = "hidden" } };
        const prop: ExpressionNode = .{ .sort = &lean4export.zero_level };
        // opaque hidden : Prop := Prop
        try checker.declarations.put(&decl_name, .{
            .kind = .@"opaque",
            .level_parameters = &.{},
            .type = &prop,
            .value = &prop,
            .is_unsafe = false,
        });
        const constant: ExpressionNode = .{ .constant = .{ .name = &decl_name, .levels = &.{} } };
        try std.testing.expectEqual(&constant, try checker.weakHeadNormalForm(&constant));
    }

    fn definitionallyEqual(self: *Checker, x: *const ExpressionNode, y: *const ExpressionNode) Error!bool {
        if (x == y) return true;
        try self.budget.enter();
        defer self.budget.leave();

        const x_normal_form = try self.weakHeadNormalForm(x);
        const y_normal_form = try self.weakHeadNormalForm(y);
        if (x_normal_form == y_normal_form) return true;
        if (try self.definitionallyEqualWeakHeadNormalForms(x_normal_form, y_normal_form)) return true;

        if (x_normal_form.* == .lambda and y_normal_form.* != .lambda) {
            if (try self.definitionallyEqualByEta(x_normal_form.lambda, y_normal_form)) return true;
        }
        if (y_normal_form.* == .lambda and x_normal_form.* != .lambda) {
            if (try self.definitionallyEqualByEta(y_normal_form.lambda, x_normal_form)) return true;
        }

        return self.definitionallyEqualByProofIrrelevance(x, y);
    }

    fn definitionallyEqualByEta(
        self: *Checker,
        lambda: lean4export.Binder,
        other: *const ExpressionNode,
    ) Error!bool {
        const shifted = try self.terms.shift(other, 1, 0);
        const bound_variable_zero = try self.terms.create(.{ .bound_variable = 0 });
        const applied = try self.terms.create(.{
            .application = .{ .function = shifted, .argument = bound_variable_zero },
        });
        try self.context.append(self.alloc, lambda.type);
        defer _ = self.context.pop();
        return self.definitionallyEqual(lambda.body, applied);
    }

    fn definitionallyEqualByProofIrrelevance(self: *Checker, x: *const ExpressionNode, y: *const ExpressionNode) Error!bool {
        const x_type = self.infer(x) catch |err| switch (err) {
            error.Invalid => return false,
            else => return err,
        };
        const sort_of_x_type = self.infer(x_type) catch |err| switch (err) {
            error.Invalid => return false,
            else => return err,
        };
        const sort = try self.weakHeadNormalForm(sort_of_x_type);
        if (sort.* != .sort) return false;
        if (!try self.levels.definitionallyEqual(sort.sort, &lean4export.zero_level)) return false;
        const y_type = self.infer(y) catch |err| switch (err) {
            error.Invalid => return false,
            else => return err,
        };
        return self.definitionallyEqual(x_type, y_type);
    }

    fn definitionallyEqualWeakHeadNormalForms(self: *Checker, x: *const ExpressionNode, y: *const ExpressionNode) Error!bool {
        if (std.meta.activeTag(x.*) != std.meta.activeTag(y.*)) return false;
        return switch (x.*) {
            .bound_variable => |index| index == y.bound_variable,
            .sort => |level| try self.levels.definitionallyEqual(level, y.sort),
            .constant => |constant| blk: {
                if (constant.name != y.constant.name) break :blk false;
                if (constant.levels.len != y.constant.levels.len) break :blk false;
                for (constant.levels, y.constant.levels) |lx, ly| {
                    if (!try self.levels.definitionallyEqual(lx, ly)) break :blk false;
                }
                break :blk true;
            },
            .application => |application| try self.definitionallyEqual(application.function, y.application.function) and
                try self.definitionallyEqual(application.argument, y.application.argument),
            .lambda => |binder| try self.definitionallyEqualBinders(binder, y.lambda),
            .forall => |binder| try self.definitionallyEqualBinders(binder, y.forall),
            .let => |let_expression| blk: {
                if (let_expression.non_dependent != y.let.non_dependent) break :blk false;
                if (!try self.definitionallyEqual(let_expression.type, y.let.type)) break :blk false;
                if (!try self.definitionallyEqual(let_expression.value, y.let.value)) break :blk false;
                try self.context.append(self.alloc, let_expression.type);
                defer _ = self.context.pop();
                break :blk try self.definitionallyEqual(let_expression.body, y.let.body);
            },
            // Unreachable in checked declarations (see checkSupported),
            // but decline rather than guess if one slips through.
            .projection, .natural_literal, .string_literal => return error.Unsupported,
        };
    }

    fn definitionallyEqualBinders(
        self: *Checker,
        x: lean4export.Binder,
        y: lean4export.Binder,
    ) Error!bool {
        if (!try self.definitionallyEqual(x.type, y.type)) return false;
        try self.context.append(self.alloc, x.type);
        defer _ = self.context.pop();
        return self.definitionallyEqual(x.body, y.body);
    }

    test definitionallyEqual {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        var checker = try Checker.init(arena.allocator());
        const f_name: Name = .{ .string = .{ .prefix = &lean4export.anonymous_name, .string = "f" } };
        const x_name: Name = .{ .string = .{ .prefix = &lean4export.anonymous_name, .string = "x" } };
        const prop: ExpressionNode = .{ .sort = &lean4export.zero_level };
        // f and (fun x => f x) are definitionally equal (eta).
        const f: ExpressionNode = .{ .constant = .{ .name = &f_name, .levels = &.{} } };
        const bound_zero: ExpressionNode = .{ .bound_variable = 0 };
        const f_applied: ExpressionNode = .{
            .application = .{ .function = &f, .argument = &bound_zero },
        };
        const eta_expanded: ExpressionNode = .{ .lambda = .{
            .name = &x_name,
            .type = &prop,
            .body = &f_applied,
            .binder_info = .default,
        } };
        try std.testing.expect(try checker.definitionallyEqual(&f, &eta_expanded));
        try std.testing.expect(try checker.definitionallyEqual(&eta_expanded, &f));
    }

    test "definitionallyEqual identifies proofs of the same proposition" {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        var checker = try Checker.init(arena.allocator());
        const p_name: Name = .{ .string = .{ .prefix = &lean4export.anonymous_name, .string = "p" } };
        const h1_name: Name = .{ .string = .{ .prefix = &lean4export.anonymous_name, .string = "h1" } };
        const h2_name: Name = .{ .string = .{ .prefix = &lean4export.anonymous_name, .string = "h2" } };
        const prop: ExpressionNode = .{ .sort = &lean4export.zero_level };
        // axiom p : Prop; axiom h1 : p; axiom h2 : p
        const p: ExpressionNode = .{ .constant = .{ .name = &p_name, .levels = &.{} } };
        try checker.declarations.put(&p_name, .{
            .kind = .axiom,
            .level_parameters = &.{},
            .type = &prop,
            .value = null,
            .is_unsafe = false,
        });
        try checker.declarations.put(&h1_name, .{
            .kind = .axiom,
            .level_parameters = &.{},
            .type = &p,
            .value = null,
            .is_unsafe = false,
        });
        try checker.declarations.put(&h2_name, .{
            .kind = .axiom,
            .level_parameters = &.{},
            .type = &p,
            .value = null,
            .is_unsafe = false,
        });
        const h1: ExpressionNode = .{ .constant = .{ .name = &h1_name, .levels = &.{} } };
        const h2: ExpressionNode = .{ .constant = .{ .name = &h2_name, .levels = &.{} } };
        try std.testing.expect(try checker.definitionallyEqual(&h1, &h2));
    }

    test "definitionallyEqual does not identify elements of a type" {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        var checker = try Checker.init(arena.allocator());
        const a_name: Name = .{ .string = .{ .prefix = &lean4export.anonymous_name, .string = "a" } };
        const b_name: Name = .{ .string = .{ .prefix = &lean4export.anonymous_name, .string = "b" } };
        const one: Level = .{ .successor = &lean4export.zero_level };
        const type_zero: ExpressionNode = .{ .sort = &one };
        // axiom a : Type 0; axiom b : Type 0
        try checker.declarations.put(&a_name, .{
            .kind = .axiom,
            .level_parameters = &.{},
            .type = &type_zero,
            .value = null,
            .is_unsafe = false,
        });
        try checker.declarations.put(&b_name, .{
            .kind = .axiom,
            .level_parameters = &.{},
            .type = &type_zero,
            .value = null,
            .is_unsafe = false,
        });
        const a: ExpressionNode = .{ .constant = .{ .name = &a_name, .levels = &.{} } };
        const b: ExpressionNode = .{ .constant = .{ .name = &b_name, .levels = &.{} } };
        try std.testing.expect(!try checker.definitionallyEqual(&a, &b));
    }

    fn infer(self: *Checker, expression: *const ExpressionNode) Error!*const ExpressionNode {
        try self.budget.enter();
        defer self.budget.leave();
        return switch (expression.*) {
            .bound_variable => |index| blk: {
                if (index >= self.context.items.len) return error.Invalid;
                const y_type = self.context.items[self.context.items.len - 1 - @as(usize, @intCast(index))];
                break :blk try self.terms.shift(y_type, @intCast(index + 1), 0);
            },
            .sort => |level| try self.terms.create(.{
                .sort = try self.levels.create(.{ .successor = level }),
            }),
            .constant => |constant| blk: {
                // native_decide support is declined.
                if (nameIs(constant.name, &.{ "Lean", "trustCompiler" }) or
                    nameIs(constant.name, &.{ "Lean", "ofReduceBool" }))
                    return error.Unsupported;
                const info = self.declarations.get(constant.name) orelse
                    return error.Invalid;
                if (info.is_unsafe and !self.current_unsafe)
                    return error.Invalid;
                if (constant.levels.len != info.level_parameters.len)
                    return error.Invalid;
                break :blk try self.terms.substituteLevels(
                    info.type,
                    info.level_parameters,
                    constant.levels,
                );
            },
            .application => |application| blk: {
                const function_type = try self.weakHeadNormalForm(try self.infer(application.function));
                if (function_type.* != .forall) return error.Invalid;
                try self.check(application.argument, function_type.forall.type);
                break :blk try self.terms.substitute(function_type.forall.body, 0, application.argument);
            },
            .lambda => |binder| blk: {
                try self.checkIsSort(binder.type);
                try self.context.append(self.alloc, binder.type);
                defer _ = self.context.pop();
                const body_type = try self.infer(binder.body);
                break :blk try self.terms.create(.{ .forall = .{
                    .name = binder.name,
                    .type = binder.type,
                    .body = body_type,
                    .binder_info = binder.binder_info,
                } });
            },
            .forall => |binder| blk: {
                const domain_sort = try self.inferSort(binder.type);
                try self.context.append(self.alloc, binder.type);
                defer _ = self.context.pop();
                const body_sort = try self.inferSort(binder.body);
                break :blk try self.terms.create(.{ .sort = try self.levels.create(.{
                    .imax = .{ .lhs = domain_sort, .rhs = body_sort },
                }) });
            },
            .let => |let_expression| blk: {
                try self.checkIsSort(let_expression.type);
                try self.check(let_expression.value, let_expression.type);
                try self.context.append(self.alloc, let_expression.type);
                defer _ = self.context.pop();
                const body_type = try self.infer(let_expression.body);
                break :blk try self.terms.substitute(body_type, 0, let_expression.value);
            },
            .projection, .natural_literal, .string_literal => return error.Unsupported,
        };
    }

    test infer {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        var checker = try Checker.init(arena.allocator());
        const p_name: Name = .{ .string = .{ .prefix = &lean4export.anonymous_name, .string = "p" } };
        const h_name: Name = .{ .string = .{ .prefix = &lean4export.anonymous_name, .string = "h" } };
        const prop: ExpressionNode = .{ .sort = &lean4export.zero_level };
        // axiom p : Prop. (h : p) -> p is a proposition.
        const p: ExpressionNode = .{ .constant = .{ .name = &p_name, .levels = &.{} } };
        try checker.declarations.put(&p_name, .{
            .kind = .axiom,
            .level_parameters = &.{},
            .type = &prop,
            .value = null,
            .is_unsafe = false,
        });
        const pi: ExpressionNode = .{ .forall = .{
            .name = &h_name,
            .type = &p,
            .body = &p,
            .binder_info = .default,
        } };
        try std.testing.expect(try checker.definitionallyEqual(try checker.infer(&pi), &prop));
    }

    test "infer: Sort u lives in Sort (u + 1)" {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        var checker = try Checker.init(arena.allocator());
        const prop: ExpressionNode = .{ .sort = &lean4export.zero_level };
        const one: Level = .{ .successor = &lean4export.zero_level };
        const type_zero: ExpressionNode = .{ .sort = &one };
        // Prop : Type 0
        try std.testing.expect(try checker.definitionallyEqual(try checker.infer(&prop), &type_zero));
    }

    test "infer instantiates a constant's universe levels" {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        var checker = try Checker.init(arena.allocator());
        const u_name: Name = .{ .string = .{ .prefix = &lean4export.anonymous_name, .string = "u" } };
        const x_name: Name = .{ .string = .{ .prefix = &lean4export.anonymous_name, .string = "x" } };
        const id_name: Name = .{ .string = .{ .prefix = &lean4export.anonymous_name, .string = "id" } };
        // axiom id.{u} : Sort u -> Sort u. id.{1} : Type 0 -> Type 0.
        const u: Level = .{ .parameter = &u_name };
        const sort_u: ExpressionNode = .{ .sort = &u };
        const id_type: ExpressionNode = .{ .forall = .{
            .name = &x_name,
            .type = &sort_u,
            .body = &sort_u,
            .binder_info = .default,
        } };
        try checker.declarations.put(&id_name, .{
            .kind = .axiom,
            .level_parameters = &.{&u_name},
            .type = &id_type,
            .value = null,
            .is_unsafe = false,
        });
        const one: Level = .{ .successor = &lean4export.zero_level };
        const id_at_one: ExpressionNode = .{ .constant = .{
            .name = &id_name,
            .levels = &.{&one},
        } };
        const type_zero: ExpressionNode = .{ .sort = &one };
        const expected: ExpressionNode = .{ .forall = .{
            .name = &x_name,
            .type = &type_zero,
            .body = &type_zero,
            .binder_info = .default,
        } };
        try std.testing.expect(try checker.definitionallyEqual(try checker.infer(&id_at_one), &expected));
    }

    test "infer rejects a constant with the wrong number of universe levels" {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        var checker = try Checker.init(arena.allocator());
        const u_name: Name = .{ .string = .{ .prefix = &lean4export.anonymous_name, .string = "u" } };
        const x_name: Name = .{ .string = .{ .prefix = &lean4export.anonymous_name, .string = "x" } };
        const id_name: Name = .{ .string = .{ .prefix = &lean4export.anonymous_name, .string = "id" } };
        // axiom id.{u} : Sort u -> Sort u, used without levels.
        const u: Level = .{ .parameter = &u_name };
        const sort_u: ExpressionNode = .{ .sort = &u };
        const id_type: ExpressionNode = .{ .forall = .{
            .name = &x_name,
            .type = &sort_u,
            .body = &sort_u,
            .binder_info = .default,
        } };
        try checker.declarations.put(&id_name, .{
            .kind = .axiom,
            .level_parameters = &.{&u_name},
            .type = &id_type,
            .value = null,
            .is_unsafe = false,
        });
        const id_without_levels: ExpressionNode = .{ .constant = .{
            .name = &id_name,
            .levels = &.{},
        } };
        try std.testing.expectError(error.Invalid, checker.infer(&id_without_levels));
    }

    fn inferSort(self: *Checker, expression: *const ExpressionNode) Error!*const Level {
        const y_type = try self.weakHeadNormalForm(try self.infer(expression));
        if (y_type.* != .sort) return error.Invalid;
        return y_type.sort;
    }

    fn checkIsSort(self: *Checker, expression: *const ExpressionNode) Error!void {
        _ = try self.inferSort(expression);
    }

    fn check(self: *Checker, expression: *const ExpressionNode, expected: *const ExpressionNode) Error!void {
        const actual = try self.infer(expression);
        if (!try self.definitionallyEqual(actual, expected)) return error.Invalid;
    }

    // Decline expressions outside the supported fragment wherever
    // they occur, even under binders inference might never reach.
    // The visited set keeps shared subexpressions from being walked
    // repeatedly.
    fn checkSupported(
        self: *Checker,
        expression: *const ExpressionNode,
        visited: *std.AutoHashMap(*const ExpressionNode, void),
    ) Error!void {
        try self.budget.enter();
        defer self.budget.leave();
        if (visited.contains(expression)) return;
        try visited.put(expression, {});
        switch (expression.*) {
            .bound_variable, .sort, .constant => {},
            .application => |application| {
                try self.checkSupported(application.function, visited);
                try self.checkSupported(application.argument, visited);
            },
            .lambda, .forall => |binder| {
                try self.checkSupported(binder.type, visited);
                try self.checkSupported(binder.body, visited);
            },
            .let => |let_expression| {
                try self.checkSupported(let_expression.type, visited);
                try self.checkSupported(let_expression.value, visited);
                try self.checkSupported(let_expression.body, visited);
            },
            .projection, .natural_literal, .string_literal => return error.Unsupported,
        }
    }

    test checkSupported {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        var checker = try Checker.init(arena.allocator());
        const x_name: Name = .{ .string = .{ .prefix = &lean4export.anonymous_name, .string = "x" } };
        const point_name: Name = .{ .string = .{ .prefix = &lean4export.anonymous_name, .string = "Point" } };
        const prop: ExpressionNode = .{ .sort = &lean4export.zero_level };
        // A projection under a binder is declined even though
        // inference might never reach it.
        const bound_zero: ExpressionNode = .{ .bound_variable = 0 };
        const projection: ExpressionNode = .{ .projection = .{
            .type_name = &point_name,
            .index = 0,
            .structure = &bound_zero,
        } };
        const lambda: ExpressionNode = .{ .lambda = .{
            .name = &x_name,
            .type = &prop,
            .body = &projection,
            .binder_info = .default,
        } };
        var visited: std.AutoHashMap(*const ExpressionNode, void) = .init(arena.allocator());
        try std.testing.expectError(error.Unsupported, checker.checkSupported(&lambda, &visited));
    }

    fn collectExpressionLevelParameters(
        self: *Checker,
        expression: *const ExpressionNode,
        visited: *std.AutoHashMap(*const ExpressionNode, void),
        out: *std.ArrayList(*const Name),
    ) Error!void {
        try self.budget.enter();
        defer self.budget.leave();
        if (visited.contains(expression)) return;
        try visited.put(expression, {});
        switch (expression.*) {
            .bound_variable => {},
            .sort => |level| try self.levels.collectParameters(level, out),
            .constant => |constant| {
                for (constant.levels) |level| {
                    try self.levels.collectParameters(level, out);
                }
            },
            .application => |application| {
                try self.collectExpressionLevelParameters(application.function, visited, out);
                try self.collectExpressionLevelParameters(application.argument, visited, out);
            },
            .lambda, .forall => |binder| {
                try self.collectExpressionLevelParameters(binder.type, visited, out);
                try self.collectExpressionLevelParameters(binder.body, visited, out);
            },
            .let => |let_expression| {
                try self.collectExpressionLevelParameters(let_expression.type, visited, out);
                try self.collectExpressionLevelParameters(let_expression.value, visited, out);
                try self.collectExpressionLevelParameters(let_expression.body, visited, out);
            },
            .projection, .natural_literal, .string_literal => return error.Unsupported,
        }
    }

    fn checkLevelParametersDeclared(
        self: *Checker,
        level_parameters: []const *const Name,
        expressions: []const *const ExpressionNode,
    ) Error!void {
        var visited: std.AutoHashMap(*const ExpressionNode, void) = .init(self.alloc);
        var used: std.ArrayList(*const Name) = .empty;
        for (expressions) |expression| {
            try self.collectExpressionLevelParameters(expression, &visited, &used);
        }
        for (used.items) |parameter| {
            if (!Levels.containsName(level_parameters, parameter)) return error.Invalid;
        }
    }

    pub fn checkEnvironment(self: *Checker, environment: *const Environment) Error!void {
        for (environment.declarations) |declaration| {
            try self.checkDeclaration(declaration);
        }
    }

    fn checkDeclaration(self: *Checker, declaration: lean4export.Declaration) Error!void {
        const info: DeclarationInfo = switch (declaration) {
            .axiom => |payload| .{
                .kind = .axiom,
                .level_parameters = payload.level_parameters,
                .type = payload.type,
                .value = null,
                .is_unsafe = payload.is_unsafe,
            },
            .definition => |payload| blk: {
                if (payload.mutual_group_size > 1) return error.Unsupported;
                break :blk .{
                    .kind = .definition,
                    .level_parameters = payload.level_parameters,
                    .type = payload.type,
                    .value = payload.value,
                    .is_unsafe = payload.is_unsafe,
                };
            },
            .theorem => |payload| blk: {
                if (payload.mutual_group_size > 1) return error.Unsupported;
                break :blk .{
                    .kind = .theorem,
                    .level_parameters = payload.level_parameters,
                    .type = payload.type,
                    .value = payload.value,
                    .is_unsafe = false,
                };
            },
            .@"opaque" => |payload| blk: {
                if (payload.mutual_group_size > 1) return error.Unsupported;
                break :blk .{
                    .kind = .@"opaque",
                    .level_parameters = payload.level_parameters,
                    .type = payload.type,
                    .value = payload.value,
                    .is_unsafe = payload.is_unsafe,
                };
            },
            .quotient, .inductive => return error.Unsupported,
        };

        var visited: std.AutoHashMap(*const ExpressionNode, void) = .init(self.alloc);
        try self.checkSupported(info.type, &visited);

        self.current_unsafe = info.is_unsafe;
        defer self.current_unsafe = false;

        const type_sort = try self.inferSort(info.type);
        if (info.kind == .theorem and
            !try self.levels.definitionallyEqual(type_sort, &lean4export.zero_level))
            return error.Invalid;

        var value: ?*const ExpressionNode = null;
        if (info.value) |value_expression| {
            if (info.is_unsafe) {
                // Recorded but not checked, and safe declarations may
                // not reference it. Its value is never unfolded.
            } else {
                value = value_expression;
                try self.checkSupported(value_expression, &visited);
                try self.checkLevelParametersDeclared(
                    info.level_parameters,
                    &.{ info.type, value_expression },
                );
                try self.check(value_expression, info.type);
            }
        } else {
            try self.checkLevelParametersDeclared(info.level_parameters, &.{info.type});
        }

        try self.declarations.put(declaration.name(), .{
            .kind = info.kind,
            .level_parameters = info.level_parameters,
            .type = info.type,
            .value = value,
            .is_unsafe = info.is_unsafe,
        });
    }
};

fn nameIs(name: *const Name, parts: []const []const u8) bool {
    var current = name;
    var i = parts.len;
    while (i > 0) {
        i -= 1;
        if (current.* != .string) return false;
        if (!std.mem.eql(u8, current.string.string, parts[i])) return false;
        current = current.string.prefix;
    }
    return current.* == .anonymous;
}

test nameIs {
    // Lean.ofReduceBool, as used for the native_decide decline.
    const lean_name: Name = .{ .string = .{ .prefix = &lean4export.anonymous_name, .string = "Lean" } };
    const full: Name = .{ .string = .{ .prefix = &lean_name, .string = "ofReduceBool" } };
    try std.testing.expect(nameIs(&full, &.{ "Lean", "ofReduceBool" }));
}

test "nameIs does not match a suffix alone" {
    const lean_name: Name = .{ .string = .{ .prefix = &lean4export.anonymous_name, .string = "Lean" } };
    const full: Name = .{ .string = .{ .prefix = &lean_name, .string = "ofReduceBool" } };
    try std.testing.expect(!nameIs(&full, &.{"ofReduceBool"}));
}

test "nameIs does not match a different component" {
    const lean_name: Name = .{ .string = .{ .prefix = &lean4export.anonymous_name, .string = "Lean" } };
    const full: Name = .{ .string = .{ .prefix = &lean_name, .string = "ofReduceBool" } };
    try std.testing.expect(!nameIs(&full, &.{ "Lean", "trustCompiler" }));
}

pub fn check(alloc: Allocator, environment: *const Environment) Error!void {
    var checker = try Checker.init(alloc);
    try checker.checkEnvironment(environment);
}

const meta_line =
    \\{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"x","version":"4.36.0"}}}
    \\
;

fn checkSource(src: []const u8) Error!void {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const environment = try lean4export.parse(arena.allocator(), src);
    return check(arena.allocator(), &environment);
}

test check {
    try checkSource(meta_line ++
        \\{"in":1,"str":{"pre":0,"str":"basicDef"}}
        \\{"il":1,"succ":0}
        \\{"ie":0,"sort":1}
        \\{"ie":1,"sort":0}
        \\{"def":{"all":[1],"hints":"opaque","levelParams":[],"name":1,"safety":"safe","type":0,"value":1}}
        \\
    );
}

test "check rejects a definition whose value has the wrong type" {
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
    // def betaReduction : constType Prop Prop := fun parameter => parameter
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

test "check rejects a self reference" {
    try std.testing.expectError(error.Invalid, checkSource(meta_line ++
        \\{"in":1,"str":{"pre":0,"str":"parameter"}}
        \\{"ie":0,"sort":0}
        \\{"const":{"name":1,"us":[]},"ie":1}
        \\{"thm":{"all":[1],"levelParams":[],"name":1,"type":0,"value":1}}
        \\
    ));
}

test "check declines an inductive declaration" {
    try std.testing.expectError(error.Unsupported, checkSource(meta_line ++
        \\{"in":1,"str":{"pre":0,"str":"Empty"}}
        \\{"ie":0,"sort":0}
        \\{"in":2,"str":{"pre":1,"str":"rec"}}
        \\{"in":3,"str":{"pre":0,"str":"u"}}
        \\{"il":1,"parameter":3}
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
