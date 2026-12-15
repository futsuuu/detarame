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

const DeclarationInfo = struct {
    kind: lean4export.DeclarationKind,
    level_parameters: []const *const Name,
    type: *const ExpressionNode,
    value: ?*const ExpressionNode,
    is_unsafe: bool,
};

// Fuel and depth limits turn non-terminating or adversarial inputs
// into declines instead of hangs or stack overflows.
const max_depth = 8192;
const fuel_limit: u64 = 50_000_000;

pub const Checker = struct {
    alloc: Allocator,
    environment: *const Environment,

    // Checked declarations by name; interned names make the pointer
    // the identity.
    declarations: std.AutoHashMap(*const Name, DeclarationInfo),

    context: std.ArrayList(*const ExpressionNode) = .empty, // binder types, innermost last
    current_unsafe: bool = false,
    fuel: u64 = fuel_limit,
    depth: usize = 0,

    pub fn init(alloc: Allocator, environment: *const Environment) Checker {
        return .{
            .alloc = alloc,
            .environment = environment,
            .declarations = .init(alloc),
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

    fn createLevel(self: *Checker, level: Level) Error!*const Level {
        const node = try self.alloc.create(Level);
        node.* = level;
        return node;
    }

    fn createExpression(self: *Checker, expression: ExpressionNode) Error!*const ExpressionNode {
        const node = try self.alloc.create(ExpressionNode);
        node.* = expression;
        return node;
    }

    const Atom = struct { parameter: ?*const Name, offset: u32 };

    fn collectLevelParameters(
        self: *Checker,
        level: *const Level,
        out: *std.ArrayList(*const Name),
    ) Error!void {
        try self.enter();
        defer self.leave();
        switch (level.*) {
            .zero => {},
            .successor => |inner| try self.collectLevelParameters(inner, out),
            .max, .imax => |both| {
                try self.collectLevelParameters(both.lhs, out);
                try self.collectLevelParameters(both.rhs, out);
            },
            .parameter => |name| {
                for (out.items) |parameter| {
                    if (parameter == name) return;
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
            .successor => false,
            .parameter => |name| containsName(zero_set, name),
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
            .zero => try out.append(self.alloc, .{ .parameter = null, .offset = offset }),
            .successor => |inner| try self.flattenLevel(inner, zero_set, offset + 1, out),
            .parameter => |name| try out.append(self.alloc, .{
                .parameter = name,
                .offset = offset,
            }),
            .max => |both| {
                try self.flattenLevel(both.lhs, zero_set, offset, out);
                try self.flattenLevel(both.rhs, zero_set, offset, out);
            },
            .imax => |both| {
                if (try self.levelIsZero(both.rhs, zero_set)) {
                    try out.append(self.alloc, .{ .parameter = null, .offset = offset });
                } else {
                    try self.flattenLevel(both.lhs, zero_set, offset, out);
                    try self.flattenLevel(both.rhs, zero_set, offset, out);
                }
            },
        }
    }

    fn atomsLessOrEqual(
        left: []const Atom,
        right: []const Atom,
        zero_set: []const *const Name,
    ) bool {
        // Minimum possible value of right (max of its atoms' minima).
        var right_minimum: u32 = 0;
        for (right) |atom| {
            const minimum = if (atom.parameter) |parameter|
                atom.offset + @intFromBool(!containsName(zero_set, parameter))
            else
                atom.offset;
            right_minimum = @max(right_minimum, minimum);
        }
        for (left) |atom| {
            if (atom.parameter) |parameter| {
                if (!containsName(zero_set, parameter)) {
                    // Unbounded in parameter: needs a dominating parameter-atom in right.
                    var dominated = false;
                    for (right) |other| {
                        if (other.parameter == parameter and other.offset >= atom.offset)
                            dominated = true;
                    }
                    if (!dominated) return false;
                    continue;
                }
            }
            if (atom.offset > right_minimum) return false;
        }
        return true;
    }

    // A level denotes a function from parameter assignments to
    // naturals. Decide equality by case split on which parameters are
    // zero (the only thing `imax` branches on): under a fixed zero
    // set, every level flattens to a max of atoms `parameter + offset`
    // and constants, and such max-affine functions compare atom by
    // atom (atomsLessOrEqual).
    fn levelsDefinitionallyEqual(self: *Checker, x: *const Level, y: *const Level) Error!bool {
        if (x == y) return true;
        try self.burn();
        var parameters: std.ArrayList(*const Name) = .empty;
        try self.collectLevelParameters(x, &parameters);
        try self.collectLevelParameters(y, &parameters);
        if (parameters.items.len > 12) return error.Unsupported;

        const subsets = @as(usize, 1) << @intCast(parameters.items.len);
        for (0..subsets) |mask| {
            var zero_set: std.ArrayList(*const Name) = .empty;
            for (parameters.items, 0..) |parameter, i| {
                if (mask & (@as(usize, 1) << @intCast(i)) != 0)
                    try zero_set.append(self.alloc, parameter);
            }
            var x_atoms: std.ArrayList(Atom) = .empty;
            var y_atoms: std.ArrayList(Atom) = .empty;
            try self.flattenLevel(x, zero_set.items, 0, &x_atoms);
            try self.flattenLevel(y, zero_set.items, 0, &y_atoms);
            if (!atomsLessOrEqual(x_atoms.items, y_atoms.items, zero_set.items)) return false;
            if (!atomsLessOrEqual(y_atoms.items, x_atoms.items, zero_set.items)) return false;
        }
        return true;
    }

    fn substituteLevel(
        self: *Checker,
        level: *const Level,
        parameters: []const *const Name,
        args: []const *const Level,
    ) Error!*const Level {
        try self.enter();
        defer self.leave();
        return switch (level.*) {
            .zero => level,
            .successor => |inner| try self.createLevel(.{
                .successor = try self.substituteLevel(inner, parameters, args),
            }),
            .max => |both| try self.createLevel(.{ .max = .{
                .lhs = try self.substituteLevel(both.lhs, parameters, args),
                .rhs = try self.substituteLevel(both.rhs, parameters, args),
            } }),
            .imax => |both| try self.createLevel(.{ .imax = .{
                .lhs = try self.substituteLevel(both.lhs, parameters, args),
                .rhs = try self.substituteLevel(both.rhs, parameters, args),
            } }),
            .parameter => |name| blk: {
                for (parameters, args) |parameter, arg| {
                    if (parameter == name) break :blk arg;
                }
                break :blk level;
            },
        };
    }

    fn substituteLevelsInExpression(
        self: *Checker,
        expression: *const ExpressionNode,
        parameters: []const *const Name,
        args: []const *const Level,
    ) Error!*const ExpressionNode {
        if (parameters.len == 0) return expression;
        try self.enter();
        defer self.leave();
        return switch (expression.*) {
            .bound_variable => expression,
            .sort => |level| try self.createExpression(.{
                .sort = try self.substituteLevel(level, parameters, args),
            }),
            .constant => |constant| blk: {
                const levels = try self.alloc.alloc(*const Level, constant.levels.len);
                for (constant.levels, levels) |level, *out| {
                    out.* = try self.substituteLevel(level, parameters, args);
                }
                break :blk try self.createExpression(.{ .constant = .{
                    .name = constant.name,
                    .levels = levels,
                } });
            },
            .application => |application| try self.createExpression(.{ .application = .{
                .function = try self.substituteLevelsInExpression(application.function, parameters, args),
                .argument = try self.substituteLevelsInExpression(application.argument, parameters, args),
            } }),
            .lambda => |binder| try self.createExpression(.{
                .lambda = try self.substituteLevelsInBinder(binder, parameters, args),
            }),
            .forall => |binder| try self.createExpression(.{
                .forall = try self.substituteLevelsInBinder(binder, parameters, args),
            }),
            .let => |let_expression| try self.createExpression(.{ .let = .{
                .name = let_expression.name,
                .type = try self.substituteLevelsInExpression(let_expression.type, parameters, args),
                .value = try self.substituteLevelsInExpression(let_expression.value, parameters, args),
                .body = try self.substituteLevelsInExpression(let_expression.body, parameters, args),
                .non_dependent = let_expression.non_dependent,
            } }),
            .projection, .natural_literal, .string_literal => return error.Unsupported,
        };
    }

    fn substituteLevelsInBinder(
        self: *Checker,
        binder: lean4export.Binder,
        parameters: []const *const Name,
        args: []const *const Level,
    ) Error!lean4export.Binder {
        return .{
            .name = binder.name,
            .type = try self.substituteLevelsInExpression(binder.type, parameters, args),
            .body = try self.substituteLevelsInExpression(binder.body, parameters, args),
            .binder_info = binder.binder_info,
        };
    }

    fn shift(
        self: *Checker,
        expression: *const ExpressionNode,
        delta: u32,
        cutoff: u32,
    ) Error!*const ExpressionNode {
        if (delta == 0) return expression;
        try self.enter();
        defer self.leave();
        return switch (expression.*) {
            .bound_variable => |index| if (index >= cutoff)
                try self.createExpression(.{ .bound_variable = index + delta })
            else
                expression,
            .sort, .constant => expression,
            .application => |application| try self.createExpression(.{ .application = .{
                .function = try self.shift(application.function, delta, cutoff),
                .argument = try self.shift(application.argument, delta, cutoff),
            } }),
            .lambda => |binder| try self.createExpression(.{
                .lambda = try self.shiftBinder(binder, delta, cutoff),
            }),
            .forall => |binder| try self.createExpression(.{
                .forall = try self.shiftBinder(binder, delta, cutoff),
            }),
            .let => |let_expression| try self.createExpression(.{ .let = .{
                .name = let_expression.name,
                .type = try self.shift(let_expression.type, delta, cutoff),
                .value = try self.shift(let_expression.value, delta, cutoff),
                .body = try self.shift(let_expression.body, delta, cutoff + 1),
                .non_dependent = let_expression.non_dependent,
            } }),
            .projection, .natural_literal, .string_literal => return error.Unsupported,
        };
    }

    fn shiftBinder(
        self: *Checker,
        binder: lean4export.Binder,
        delta: u32,
        cutoff: u32,
    ) Error!lean4export.Binder {
        return .{
            .name = binder.name,
            .type = try self.shift(binder.type, delta, cutoff),
            .body = try self.shift(binder.body, delta, cutoff + 1),
            .binder_info = binder.binder_info,
        };
    }

    // Replace bound variable `index` by `replacement` (shifted
    // decrement higher bvars. `replacement` is given in the context outside
    // the binder.
    fn substitute(
        self: *Checker,
        expression: *const ExpressionNode,
        index: u32,
        replacement: *const ExpressionNode,
    ) Error!*const ExpressionNode {
        try self.enter();
        defer self.leave();
        return switch (expression.*) {
            .bound_variable => |i| if (i == index)
                try self.shift(replacement, index, 0)
            else if (i > index)
                try self.createExpression(.{ .bound_variable = i - 1 })
            else
                expression,
            .sort, .constant => expression,
            .application => |application| try self.createExpression(.{ .application = .{
                .function = try self.substitute(application.function, index, replacement),
                .argument = try self.substitute(application.argument, index, replacement),
            } }),
            .lambda => |binder| try self.createExpression(.{
                .lambda = try self.substituteBinder(binder, index, replacement),
            }),
            .forall => |binder| try self.createExpression(.{
                .forall = try self.substituteBinder(binder, index, replacement),
            }),
            .let => |let_expression| try self.createExpression(.{ .let = .{
                .name = let_expression.name,
                .type = try self.substitute(let_expression.type, index, replacement),
                .value = try self.substitute(let_expression.value, index, replacement),
                .body = try self.substitute(let_expression.body, index + 1, replacement),
                .non_dependent = let_expression.non_dependent,
            } }),
            .projection, .natural_literal, .string_literal => return error.Unsupported,
        };
    }

    fn substituteBinder(
        self: *Checker,
        binder: lean4export.Binder,
        index: u32,
        replacement: *const ExpressionNode,
    ) Error!lean4export.Binder {
        return .{
            .name = binder.name,
            .type = try self.substitute(binder.type, index, replacement),
            .body = try self.substitute(binder.body, index + 1, replacement),
            .binder_info = binder.binder_info,
        };
    }

    fn weakHeadNormalForm(self: *Checker, expression: *const ExpressionNode) Error!*const ExpressionNode {
        try self.enter();
        defer self.leave();
        return switch (expression.*) {
            .application => |application| blk: {
                const function = try self.weakHeadNormalForm(application.function);
                if (function.* == .lambda) {
                    break :blk try self.weakHeadNormalForm(try self.substitute(function.lambda.body, 0, application.argument));
                }
                break :blk if (function == application.function)
                    expression
                else
                    try self.createExpression(.{ .application = .{ .function = function, .argument = application.argument } });
            },
            .let => |let_expression| if (!let_expression.non_dependent)
                try self.weakHeadNormalForm(try self.substitute(let_expression.body, 0, let_expression.value))
            else
                expression,
            .constant => |constant| blk: {
                const info = self.declarations.get(constant.name) orelse break :blk expression;
                if (info.kind != .definition) break :blk expression;
                const value = info.value orelse break :blk expression;
                if (constant.levels.len != info.level_parameters.len) break :blk expression;
                const instantiated = try self.substituteLevelsInExpression(
                    value,
                    info.level_parameters,
                    constant.levels,
                );
                break :blk try self.weakHeadNormalForm(instantiated);
            },
            else => expression,
        };
    }

    fn definitionallyEqual(self: *Checker, x: *const ExpressionNode, y: *const ExpressionNode) Error!bool {
        if (x == y) return true;
        try self.enter();
        defer self.leave();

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
        const shifted = try self.shift(other, 1, 0);
        const bound_variable_zero = try self.createExpression(.{ .bound_variable = 0 });
        const applied = try self.createExpression(.{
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
        if (!try self.levelsDefinitionallyEqual(sort.sort, &lean4export.zero_level)) return false;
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
            .sort => |level| try self.levelsDefinitionallyEqual(level, y.sort),
            .constant => |constant| blk: {
                if (constant.name != y.constant.name) break :blk false;
                if (constant.levels.len != y.constant.levels.len) break :blk false;
                for (constant.levels, y.constant.levels) |lx, ly| {
                    if (!try self.levelsDefinitionallyEqual(lx, ly)) break :blk false;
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

    fn infer(self: *Checker, expression: *const ExpressionNode) Error!*const ExpressionNode {
        try self.enter();
        defer self.leave();
        return switch (expression.*) {
            .bound_variable => |index| blk: {
                if (index >= self.context.items.len) return error.Invalid;
                const y_type = self.context.items[self.context.items.len - 1 - @as(usize, @intCast(index))];
                break :blk try self.shift(y_type, @intCast(index + 1), 0);
            },
            .sort => |level| try self.createExpression(.{
                .sort = try self.createLevel(.{ .successor = level }),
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
                break :blk try self.substituteLevelsInExpression(
                    info.type,
                    info.level_parameters,
                    constant.levels,
                );
            },
            .application => |application| blk: {
                const function_type = try self.weakHeadNormalForm(try self.infer(application.function));
                if (function_type.* != .forall) return error.Invalid;
                try self.check(application.argument, function_type.forall.type);
                break :blk try self.substitute(function_type.forall.body, 0, application.argument);
            },
            .lambda => |binder| blk: {
                try self.checkIsSort(binder.type);
                try self.context.append(self.alloc, binder.type);
                defer _ = self.context.pop();
                const body_type = try self.infer(binder.body);
                break :blk try self.createExpression(.{ .forall = .{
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
                break :blk try self.createExpression(.{ .sort = try self.createLevel(.{
                    .imax = .{ .lhs = domain_sort, .rhs = body_sort },
                }) });
            },
            .let => |let_expression| blk: {
                try self.checkIsSort(let_expression.type);
                try self.check(let_expression.value, let_expression.type);
                try self.context.append(self.alloc, let_expression.type);
                defer _ = self.context.pop();
                const body_type = try self.infer(let_expression.body);
                break :blk try self.substitute(body_type, 0, let_expression.value);
            },
            .projection, .natural_literal, .string_literal => return error.Unsupported,
        };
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
        try self.enter();
        defer self.leave();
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

    fn collectExpressionLevelParameters(
        self: *Checker,
        expression: *const ExpressionNode,
        visited: *std.AutoHashMap(*const ExpressionNode, void),
        out: *std.ArrayList(*const Name),
    ) Error!void {
        try self.enter();
        defer self.leave();
        if (visited.contains(expression)) return;
        try visited.put(expression, {});
        switch (expression.*) {
            .bound_variable => {},
            .sort => |level| try self.collectLevelParameters(level, out),
            .constant => |constant| {
                for (constant.levels) |level| {
                    try self.collectLevelParameters(level, out);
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
            if (!containsName(level_parameters, parameter)) return error.Invalid;
        }
    }

    pub fn checkEnvironment(self: *Checker) Error!void {
        for (self.environment.declarations) |declaration| {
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
            !try self.levelsDefinitionallyEqual(type_sort, &lean4export.zero_level))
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

fn containsName(names: []const *const Name, name: *const Name) bool {
    for (names) |n| {
        if (n == name) return true;
    }
    return false;
}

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

pub fn check(alloc: Allocator, environment: *const Environment) Error!void {
    var checker = Checker.init(alloc, environment);
    try checker.checkEnvironment();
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

test "self reference rejects, inductive declines" {
    try std.testing.expectError(error.Invalid, checkSource(meta_line ++
        \\{"in":1,"str":{"pre":0,"str":"parameter"}}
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

test "level equality: max commutes, imax collapses at zero" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const environment = try lean4export.parse(arena.allocator(), meta_line);
    var checker = Checker.init(arena.allocator(), &environment);

    const u_name: Name = .{ .string = .{
        .prefix = &lean4export.anonymous_name,
        .string = "u",
    } };
    const v_name: Name = .{ .string = .{
        .prefix = &lean4export.anonymous_name,
        .string = "v",
    } };
    const zero: Level = .zero;
    const one: Level = .{ .successor = &zero };
    const u: Level = .{ .parameter = &u_name };
    const v: Level = .{ .parameter = &v_name };
    const max_uv: Level = .{ .max = .{ .lhs = &u, .rhs = &v } };
    const max_vu: Level = .{ .max = .{ .lhs = &v, .rhs = &u } };
    try std.testing.expect(try checker.levelsDefinitionallyEqual(&max_uv, &max_vu));
    // imax u 0 = 0, imax u 1 = max u 1
    const imax_u0: Level = .{ .imax = .{ .lhs = &u, .rhs = &zero } };
    try std.testing.expect(try checker.levelsDefinitionallyEqual(&imax_u0, &zero));
    const imax_u1: Level = .{ .imax = .{ .lhs = &u, .rhs = &one } };
    const max_u1: Level = .{ .max = .{ .lhs = &u, .rhs = &one } };
    try std.testing.expect(try checker.levelsDefinitionallyEqual(&imax_u1, &max_u1));
    // max u 1 != succ u
    const succ_u: Level = .{ .successor = &u };
    try std.testing.expect(!try checker.levelsDefinitionallyEqual(&max_u1, &succ_u));
}

// Example tests for the checker's internals. Expressions are built
// directly as nodes; the Lean reading of each example is in the test
// name or a short comment.

fn testChecker(alloc: Allocator) !Checker {
    const environment = try alloc.create(Environment);
    environment.* = .{
        .names = &.{},
        .levels = &.{},
        .expressions = &.{},
        .declarations = &.{},
        .format_version = "",
        .lean_version = "",
    };
    return Checker.init(alloc, environment);
}

fn testName(alloc: Allocator, string: []const u8) !*const Name {
    const name = try alloc.create(Name);
    name.* = .{ .string = .{ .prefix = &lean4export.anonymous_name, .string = string } };
    return name;
}

fn testExpression(alloc: Allocator, expression: ExpressionNode) !*const ExpressionNode {
    const node = try alloc.create(ExpressionNode);
    node.* = expression;
    return node;
}

fn testLevel(alloc: Allocator, level: Level) !*const Level {
    const node = try alloc.create(Level);
    node.* = level;
    return node;
}

// Sort 0 is Prop, Sort 1 is Type 0.
fn testSort(alloc: Allocator, level: u32) !*const ExpressionNode {
    var current: *const Level = &lean4export.zero_level;
    for (0..level) |_| current = try testLevel(alloc, .{ .successor = current });
    return testExpression(alloc, .{ .sort = current });
}

fn testConstant(alloc: Allocator, name: *const Name) !*const ExpressionNode {
    return testExpression(alloc, .{ .constant = .{ .name = name, .levels = &.{} } });
}

fn testBinder(
    alloc: Allocator,
    name: *const Name,
    binder_type: *const ExpressionNode,
    body: *const ExpressionNode,
) lean4export.Binder {
    _ = alloc;
    return .{ .name = name, .type = binder_type, .body = body, .binder_info = .default };
}

test "level equality: max absorbs successor, parameters are not constants" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var checker = try testChecker(alloc);

    const u_name = try testName(alloc, "u");
    const zero: *const Level = &lean4export.zero_level;
    const one = try testLevel(alloc, .{ .successor = zero });
    const u = try testLevel(alloc, .{ .parameter = u_name });
    const successor_u = try testLevel(alloc, .{ .successor = u });
    // max u (u + 1) = u + 1, but u != u + 1 and max u 1 != 1.
    const max_u_successor_u = try testLevel(alloc, .{ .max = .{ .lhs = u, .rhs = successor_u } });
    try std.testing.expect(try checker.levelsDefinitionallyEqual(max_u_successor_u, successor_u));
    try std.testing.expect(!try checker.levelsDefinitionallyEqual(u, successor_u));
    const max_u_one = try testLevel(alloc, .{ .max = .{ .lhs = u, .rhs = one } });
    try std.testing.expect(!try checker.levelsDefinitionallyEqual(max_u_one, one));
    // imax 0 u = u, but imax 1 u != max 1 u: at u = 0 the imax
    // collapses to 0 while the max stays 1.
    const imax_zero_u = try testLevel(alloc, .{ .imax = .{ .lhs = zero, .rhs = u } });
    try std.testing.expect(try checker.levelsDefinitionallyEqual(imax_zero_u, u));
    const imax_one_u = try testLevel(alloc, .{ .imax = .{ .lhs = one, .rhs = u } });
    const max_one_u = try testLevel(alloc, .{ .max = .{ .lhs = one, .rhs = u } });
    try std.testing.expect(!try checker.levelsDefinitionallyEqual(imax_one_u, max_one_u));
}

test "substituteLevel instantiates universe parameters" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var checker = try testChecker(alloc);

    // Sort.{u} at u := 1 is Sort 1; an unlisted parameter stays.
    const u_name = try testName(alloc, "u");
    const v_name = try testName(alloc, "v");
    const u = try testLevel(alloc, .{ .parameter = u_name });
    const v = try testLevel(alloc, .{ .parameter = v_name });
    const one = try testLevel(alloc, .{ .successor = &lean4export.zero_level });
    const max_u_v = try testLevel(alloc, .{ .max = .{ .lhs = u, .rhs = v } });
    const substituted = try checker.substituteLevel(max_u_v, &.{u_name}, &.{one});
    const expected = try testLevel(alloc, .{ .max = .{ .lhs = one, .rhs = v } });
    try std.testing.expect(try checker.levelsDefinitionallyEqual(substituted, expected));
}

test "shift leaves bound variables below the cutoff alone" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var checker = try testChecker(alloc);

    // Under one binder, #0 is the binder's variable and #1 is free:
    // shifting by 1 turns (fun x => #0 #1) into (fun x => #0 #2).
    const x_name = try testName(alloc, "x");
    const prop = try testSort(alloc, 0);
    const bound_zero = try testExpression(alloc, .{ .bound_variable = 0 });
    const bound_one = try testExpression(alloc, .{ .bound_variable = 1 });
    const applied = try testExpression(alloc, .{
        .application = .{ .function = bound_zero, .argument = bound_one },
    });
    const lambda = try testExpression(alloc, .{
        .lambda = testBinder(alloc, x_name, prop, applied),
    });
    const shifted = try checker.shift(lambda, 1, 0);
    try std.testing.expectEqual(@as(u64, 0), shifted.lambda.body.application.function.bound_variable);
    try std.testing.expectEqual(@as(u64, 2), shifted.lambda.body.application.argument.bound_variable);
}

test "substitute does not capture free variables under a binder" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var checker = try testChecker(alloc);

    // Substituting #0 (a free variable) for x in (fun y => x) must
    // shift it past y: the result is (fun y => #1), not (fun y => #0)
    // which would mean (fun y => y).
    const y_name = try testName(alloc, "y");
    const prop = try testSort(alloc, 0);
    const bound_one = try testExpression(alloc, .{ .bound_variable = 1 });
    const lambda = try testExpression(alloc, .{
        .lambda = testBinder(alloc, y_name, prop, bound_one),
    });
    const bound_zero = try testExpression(alloc, .{ .bound_variable = 0 });
    const substituted = try checker.substitute(lambda, 0, bound_zero);
    try std.testing.expectEqual(@as(u64, 1), substituted.lambda.body.bound_variable);

    // Variables above the substituted index move down by one.
    const bound_two = try testExpression(alloc, .{ .bound_variable = 2 });
    const decremented = try checker.substitute(bound_two, 0, bound_zero);
    try std.testing.expectEqual(@as(u64, 1), decremented.bound_variable);
}

test "weakHeadNormalForm: beta and zeta reduce, non-dependent let stays" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var checker = try testChecker(alloc);

    const x_name = try testName(alloc, "x");
    const a_name = try testName(alloc, "a");
    const prop = try testSort(alloc, 0);
    const bound_zero = try testExpression(alloc, .{ .bound_variable = 0 });
    const identity = try testExpression(alloc, .{
        .lambda = testBinder(alloc, x_name, prop, bound_zero),
    });
    const a = try testConstant(alloc, a_name);
    // (fun x => x) a reduces to a.
    const applied = try testExpression(alloc, .{
        .application = .{ .function = identity, .argument = a },
    });
    try std.testing.expectEqual(a, try checker.weakHeadNormalForm(applied));

    // let x : Prop := a; x reduces to a (zeta).
    const let_expression = try testExpression(alloc, .{ .let = .{
        .name = x_name,
        .type = prop,
        .value = a,
        .body = bound_zero,
        .non_dependent = false,
    } });
    try std.testing.expectEqual(a, try checker.weakHeadNormalForm(let_expression));

    // A non-dependent let is not unfolded at the head.
    const non_dependent_let = try testExpression(alloc, .{ .let = .{
        .name = x_name,
        .type = prop,
        .value = a,
        .body = bound_zero,
        .non_dependent = true,
    } });
    try std.testing.expectEqual(non_dependent_let, try checker.weakHeadNormalForm(non_dependent_let));
}

test "weakHeadNormalForm: delta unfolds definitions, not axioms or theorems" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var checker = try testChecker(alloc);

    // def answer : Prop := Prop unfolds; axiom/theorem do not.
    const prop = try testSort(alloc, 0);
    const cases = [_]struct { name: []const u8, kind: lean4export.DeclarationKind, unfolds: bool }{
        .{ .name = "answer", .kind = .definition, .unfolds = true },
        .{ .name = "assumed", .kind = .axiom, .unfolds = false },
        .{ .name = "proved", .kind = .theorem, .unfolds = false },
        .{ .name = "hidden", .kind = .@"opaque", .unfolds = false },
    };
    for (cases) |case| {
        const name = try testName(alloc, case.name);
        try checker.declarations.put(name, .{
            .kind = case.kind,
            .level_parameters = &.{},
            .type = prop,
            .value = prop,
            .is_unsafe = false,
        });
        const constant = try testConstant(alloc, name);
        const normal_form = try checker.weakHeadNormalForm(constant);
        try std.testing.expectEqual(case.unfolds, normal_form == prop);
    }
}

test "definitionallyEqual: eta for functions" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var checker = try testChecker(alloc);

    // f and (fun x => f x) are definitionally equal.
    const f_name = try testName(alloc, "f");
    const x_name = try testName(alloc, "x");
    const prop = try testSort(alloc, 0);
    const f = try testConstant(alloc, f_name);
    const bound_zero = try testExpression(alloc, .{ .bound_variable = 0 });
    const f_applied = try testExpression(alloc, .{
        .application = .{ .function = f, .argument = bound_zero },
    });
    const eta_expanded = try testExpression(alloc, .{
        .lambda = testBinder(alloc, x_name, prop, f_applied),
    });
    try std.testing.expect(try checker.definitionallyEqual(f, eta_expanded));
    try std.testing.expect(try checker.definitionallyEqual(eta_expanded, f));
}

test "definitionallyEqual: proof irrelevance only inside Prop" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var checker = try testChecker(alloc);

    // axiom p : Prop; axiom h1 : p; axiom h2 : p  -- h1 and h2 are
    // definitionally equal. Two elements of a Type are not.
    const prop = try testSort(alloc, 0);
    const type_zero = try testSort(alloc, 1);
    const p_name = try testName(alloc, "p");
    const p = try testConstant(alloc, p_name);
    try checker.declarations.put(p_name, .{
        .kind = .axiom,
        .level_parameters = &.{},
        .type = prop,
        .value = null,
        .is_unsafe = false,
    });
    var proofs: [2]*const ExpressionNode = undefined;
    var elements: [2]*const ExpressionNode = undefined;
    for ([_][]const u8{ "h1", "h2" }, 0..) |name_string, i| {
        const name = try testName(alloc, name_string);
        try checker.declarations.put(name, .{
            .kind = .axiom,
            .level_parameters = &.{},
            .type = p,
            .value = null,
            .is_unsafe = false,
        });
        proofs[i] = try testConstant(alloc, name);
    }
    for ([_][]const u8{ "a", "b" }, 0..) |name_string, i| {
        const name = try testName(alloc, name_string);
        try checker.declarations.put(name, .{
            .kind = .axiom,
            .level_parameters = &.{},
            .type = type_zero,
            .value = null,
            .is_unsafe = false,
        });
        elements[i] = try testConstant(alloc, name);
    }
    try std.testing.expect(try checker.definitionallyEqual(proofs[0], proofs[1]));
    try std.testing.expect(!try checker.definitionallyEqual(elements[0], elements[1]));
}

test "infer: pi into a proposition is a proposition, Sort u lives in Sort (u+1)" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var checker = try testChecker(alloc);

    // axiom p : Prop. (h : p) -> p : Prop, and Prop : Type 0.
    const prop = try testSort(alloc, 0);
    const p_name = try testName(alloc, "p");
    const h_name = try testName(alloc, "h");
    const p = try testConstant(alloc, p_name);
    try checker.declarations.put(p_name, .{
        .kind = .axiom,
        .level_parameters = &.{},
        .type = prop,
        .value = null,
        .is_unsafe = false,
    });
    const pi = try testExpression(alloc, .{
        .forall = testBinder(alloc, h_name, p, p),
    });
    const pi_type = try checker.infer(pi);
    try std.testing.expect(try checker.definitionallyEqual(pi_type, prop));

    const type_zero = try testSort(alloc, 1);
    const prop_type = try checker.infer(prop);
    try std.testing.expect(try checker.definitionallyEqual(prop_type, type_zero));
}

test "infer: constant instantiates universe levels, wrong arity rejects" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var checker = try testChecker(alloc);

    // axiom id.{u} : Sort u -> Sort u. id.{1} : Type 0 -> Type 0.
    const u_name = try testName(alloc, "u");
    const x_name = try testName(alloc, "x");
    const u = try testLevel(alloc, .{ .parameter = u_name });
    const sort_u = try testExpression(alloc, .{ .sort = u });
    const id_type = try testExpression(alloc, .{
        .forall = testBinder(alloc, x_name, sort_u, sort_u),
    });
    const id_name = try testName(alloc, "id");
    try checker.declarations.put(id_name, .{
        .kind = .axiom,
        .level_parameters = &.{u_name},
        .type = id_type,
        .value = null,
        .is_unsafe = false,
    });
    const one = try testLevel(alloc, .{ .successor = &lean4export.zero_level });
    const levels = try alloc.alloc(*const Level, 1);
    levels[0] = one;
    const id_at_one = try testExpression(alloc, .{
        .constant = .{ .name = id_name, .levels = levels },
    });
    const type_zero = try testSort(alloc, 1);
    const expected = try testExpression(alloc, .{
        .forall = testBinder(alloc, x_name, type_zero, type_zero),
    });
    try std.testing.expect(try checker.definitionallyEqual(try checker.infer(id_at_one), expected));

    const id_without_levels = try testConstant(alloc, id_name);
    try std.testing.expectError(error.Invalid, checker.infer(id_without_levels));
}

test "checkSupported declines projections even under a binder" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var checker = try testChecker(alloc);

    const x_name = try testName(alloc, "x");
    const structure_name = try testName(alloc, "Point");
    const prop = try testSort(alloc, 0);
    const bound_zero = try testExpression(alloc, .{ .bound_variable = 0 });
    const projection = try testExpression(alloc, .{ .projection = .{
        .type_name = structure_name,
        .index = 0,
        .structure = bound_zero,
    } });
    const lambda = try testExpression(alloc, .{
        .lambda = testBinder(alloc, x_name, prop, projection),
    });
    var visited: std.AutoHashMap(*const ExpressionNode, void) = .init(alloc);
    try std.testing.expectError(error.Unsupported, checker.checkSupported(lambda, &visited));
}

test "nameIs matches dotted names component by component" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    // Lean.ofReduceBool, as used for the native_decide decline.
    const lean_name = try testName(alloc, "Lean");
    const full = try alloc.create(Name);
    full.* = .{ .string = .{ .prefix = lean_name, .string = "ofReduceBool" } };
    try std.testing.expect(nameIs(full, &.{ "Lean", "ofReduceBool" }));
    try std.testing.expect(!nameIs(full, &.{"ofReduceBool"}));
    try std.testing.expect(!nameIs(full, &.{ "Lean", "trustCompiler" }));
}
