//! Pure term operations: shifting and substitution over de Bruijn
//! indices, and universe-level substitution into expressions.
//! No environment is consulted; delta unfolding and definitional
//! equality live in the checker, which owns the declarations.

const std = @import("std");
const Environment = @import("environment.zig");
const Budget = @import("budget.zig");
const Levels = @import("levels.zig");

pub const Error = error{
    /// The term contains a projection or a Nat/String literal,
    /// which term operations do not rewrite.
    Unsupported,
    OutOfBudget,
    OutOfMemory,
};

alloc: std.mem.Allocator,
budget: *Budget,
levels: Levels,

const Terms = @This();

pub fn create(
    self: *Terms,
    expression: Environment.ExpressionNode,
) std.mem.Allocator.Error!*const Environment.ExpressionNode {
    const node = try self.alloc.create(Environment.ExpressionNode);
    node.* = expression;
    return node;
}

// Replace bound variable `index` by `replacement` (shifted
// decrement higher bvars. `replacement` is given in the context outside
// the binder.
pub fn substitute(
    self: *Terms,
    expression: *const Environment.ExpressionNode,
    index: u32,
    replacement: *const Environment.ExpressionNode,
) Error!*const Environment.ExpressionNode {
    try self.budget.enter();
    defer self.budget.leave();
    return switch (expression.*) {
        .bound_variable => |i| if (i == index)
            try self.shift(replacement, index, 0)
        else if (i > index)
            try self.create(.{ .bound_variable = i - 1 })
        else
            expression,
        .sort, .constant => expression,
        .application => |application| try self.create(.{ .application = .{
            .function = try self.substitute(application.function, index, replacement),
            .argument = try self.substitute(application.argument, index, replacement),
        } }),
        .lambda => |binder| try self.create(.{
            .lambda = try self.substituteBinder(binder, index, replacement),
        }),
        .forall => |binder| try self.create(.{
            .forall = try self.substituteBinder(binder, index, replacement),
        }),
        .let => |let_expression| try self.create(.{ .let = .{
            .name = let_expression.name,
            .type = try self.substitute(let_expression.type, index, replacement),
            .value = try self.substitute(let_expression.value, index, replacement),
            .body = try self.substitute(let_expression.body, index + 1, replacement),
            .non_dependent = let_expression.non_dependent,
        } }),
        .projection, .natural_literal, .string_literal => return error.Unsupported,
    };
}

test substitute {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var budget: Budget = .{};
    var terms: Terms = .{
        .alloc = arena.allocator(),
        .budget = &budget,
        .levels = .{ .alloc = arena.allocator(), .budget = &budget },
    };
    // Substituting #0 (a free variable) for x in (fun y => x) must
    // shift it past y: the result is (fun y => #1), not (fun y => #0)
    // which would mean (fun y => y).
    const y_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "y" } };
    const prop: Environment.ExpressionNode = .{ .sort = &Environment.zero_level };
    const bound_one: Environment.ExpressionNode = .{ .bound_variable = 1 };
    const lambda: Environment.ExpressionNode = .{ .lambda = .{
        .argument_name = &y_name,
        .argument_type = &prop,
        .body = &bound_one,
    } };
    const bound_zero: Environment.ExpressionNode = .{ .bound_variable = 0 };
    const substituted = try terms.substitute(&lambda, 0, &bound_zero);
    try std.testing.expectEqual(1, substituted.lambda.body.bound_variable);
}

test "substitute moves variables above the index down by one" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var budget: Budget = .{};
    var terms: Terms = .{
        .alloc = arena.allocator(),
        .budget = &budget,
        .levels = .{ .alloc = arena.allocator(), .budget = &budget },
    };
    const bound_two: Environment.ExpressionNode = .{ .bound_variable = 2 };
    const bound_zero: Environment.ExpressionNode = .{ .bound_variable = 0 };
    const substituted = try terms.substitute(&bound_two, 0, &bound_zero);
    try std.testing.expectEqual(1, substituted.bound_variable);
}

/// Replace bound variables `0 .. replacements.len` at once:
/// `replacements[i]` replaces bound variable `i` and is given in
/// the context the result lives in, which may have a different
/// number of binders than the expression's context. Every free
/// bound variable of the expression must be covered; one beyond
/// the replacements declines instead of guessing its target.
pub fn substituteMany(
    self: *Terms,
    expression: *const Environment.ExpressionNode,
    replacements: []const *const Environment.ExpressionNode,
) Error!*const Environment.ExpressionNode {
    return self.substituteManyUnder(expression, replacements, 0);
}

fn substituteManyUnder(
    self: *Terms,
    expression: *const Environment.ExpressionNode,
    replacements: []const *const Environment.ExpressionNode,
    depth: u32,
) Error!*const Environment.ExpressionNode {
    try self.budget.enter();
    defer self.budget.leave();
    return switch (expression.*) {
        .bound_variable => |index| blk: {
            if (index < depth) break :blk expression;
            const outer = index - depth;
            if (outer >= replacements.len) return error.Unsupported;
            break :blk try self.shift(replacements[@intCast(outer)], depth, 0);
        },
        .sort, .constant => expression,
        .application => |application| try self.create(.{ .application = .{
            .function = try self.substituteManyUnder(application.function, replacements, depth),
            .argument = try self.substituteManyUnder(application.argument, replacements, depth),
        } }),
        .lambda => |binder| try self.create(.{
            .lambda = try self.substituteManyInBinder(binder, replacements, depth),
        }),
        .forall => |binder| try self.create(.{
            .forall = try self.substituteManyInBinder(binder, replacements, depth),
        }),
        .let => |let_expression| try self.create(.{ .let = .{
            .name = let_expression.name,
            .type = try self.substituteManyUnder(let_expression.type, replacements, depth),
            .value = try self.substituteManyUnder(let_expression.value, replacements, depth),
            .body = try self.substituteManyUnder(let_expression.body, replacements, depth + 1),
            .non_dependent = let_expression.non_dependent,
        } }),
        .projection, .natural_literal, .string_literal => return error.Unsupported,
    };
}

fn substituteManyInBinder(
    self: *Terms,
    binder: Environment.Binder,
    replacements: []const *const Environment.ExpressionNode,
    depth: u32,
) Error!Environment.Binder {
    return .{
        .argument_name = binder.argument_name,
        .argument_type = try self.substituteManyUnder(binder.argument_type, replacements, depth),
        .body = try self.substituteManyUnder(binder.body, replacements, depth + 1),
        .info = binder.info,
    };
}

test substituteMany {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var budget: Budget = .{};
    var terms: Terms = .{
        .alloc = arena.allocator(),
        .budget = &budget,
        .levels = .{ .alloc = arena.allocator(), .budget = &budget },
    };
    // In a context of two binders, #1 applied to #0. Moving it
    // under three binders where those variables are #2 and #0
    // gives #2 applied to #0.
    const bound_zero: Environment.ExpressionNode = .{ .bound_variable = 0 };
    const bound_one: Environment.ExpressionNode = .{ .bound_variable = 1 };
    const bound_two: Environment.ExpressionNode = .{ .bound_variable = 2 };
    const applied: Environment.ExpressionNode = .{
        .application = .{ .function = &bound_one, .argument = &bound_zero },
    };
    const moved = try terms.substituteMany(&applied, &.{ &bound_zero, &bound_two });
    try std.testing.expectEqual(2, moved.application.function.bound_variable);
    try std.testing.expectEqual(0, moved.application.argument.bound_variable);
}

test "substituteMany shifts replacements under binders" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var budget: Budget = .{};
    var terms: Terms = .{
        .alloc = arena.allocator(),
        .budget = &budget,
        .levels = .{ .alloc = arena.allocator(), .budget = &budget },
    };
    // (fun y => #1) with #0 replaced by the free variable #0 of
    // the target context: the replacement must shift past y,
    // giving (fun y => #1), not (fun y => #0).
    const y_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "y" } };
    const prop: Environment.ExpressionNode = .{ .sort = &Environment.zero_level };
    const bound_zero: Environment.ExpressionNode = .{ .bound_variable = 0 };
    const bound_one: Environment.ExpressionNode = .{ .bound_variable = 1 };
    const lambda: Environment.ExpressionNode = .{ .lambda = .{
        .argument_name = &y_name,
        .argument_type = &prop,
        .body = &bound_one,
    } };
    const substituted = try terms.substituteMany(&lambda, &.{&bound_zero});
    try std.testing.expectEqual(1, substituted.lambda.body.bound_variable);
}

test "substituteMany declines a variable it does not cover" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var budget: Budget = .{};
    var terms: Terms = .{
        .alloc = arena.allocator(),
        .budget = &budget,
        .levels = .{ .alloc = arena.allocator(), .budget = &budget },
    };
    const bound_one: Environment.ExpressionNode = .{ .bound_variable = 1 };
    try std.testing.expectError(
        error.Unsupported,
        terms.substituteMany(&bound_one, &.{}),
    );
}

fn substituteBinder(
    self: *Terms,
    binder: Environment.Binder,
    index: u32,
    replacement: *const Environment.ExpressionNode,
) Error!Environment.Binder {
    return .{
        .argument_name = binder.argument_name,
        .argument_type = try self.substitute(binder.argument_type, index, replacement),
        .body = try self.substitute(binder.body, index + 1, replacement),
        .info = binder.info,
    };
}

pub fn shift(
    self: *Terms,
    expression: *const Environment.ExpressionNode,
    delta: u32,
    cutoff: u32,
) Error!*const Environment.ExpressionNode {
    if (delta == 0) return expression;
    try self.budget.enter();
    defer self.budget.leave();
    return switch (expression.*) {
        .bound_variable => |index| if (index >= cutoff)
            try self.create(.{ .bound_variable = index + delta })
        else
            expression,
        .sort, .constant => expression,
        .application => |application| try self.create(.{ .application = .{
            .function = try self.shift(application.function, delta, cutoff),
            .argument = try self.shift(application.argument, delta, cutoff),
        } }),
        .lambda => |binder| try self.create(.{
            .lambda = try self.shiftBinder(binder, delta, cutoff),
        }),
        .forall => |binder| try self.create(.{
            .forall = try self.shiftBinder(binder, delta, cutoff),
        }),
        .let => |let_expression| try self.create(.{ .let = .{
            .name = let_expression.name,
            .type = try self.shift(let_expression.type, delta, cutoff),
            .value = try self.shift(let_expression.value, delta, cutoff),
            .body = try self.shift(let_expression.body, delta, cutoff + 1),
            .non_dependent = let_expression.non_dependent,
        } }),
        .projection, .natural_literal, .string_literal => return error.Unsupported,
    };
}

test shift {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var budget: Budget = .{};
    var terms: Terms = .{
        .alloc = arena.allocator(),
        .budget = &budget,
        .levels = .{ .alloc = arena.allocator(), .budget = &budget },
    };
    // Under one binder, #0 is the binder's variable and #1 is
    // free: shifting (fun x => #0 #1) by 1 gives (fun x => #0 #2).
    const x_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "x" } };
    const prop: Environment.ExpressionNode = .{ .sort = &Environment.zero_level };
    const bound_zero: Environment.ExpressionNode = .{ .bound_variable = 0 };
    const bound_one: Environment.ExpressionNode = .{ .bound_variable = 1 };
    const applied: Environment.ExpressionNode = .{
        .application = .{ .function = &bound_zero, .argument = &bound_one },
    };
    const lambda: Environment.ExpressionNode = .{ .lambda = .{
        .argument_name = &x_name,
        .argument_type = &prop,
        .body = &applied,
    } };
    const shifted = try terms.shift(&lambda, 1, 0);
    try std.testing.expectEqual(0, shifted.lambda.body.application.function.bound_variable);
    try std.testing.expectEqual(2, shifted.lambda.body.application.argument.bound_variable);
}

fn shiftBinder(
    self: *Terms,
    binder: Environment.Binder,
    delta: u32,
    cutoff: u32,
) Error!Environment.Binder {
    return .{
        .argument_name = binder.argument_name,
        .argument_type = try self.shift(binder.argument_type, delta, cutoff),
        .body = try self.shift(binder.body, delta, cutoff + 1),
        .info = binder.info,
    };
}

pub fn substituteLevels(
    self: *Terms,
    expression: *const Environment.ExpressionNode,
    parameters: []const *const Environment.Name,
    args: []const *const Environment.Level,
) Error!*const Environment.ExpressionNode {
    if (parameters.len == 0) return expression;
    try self.budget.enter();
    defer self.budget.leave();
    return switch (expression.*) {
        .bound_variable => expression,
        .sort => |level| try self.create(.{
            .sort = try self.levels.substitute(level, parameters, args),
        }),
        .constant => |constant| blk: {
            const levels = try self.alloc.alloc(*const Environment.Level, constant.levels.len);
            for (constant.levels, levels) |level, *out| {
                out.* = try self.levels.substitute(level, parameters, args);
            }
            break :blk try self.create(.{ .constant = .{
                .name = constant.name,
                .levels = levels,
            } });
        },
        .application => |application| try self.create(.{ .application = .{
            .function = try self.substituteLevels(application.function, parameters, args),
            .argument = try self.substituteLevels(application.argument, parameters, args),
        } }),
        .lambda => |binder| try self.create(.{
            .lambda = try self.substituteLevelsInBinder(binder, parameters, args),
        }),
        .forall => |binder| try self.create(.{
            .forall = try self.substituteLevelsInBinder(binder, parameters, args),
        }),
        .let => |let_expression| try self.create(.{ .let = .{
            .name = let_expression.name,
            .type = try self.substituteLevels(let_expression.type, parameters, args),
            .value = try self.substituteLevels(let_expression.value, parameters, args),
            .body = try self.substituteLevels(let_expression.body, parameters, args),
            .non_dependent = let_expression.non_dependent,
        } }),
        .projection, .natural_literal, .string_literal => return error.Unsupported,
    };
}

fn substituteLevelsInBinder(
    self: *Terms,
    binder: Environment.Binder,
    parameters: []const *const Environment.Name,
    args: []const *const Environment.Level,
) Error!Environment.Binder {
    return .{
        .argument_name = binder.argument_name,
        .argument_type = try self.substituteLevels(binder.argument_type, parameters, args),
        .body = try self.substituteLevels(binder.body, parameters, args),
        .info = binder.info,
    };
}
