//! Universe level operations: the equality decision procedure and
//! parameter substitution. Pure apart from allocation and the shared
//! Budget; no environment is consulted.

const std = @import("std");
const Environment = @import("environment.zig");
const Budget = @import("budget.zig");

pub const Error = error{
    /// Too many universe parameters for the case-split decision
    /// procedure; the equality is declined, not decided.
    Unsupported,
    OutOfBudget,
    OutOfMemory,
};

alloc: std.mem.Allocator,
budget: *Budget,

const Levels = @This();

pub fn create(
    self: *Levels,
    level: Environment.Level,
) std.mem.Allocator.Error!*const Environment.Level {
    const node = try self.alloc.create(Environment.Level);
    node.* = level;
    return node;
}

// A level denotes a function from parameter assignments to
// naturals. Decide equality by case split on which parameters are
// zero (the only thing `imax` branches on): under a fixed zero
// set, every level flattens to a max of atoms `parameter + offset`
// and constants, and such max-affine functions compare atom by
// atom (atomsLessOrEqual).
pub fn definitionallyEqual(
    self: *Levels,
    x: *const Environment.Level,
    y: *const Environment.Level,
) Error!bool {
    if (x == y) return true;
    try self.budget.burn();
    var parameters: std.ArrayList(*const Environment.Name) = .empty;
    try self.collectParameters(x, &parameters);
    try self.collectParameters(y, &parameters);
    if (parameters.items.len > 12) return error.Unsupported;

    const subsets = @as(usize, 1) << @intCast(parameters.items.len);
    for (0..subsets) |mask| {
        var zero_set: std.ArrayList(*const Environment.Name) = .empty;
        for (parameters.items, 0..) |parameter, i| {
            if (mask & (@as(usize, 1) << @intCast(i)) != 0)
                try zero_set.append(self.alloc, parameter);
        }
        var x_atoms: std.ArrayList(Atom) = .empty;
        var y_atoms: std.ArrayList(Atom) = .empty;
        try self.flatten(x, zero_set.items, 0, &x_atoms);
        try self.flatten(y, zero_set.items, 0, &y_atoms);
        if (!atomsLessOrEqual(x_atoms.items, y_atoms.items, zero_set.items)) return false;
        if (!atomsLessOrEqual(y_atoms.items, x_atoms.items, zero_set.items)) return false;
    }
    return true;
}

/// Whether `x <= y` for every assignment of the parameters, by
/// the same case split as `definitionallyEqual`.
pub fn lessOrEqual(
    self: *Levels,
    x: *const Environment.Level,
    y: *const Environment.Level,
) Error!bool {
    if (x == y) return true;
    try self.budget.burn();
    var parameters: std.ArrayList(*const Environment.Name) = .empty;
    try self.collectParameters(x, &parameters);
    try self.collectParameters(y, &parameters);
    if (parameters.items.len > 12) return error.Unsupported;

    const subsets = @as(usize, 1) << @intCast(parameters.items.len);
    for (0..subsets) |mask| {
        var zero_set: std.ArrayList(*const Environment.Name) = .empty;
        for (parameters.items, 0..) |parameter, i| {
            if (mask & (@as(usize, 1) << @intCast(i)) != 0)
                try zero_set.append(self.alloc, parameter);
        }
        var x_atoms: std.ArrayList(Atom) = .empty;
        var y_atoms: std.ArrayList(Atom) = .empty;
        try self.flatten(x, zero_set.items, 0, &x_atoms);
        try self.flatten(y, zero_set.items, 0, &y_atoms);
        if (!atomsLessOrEqual(x_atoms.items, y_atoms.items, zero_set.items)) return false;
    }
    return true;
}

test lessOrEqual {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var budget: Budget = .{};
    var levels: Levels = .{ .alloc = arena.allocator(), .budget = &budget };
    const u_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "u" } };
    const u: Environment.Level = .{ .parameter = &u_name };
    const zero: Environment.Level = .zero;
    const one: Environment.Level = .{ .successor = &zero };
    const successor_u: Environment.Level = .{ .successor = &u };
    // u <= u + 1 and 0 <= u, but 1 <= u fails at u = 0.
    try std.testing.expect(try levels.lessOrEqual(&u, &successor_u));
    try std.testing.expect(try levels.lessOrEqual(&zero, &u));
    try std.testing.expect(!try levels.lessOrEqual(&one, &u));
}

test "lessOrEqual: imax u 1 is max u 1, so it is not below u" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var budget: Budget = .{};
    var levels: Levels = .{ .alloc = arena.allocator(), .budget = &budget };
    const u_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "u" } };
    const u: Environment.Level = .{ .parameter = &u_name };
    const zero: Environment.Level = .zero;
    const one: Environment.Level = .{ .successor = &zero };
    const imax_u_one: Environment.Level = .{ .imax = .{ .lhs = &u, .rhs = &one } };
    try std.testing.expect(try levels.lessOrEqual(&one, &imax_u_one));
    try std.testing.expect(!try levels.lessOrEqual(&imax_u_one, &u));
}

test definitionallyEqual {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var budget: Budget = .{};
    var levels: Levels = .{ .alloc = arena.allocator(), .budget = &budget };
    const u_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "u" } };
    const u: Environment.Level = .{ .parameter = &u_name };
    const zero: Environment.Level = .zero;
    const one: Environment.Level = .{ .successor = &zero };
    // imax u 0 = 0 and imax u 1 = max u 1: imax collapses when
    // its second argument is zero.
    const imax_u_zero: Environment.Level = .{ .imax = .{ .lhs = &u, .rhs = &zero } };
    try std.testing.expect(try levels.definitionallyEqual(&imax_u_zero, &zero));
    const imax_u_one: Environment.Level = .{ .imax = .{ .lhs = &u, .rhs = &one } };
    const max_u_one: Environment.Level = .{ .max = .{ .lhs = &u, .rhs = &one } };
    try std.testing.expect(try levels.definitionallyEqual(&imax_u_one, &max_u_one));
}

test "max commutes" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var budget: Budget = .{};
    var levels: Levels = .{ .alloc = arena.allocator(), .budget = &budget };
    const u_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "u" } };
    const u: Environment.Level = .{ .parameter = &u_name };
    const v_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "v" } };
    const v: Environment.Level = .{ .parameter = &v_name };
    const max_u_v: Environment.Level = .{ .max = .{ .lhs = &u, .rhs = &v } };
    const max_v_u: Environment.Level = .{ .max = .{ .lhs = &v, .rhs = &u } };
    try std.testing.expect(try levels.definitionallyEqual(&max_u_v, &max_v_u));
}

test "max u 1 is not u + 1" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var budget: Budget = .{};
    var levels: Levels = .{ .alloc = arena.allocator(), .budget = &budget };
    const u_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "u" } };
    const u: Environment.Level = .{ .parameter = &u_name };
    const zero: Environment.Level = .zero;
    const one: Environment.Level = .{ .successor = &zero };
    const max_u_one: Environment.Level = .{ .max = .{ .lhs = &u, .rhs = &one } };
    const successor_u: Environment.Level = .{ .successor = &u };
    try std.testing.expect(!try levels.definitionallyEqual(&max_u_one, &successor_u));
}

test "max absorbs a successor: max u (u + 1) = u + 1" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var budget: Budget = .{};
    var levels: Levels = .{ .alloc = arena.allocator(), .budget = &budget };
    const u_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "u" } };
    const u: Environment.Level = .{ .parameter = &u_name };
    const successor_u: Environment.Level = .{ .successor = &u };
    const max_u_successor_u: Environment.Level = .{ .max = .{ .lhs = &u, .rhs = &successor_u } };
    try std.testing.expect(try levels.definitionallyEqual(&max_u_successor_u, &successor_u));
}

test "a parameter is not its successor: u is not u + 1" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var budget: Budget = .{};
    var levels: Levels = .{ .alloc = arena.allocator(), .budget = &budget };
    const u_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "u" } };
    const u: Environment.Level = .{ .parameter = &u_name };
    const successor_u: Environment.Level = .{ .successor = &u };
    try std.testing.expect(!try levels.definitionallyEqual(&u, &successor_u));
}

test "max u 1 is not 1" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var budget: Budget = .{};
    var levels: Levels = .{ .alloc = arena.allocator(), .budget = &budget };
    const u_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "u" } };
    const u: Environment.Level = .{ .parameter = &u_name };
    const zero: Environment.Level = .zero;
    const one: Environment.Level = .{ .successor = &zero };
    const max_u_one: Environment.Level = .{ .max = .{ .lhs = &u, .rhs = &one } };
    try std.testing.expect(!try levels.definitionallyEqual(&max_u_one, &one));
}

test "imax 0 u = u" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var budget: Budget = .{};
    var levels: Levels = .{ .alloc = arena.allocator(), .budget = &budget };
    const u_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "u" } };
    const u: Environment.Level = .{ .parameter = &u_name };
    const zero: Environment.Level = .zero;
    const imax_zero_u: Environment.Level = .{ .imax = .{ .lhs = &zero, .rhs = &u } };
    try std.testing.expect(try levels.definitionallyEqual(&imax_zero_u, &u));
}

test "imax 1 u is not max 1 u" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var budget: Budget = .{};
    var levels: Levels = .{ .alloc = arena.allocator(), .budget = &budget };
    const u_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "u" } };
    const u: Environment.Level = .{ .parameter = &u_name };
    const zero: Environment.Level = .zero;
    const one: Environment.Level = .{ .successor = &zero };
    // At u = 0 the imax collapses to 0 while the max stays 1.
    const imax_one_u: Environment.Level = .{ .imax = .{ .lhs = &one, .rhs = &u } };
    const max_one_u: Environment.Level = .{ .max = .{ .lhs = &one, .rhs = &u } };
    try std.testing.expect(!try levels.definitionallyEqual(&imax_one_u, &max_one_u));
}

pub fn collectParameters(
    self: *Levels,
    level: *const Environment.Level,
    out: *std.ArrayList(*const Environment.Name),
) error{ OutOfBudget, OutOfMemory }!void {
    try self.budget.enter();
    defer self.budget.leave();
    switch (level.*) {
        .zero => {},
        .successor => |inner| try self.collectParameters(inner, out),
        .max, .imax => |both| {
            try self.collectParameters(both.lhs, out);
            try self.collectParameters(both.rhs, out);
        },
        .parameter => |name| {
            for (out.items) |parameter| {
                if (parameter == name) return;
            }
            try out.append(self.alloc, name);
        },
    }
}

const Atom = struct { parameter: ?*const Environment.Name, offset: u32 };

fn flatten(
    self: *Levels,
    level: *const Environment.Level,
    zero_set: []const *const Environment.Name,
    offset: u32,
    out: *std.ArrayList(Atom),
) error{ OutOfBudget, OutOfMemory }!void {
    try self.budget.enter();
    defer self.budget.leave();
    switch (level.*) {
        .zero => try out.append(self.alloc, .{ .parameter = null, .offset = offset }),
        .successor => |inner| try self.flatten(inner, zero_set, offset + 1, out),
        .parameter => |name| try out.append(self.alloc, .{
            .parameter = name,
            .offset = offset,
        }),
        .max => |both| {
            try self.flatten(both.lhs, zero_set, offset, out);
            try self.flatten(both.rhs, zero_set, offset, out);
        },
        .imax => |both| {
            if (try self.isZero(both.rhs, zero_set)) {
                try out.append(self.alloc, .{ .parameter = null, .offset = offset });
            } else {
                try self.flatten(both.lhs, zero_set, offset, out);
                try self.flatten(both.rhs, zero_set, offset, out);
            }
        },
    }
}

fn atomsLessOrEqual(
    left: []const Atom,
    right: []const Atom,
    zero_set: []const *const Environment.Name,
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

fn isZero(
    self: *Levels,
    level: *const Environment.Level,
    zero_set: []const *const Environment.Name,
) error{OutOfBudget}!bool {
    try self.budget.enter();
    defer self.budget.leave();
    return switch (level.*) {
        .zero => true,
        .successor => false,
        .parameter => |name| containsName(zero_set, name),
        .max => |both| try self.isZero(both.lhs, zero_set) and
            try self.isZero(both.rhs, zero_set),
        .imax => |both| try self.isZero(both.rhs, zero_set),
    };
}

pub fn containsName(names: []const *const Environment.Name, name: *const Environment.Name) bool {
    for (names) |n| {
        if (n == name) return true;
    }
    return false;
}

pub fn substitute(
    self: *Levels,
    level: *const Environment.Level,
    parameters: []const *const Environment.Name,
    args: []const *const Environment.Level,
) error{ OutOfBudget, OutOfMemory }!*const Environment.Level {
    try self.budget.enter();
    defer self.budget.leave();
    return switch (level.*) {
        .zero => level,
        .successor => |inner| try self.create(.{
            .successor = try self.substitute(inner, parameters, args),
        }),
        .max => |both| try self.create(.{ .max = .{
            .lhs = try self.substitute(both.lhs, parameters, args),
            .rhs = try self.substitute(both.rhs, parameters, args),
        } }),
        .imax => |both| try self.create(.{ .imax = .{
            .lhs = try self.substitute(both.lhs, parameters, args),
            .rhs = try self.substitute(both.rhs, parameters, args),
        } }),
        .parameter => |name| blk: {
            for (parameters, args) |parameter, arg| {
                if (parameter == name) break :blk arg;
            }
            break :blk level;
        },
    };
}

test substitute {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var budget: Budget = .{};
    var levels: Levels = .{ .alloc = arena.allocator(), .budget = &budget };
    const u_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "u" } };
    const u: Environment.Level = .{ .parameter = &u_name };
    const v_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "v" } };
    const v: Environment.Level = .{ .parameter = &v_name };
    const zero: Environment.Level = .zero;
    const one: Environment.Level = .{ .successor = &zero };
    // max u v at u := 1 is max 1 v; the unlisted parameter v stays.
    const max_u_v: Environment.Level = .{ .max = .{ .lhs = &u, .rhs = &v } };
    const substituted = try levels.substitute(&max_u_v, &.{&u_name}, &.{&one});
    const expected: Environment.Level = .{ .max = .{ .lhs = &one, .rhs = &v } };
    try std.testing.expect(try levels.definitionallyEqual(substituted, &expected));
}
