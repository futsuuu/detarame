//! Universe level operations: the equality decision procedure and
//! parameter substitution. Pure apart from allocation and the shared
//! Budget; no environment is consulted.

const std = @import("std");
const Allocator = std.mem.Allocator;
const lean4export = @import("lean4export.zig");
const Error = lean4export.Error;
const Name = lean4export.Name;
const Level = lean4export.Level;
const Budget = @import("budget.zig");
const helpers = @import("test_helpers.zig");

alloc: Allocator,
budget: *Budget,

const Levels = @This();

pub fn create(self: *Levels, level: Level) Error!*const Level {
    const node = try self.alloc.create(Level);
    node.* = level;
    return node;
}

const Atom = struct { parameter: ?*const Name, offset: u32 };

pub fn collectParameters(
    self: *Levels,
    level: *const Level,
    out: *std.ArrayList(*const Name),
) Error!void {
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

fn isZero(
    self: *Levels,
    level: *const Level,
    zero_set: []const *const Name,
) Error!bool {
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

fn flatten(
    self: *Levels,
    level: *const Level,
    zero_set: []const *const Name,
    offset: u32,
    out: *std.ArrayList(Atom),
) Error!void {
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
pub fn definitionallyEqual(self: *Levels, x: *const Level, y: *const Level) Error!bool {
    if (x == y) return true;
    try self.budget.burn();
    var parameters: std.ArrayList(*const Name) = .empty;
    try self.collectParameters(x, &parameters);
    try self.collectParameters(y, &parameters);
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
        try self.flatten(x, zero_set.items, 0, &x_atoms);
        try self.flatten(y, zero_set.items, 0, &y_atoms);
        if (!atomsLessOrEqual(x_atoms.items, y_atoms.items, zero_set.items)) return false;
        if (!atomsLessOrEqual(y_atoms.items, x_atoms.items, zero_set.items)) return false;
    }
    return true;
}

pub fn substitute(
    self: *Levels,
    level: *const Level,
    parameters: []const *const Name,
    args: []const *const Level,
) Error!*const Level {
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

pub fn containsName(names: []const *const Name, name: *const Name) bool {
    for (names) |n| {
        if (n == name) return true;
    }
    return false;
}

test "level equality: max commutes, imax collapses at zero" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var budget: Budget = .{};
    var levels: Levels = .{ .alloc = arena.allocator(), .budget = &budget };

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
    try std.testing.expect(try levels.definitionallyEqual(&max_uv, &max_vu));
    // imax u 0 = 0, imax u 1 = max u 1
    const imax_u0: Level = .{ .imax = .{ .lhs = &u, .rhs = &zero } };
    try std.testing.expect(try levels.definitionallyEqual(&imax_u0, &zero));
    const imax_u1: Level = .{ .imax = .{ .lhs = &u, .rhs = &one } };
    const max_u1: Level = .{ .max = .{ .lhs = &u, .rhs = &one } };
    try std.testing.expect(try levels.definitionallyEqual(&imax_u1, &max_u1));
    // max u 1 != succ u
    const succ_u: Level = .{ .successor = &u };
    try std.testing.expect(!try levels.definitionallyEqual(&max_u1, &succ_u));
}

test "level equality: max absorbs successor, parameters are not constants" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var budget: Budget = .{};
    var levels: Levels = .{ .alloc = alloc, .budget = &budget };

    const u_name = try helpers.name(alloc, "u");
    const zero: *const Level = &lean4export.zero_level;
    const one = try helpers.level(alloc, .{ .successor = zero });
    const u = try helpers.level(alloc, .{ .parameter = u_name });
    const successor_u = try helpers.level(alloc, .{ .successor = u });
    // max u (u + 1) = u + 1, but u != u + 1 and max u 1 != 1.
    const max_u_successor_u = try helpers.level(alloc, .{ .max = .{ .lhs = u, .rhs = successor_u } });
    try std.testing.expect(try levels.definitionallyEqual(max_u_successor_u, successor_u));
    try std.testing.expect(!try levels.definitionallyEqual(u, successor_u));
    const max_u_one = try helpers.level(alloc, .{ .max = .{ .lhs = u, .rhs = one } });
    try std.testing.expect(!try levels.definitionallyEqual(max_u_one, one));
    // imax 0 u = u, but imax 1 u != max 1 u: at u = 0 the imax
    // collapses to 0 while the max stays 1.
    const imax_zero_u = try helpers.level(alloc, .{ .imax = .{ .lhs = zero, .rhs = u } });
    try std.testing.expect(try levels.definitionallyEqual(imax_zero_u, u));
    const imax_one_u = try helpers.level(alloc, .{ .imax = .{ .lhs = one, .rhs = u } });
    const max_one_u = try helpers.level(alloc, .{ .max = .{ .lhs = one, .rhs = u } });
    try std.testing.expect(!try levels.definitionallyEqual(imax_one_u, max_one_u));
}

test "substituteLevel instantiates universe parameters" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var budget: Budget = .{};
    var levels: Levels = .{ .alloc = alloc, .budget = &budget };

    // Sort.{u} at u := 1 is Sort 1; an unlisted parameter stays.
    const u_name = try helpers.name(alloc, "u");
    const v_name = try helpers.name(alloc, "v");
    const u = try helpers.level(alloc, .{ .parameter = u_name });
    const v = try helpers.level(alloc, .{ .parameter = v_name });
    const one = try helpers.level(alloc, .{ .successor = &lean4export.zero_level });
    const max_u_v = try helpers.level(alloc, .{ .max = .{ .lhs = u, .rhs = v } });
    const substituted = try levels.substitute(max_u_v, &.{u_name}, &.{one});
    const expected = try helpers.level(alloc, .{ .max = .{ .lhs = one, .rhs = v } });
    try std.testing.expect(try levels.definitionallyEqual(substituted, expected));
}
