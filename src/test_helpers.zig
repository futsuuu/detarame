//! Builders for example tests: names, levels and expression nodes
//! constructed directly, without going through an export.

const std = @import("std");
const Allocator = std.mem.Allocator;
const lean4export = @import("lean4export.zig");
const Name = lean4export.Name;
const Level = lean4export.Level;
const ExpressionNode = lean4export.ExpressionNode;

pub fn name(alloc: Allocator, string: []const u8) !*const Name {
    const node = try alloc.create(Name);
    node.* = .{ .string = .{ .prefix = &lean4export.anonymous_name, .string = string } };
    return node;
}

pub fn expression(alloc: Allocator, node_value: ExpressionNode) !*const ExpressionNode {
    const node = try alloc.create(ExpressionNode);
    node.* = node_value;
    return node;
}

pub fn level(alloc: Allocator, node_value: Level) !*const Level {
    const node = try alloc.create(Level);
    node.* = node_value;
    return node;
}

// Sort 0 is Prop, Sort 1 is Type 0.
pub fn sort(alloc: Allocator, level_number: u32) !*const ExpressionNode {
    var current: *const Level = &lean4export.zero_level;
    for (0..level_number) |_| current = try level(alloc, .{ .successor = current });
    return expression(alloc, .{ .sort = current });
}

pub fn constant(alloc: Allocator, constant_name: *const Name) !*const ExpressionNode {
    return expression(alloc, .{ .constant = .{ .name = constant_name, .levels = &.{} } });
}

pub fn binder(
    binder_name: *const Name,
    binder_type: *const ExpressionNode,
    body: *const ExpressionNode,
) lean4export.Binder {
    return .{ .name = binder_name, .type = binder_type, .body = body, .binder_info = .default };
}
