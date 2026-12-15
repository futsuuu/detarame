//! Fuel and depth limits shared by every recursive operation.
//!
//! They turn non-terminating or adversarial inputs into declines
//! (error.Unsupported) instead of hangs or stack overflows. One
//! Budget is shared by the level, term and checker operations of a
//! single check, so the limits apply to the whole run.

const lean4export = @import("lean4export.zig");
const Error = lean4export.Error;

const max_depth = 8192;
const fuel_limit: u64 = 50_000_000;

fuel: u64 = fuel_limit,
depth: usize = 0,

const Budget = @This();

pub fn burn(self: *Budget) Error!void {
    if (self.fuel == 0) return error.Unsupported;
    self.fuel -= 1;
}

pub fn enter(self: *Budget) Error!void {
    try self.burn();
    self.depth += 1;
    if (self.depth > max_depth) return error.Unsupported;
}

pub fn leave(self: *Budget) void {
    self.depth -= 1;
}
