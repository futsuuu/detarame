//! Fuel and depth limits shared by every recursive operation.
//!
//! They turn non-terminating or adversarial inputs into declines
//! instead of hangs or stack overflows. One Budget is shared by
//! the level, term and checker operations of a single check, so
//! the limits apply to the whole run. Exhaustion is its own
//! error, distinct from an unsupported feature; the checker
//! boundary maps both to a decline.

pub const Error = error{
    /// The fuel or depth limit was hit. The input may be fine;
    /// this checker just cannot finish it within its limits.
    OutOfBudget,
};

const max_depth = 8192;
const fuel_limit: u64 = 50_000_000;

fuel: u64 = fuel_limit,
depth: usize = 0,

const Budget = @This();

pub fn burn(self: *Budget) Error!void {
    if (self.fuel == 0) return error.OutOfBudget;
    self.fuel -= 1;
}

pub fn enter(self: *Budget) Error!void {
    try self.burn();
    self.depth += 1;
    if (self.depth > max_depth) return error.OutOfBudget;
}

pub fn leave(self: *Budget) void {
    self.depth -= 1;
}
