//! The environment a parsed export produces: every defined name,
//! universe level, expression and declaration, in definition order.
//!
//! Borrows from the input buffer it was parsed from and must not
//! outlive it.

const std = @import("std");

/// Every defined name in definition order; `names[0]` is anonymous.
names: []const *const Name,
/// Every defined level in definition order; `levels[0]` is zero.
levels: []const *const Level,
/// Every defined expression in definition order.
expressions: []const *const ExpressionNode,
declarations: []const Declaration,
format_version: []const u8,
lean_version: []const u8,

const Environment = @This();

pub fn declarationCount(self: *const Environment, kind: DeclarationKind) usize {
    var count: usize = 0;
    for (self.declarations) |declaration| {
        if (std.meta.activeTag(declaration) == kind) count += 1;
    }
    return count;
}

/// Parsed names are interned, so within one environment name
/// identity is pointer equality.
pub const Name = union(enum) {
    anonymous,
    string: struct { prefix: *const Name, string: []const u8 },
    number: struct { prefix: *const Name, value: u64 },

    /// Whether this name is exactly the dotted name `parts`, e.g.
    /// `&.{ "Lean", "ofReduceBool" }` for `Lean.ofReduceBool`.
    pub fn is(self: *const Name, parts: []const []const u8) bool {
        var current = self;
        var i = parts.len;
        while (i > 0) {
            i -= 1;
            if (current.* != .string) return false;
            if (!std.mem.eql(u8, current.string.string, parts[i])) return false;
            current = current.string.prefix;
        }
        return current.* == .anonymous;
    }

    test "Name.is matches a dotted name" {
        // Lean.ofReduceBool, as used for the native_decide decline.
        const lean_name: Name = .{ .string = .{ .prefix = &anonymous_name, .string = "Lean" } };
        const full: Name = .{ .string = .{ .prefix = &lean_name, .string = "ofReduceBool" } };
        try std.testing.expect(full.is(&.{ "Lean", "ofReduceBool" }));
    }

    test "Name.is does not match a suffix alone" {
        const lean_name: Name = .{ .string = .{ .prefix = &anonymous_name, .string = "Lean" } };
        const full: Name = .{ .string = .{ .prefix = &lean_name, .string = "ofReduceBool" } };
        try std.testing.expect(!full.is(&.{"ofReduceBool"}));
    }

    test "Name.is does not match a different component" {
        const lean_name: Name = .{ .string = .{ .prefix = &anonymous_name, .string = "Lean" } };
        const full: Name = .{ .string = .{ .prefix = &lean_name, .string = "ofReduceBool" } };
        try std.testing.expect(!full.is(&.{ "Lean", "trustCompiler" }));
    }
};

pub const anonymous_name: Name = .anonymous;

pub const LevelPair = struct { lhs: *const Level, rhs: *const Level };

/// Levels are not interned, so pointer equality does not imply
/// semantic equality.
pub const Level = union(enum) {
    zero,
    successor: *const Level,
    max: LevelPair,
    imax: LevelPair,
    parameter: *const Name,
};

pub const zero_level: Level = .zero;

/// How a binder's argument is passed. Ignored by definitional equality.
pub const BinderInfo = enum { default, implicit, strict_implicit, instance_implicit };

/// The binder shared by `lambda` and `forall`. `body` is in the
/// scope of the bound variable; `argument_name` carries no identity.
pub const Binder = struct {
    argument_name: *const Name = &anonymous_name,
    argument_type: *const ExpressionNode,
    body: *const ExpressionNode,
    info: BinderInfo = .default,
};

/// Nodes are shared, so expressions form a DAG rather than a tree.
pub const ExpressionNode = union(enum) {
    // Wider than the export's u32: shifting a term under binders can
    // push an index past the exported range.
    bound_variable: u64,
    sort: *const Level,
    constant: struct {
        name: *const Name,
        levels: []const *const Level = &.{},
    },
    application: struct { function: *const ExpressionNode, argument: *const ExpressionNode },
    lambda: Binder,
    forall: Binder,
    let: struct {
        name: *const Name,
        type: *const ExpressionNode,
        value: *const ExpressionNode,
        body: *const ExpressionNode,
        non_dependent: bool = false,
    },
    projection: struct {
        type_name: *const Name,
        index: u32,
        structure: *const ExpressionNode,
    },
    natural_literal: []const u8,
    string_literal: []const u8,
    // No metadata variant: metadata is transparent to the kernel, so
    // the parser resolves a metadata index directly to the inner
    // expression.
};

/// The checker does not currently use these when unfolding.
pub const ReducibilityHints = union(enum) {
    @"opaque",
    abbreviation,
    regular: u32,
};

/// Which quotient declaration this is. Quotients are declined
/// wholesale for now.
pub const QuotientKind = enum { type, constructor, lift, induction };

/// One inductive type of an inductive declaration. A declaration
/// may hold several types (a mutual group); `all` names them all
/// and `constructors` names this type's constructors.
pub const InductiveType = struct {
    name: *const Name,
    level_parameters: []const *const Name = &.{},
    type: *const ExpressionNode,
    number_of_parameters: u32,
    number_of_indices: u32,
    all: []const *const Name,
    constructors: []const *const Name,
    number_of_nested: u32,
    is_recursive: bool,
    is_unsafe: bool = false,
    is_reflexive: bool,
};

/// One constructor of an inductive type. Its type is a pi type
/// over the parameters and then the fields, ending in an
/// application of the inductive type.
pub const Constructor = struct {
    name: *const Name,
    level_parameters: []const *const Name = &.{},
    type: *const ExpressionNode,
    inductive_name: *const Name,
    index: u32,
    number_of_parameters: u32,
    number_of_fields: u32,
    is_unsafe: bool = false,
};

/// One computation rule of a recursor: applying the recursor to
/// this constructor reduces to `right_hand_side` applied to the
/// parameters, motive, minor premises and fields.
pub const RecursorRule = struct {
    constructor_name: *const Name,
    number_of_fields: u32,
    right_hand_side: *const ExpressionNode,
};

/// The recursor (eliminator) of an inductive declaration. Its
/// type is a pi type over the parameters, the motive, one minor
/// premise per constructor, the indices and the major premise.
pub const Recursor = struct {
    name: *const Name,
    level_parameters: []const *const Name = &.{},
    type: *const ExpressionNode,
    all: []const *const Name,
    number_of_parameters: u32,
    number_of_indices: u32,
    number_of_motives: u32,
    number_of_minors: u32,
    rules: []const RecursorRule,
    /// K-like recursor: it also reduces when the major premise is
    /// not a constructor application but its indices are
    /// definitionally equal to the constructor's.
    is_k: bool = false,
    is_unsafe: bool = false,
};

/// An inductive declaration: the types, their constructors and
/// their recursors, declared together because they refer to each
/// other.
pub const InductiveDeclaration = struct {
    types: []const InductiveType,
    constructors: []const Constructor,
    recursors: []const Recursor,
};

/// Names are unique within an environment, including against
/// renamed duplicates.
pub const Declaration = union(enum) {
    axiom: struct {
        name: *const Name,
        level_parameters: []const *const Name = &.{},
        type: *const ExpressionNode,
        is_unsafe: bool = false,
    },
    definition: struct {
        name: *const Name,
        level_parameters: []const *const Name = &.{},
        type: *const ExpressionNode,
        value: *const ExpressionNode,
        reducibility_hints: ReducibilityHints,
        /// Unsafe and partial definitions both count here: safe
        /// declarations may not reference them.
        is_unsafe: bool = false,
        /// Mutual groups larger than 1 are not yet supported.
        mutual_group_size: u32 = 1,
    },
    theorem: struct {
        name: *const Name,
        level_parameters: []const *const Name = &.{},
        type: *const ExpressionNode,
        value: *const ExpressionNode,
        mutual_group_size: u32 = 1,
    },
    @"opaque": struct {
        name: *const Name,
        level_parameters: []const *const Name = &.{},
        type: *const ExpressionNode,
        value: *const ExpressionNode,
        is_unsafe: bool = false,
        mutual_group_size: u32 = 1,
    },
    quotient: struct {
        name: *const Name,
        level_parameters: []const *const Name = &.{},
        type: *const ExpressionNode,
        kind: QuotientKind,
    },
    inductive: InductiveDeclaration,

    /// The declaration's name. An inductive declaration is named
    /// by its first type; the remaining type, constructor and
    /// recursor names are declared alongside it.
    pub fn name(self: Declaration) *const Name {
        return switch (self) {
            .inductive => |inductive| inductive.types[0].name,
            inline else => |variant| variant.name,
        };
    }
};

pub const DeclarationKind = std.meta.Tag(Declaration);
