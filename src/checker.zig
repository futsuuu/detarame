//! Type checker for a fragment of Lean declarations.
//!
//! Supported: axiom / definition / theorem / opaque declarations
//! and single (non-mutual, non-nested) inductive declarations
//! with their constructors and recursor, over sort / constant /
//! application / lambda / forall / let / bound variable, with
//! universe levels (successor / max / imax / parameter), beta /
//! delta / zeta / iota reduction, eta and proof irrelevance in
//! definitional equality. The recursor's type and computation
//! rules are generated from the inductive declaration and
//! compared against the exported ones, never trusted.
//!
//! Quotient declarations, projections, Nat/String literals,
//! mutual and nested inductive declarations and mutual groups
//! are declined (error.Unsupported), never accepted. Unsafe /
//! partial declarations are recorded but not checked, and safe
//! declarations may not reference them.

const std = @import("std");
const lean4export = @import("lean4export.zig");
const Environment = @import("environment.zig");
const Budget = @import("budget.zig");
const Levels = @import("levels.zig");
const Terms = @import("terms.zig");

/// Errors while checking. `check` maps `OutOfBudget` to
/// `Unsupported` at the boundary, so callers outside this module
/// only distinguish reject from decline.
pub const Error = error{
    /// The declaration is ill-formed: it does not type check.
    Invalid,
    /// Well-formed, but outside the supported fragment.
    Unsupported,
    /// The fuel or depth limit was hit; see budget.zig.
    OutOfBudget,
    OutOfMemory,
};

const ConstructorInfo = struct {
    inductive_name: *const Environment.Name,
    index: u32,
    number_of_parameters: u32,
    number_of_fields: u32,
};

const RecursorInfo = struct {
    inductive_name: *const Environment.Name,
    level_parameters: []const *const Environment.Name,
    number_of_parameters: u32,
    number_of_minors: u32,
    number_of_indices: u32,
    rules: []const Environment.RecursorRule,
    is_k: bool,
    /// One constructor with no fields and no indices: the
    /// recursor reduces on any major premise, and any two
    /// elements of the type are definitionally equal.
    is_unit_like: bool,
    /// For a K-like recursor, the constructor's result index
    /// arguments, in the context of the parameters alone.
    constructor_result_indices: []const *const Environment.ExpressionNode,
};

const DeclarationInfo = struct {
    kind: Environment.DeclarationKind,
    level_parameters: []const *const Environment.Name = &.{},
    type: *const Environment.ExpressionNode,
    value: ?*const Environment.ExpressionNode = null,
    is_unsafe: bool = false,
};

fn namesEqual(left: []const *const Environment.Name, right: []const *const Environment.Name) bool {
    if (left.len != right.len) return false;
    for (left, right) |a, b| {
        if (a != b) return false;
    }
    return true;
}

pub const Checker = struct {
    alloc: std.mem.Allocator,

    // Checked declarations by name; interned names make the pointer
    // the identity.
    declarations: std.AutoHashMap(*const Environment.Name, DeclarationInfo),
    constructors: std.AutoHashMap(*const Environment.Name, ConstructorInfo),
    recursors: std.AutoHashMap(*const Environment.Name, RecursorInfo),
    /// Unit-like inductive types by name, with their parameter
    /// count, for definitional equality.
    unit_like_types: std.AutoHashMap(*const Environment.Name, u32),

    context: std.ArrayList(*const Environment.ExpressionNode) = .empty, // binder types, innermost last
    current_unsafe: bool = false,

    // Shared by the level, term and checker operations. Allocated so
    // the pointers inside `levels` stay valid when the Checker value
    // itself moves.
    budget: *Budget,
    levels: Levels,
    terms: Terms,

    pub fn init(alloc: std.mem.Allocator) std.mem.Allocator.Error!Checker {
        const budget = try alloc.create(Budget);
        budget.* = .{};
        return .{
            .alloc = alloc,
            .declarations = .init(alloc),
            .constructors = .init(alloc),
            .recursors = .init(alloc),
            .unit_like_types = .init(alloc),
            .budget = budget,
            .levels = .{ .alloc = alloc, .budget = budget },
            .terms = .{
                .alloc = alloc,
                .budget = budget,
                .levels = .{ .alloc = alloc, .budget = budget },
            },
        };
    }

    pub fn checkEnvironment(self: *Checker, environment: *const Environment) Error!void {
        for (environment.declarations) |declaration| {
            try self.checkDeclaration(declaration);
        }
    }

    fn checkDeclaration(self: *Checker, declaration: Environment.Declaration) Error!void {
        if (declaration == .inductive)
            return self.checkInductiveDeclaration(declaration.inductive);
        const info: DeclarationInfo = switch (declaration) {
            .axiom => |payload| .{
                .kind = .axiom,
                .level_parameters = payload.level_parameters,
                .type = payload.type,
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
            .quotient => return error.Unsupported,
            .inductive => unreachable,
        };

        var visited: std.AutoHashMap(*const Environment.ExpressionNode, void) = .init(self.alloc);
        try self.checkSupported(info.type, &visited);

        self.current_unsafe = info.is_unsafe;
        defer self.current_unsafe = false;

        const type_sort = try self.inferSort(info.type);
        if (info.kind == .theorem and
            !try self.levels.definitionallyEqual(type_sort, &Environment.zero_level))
            return error.Invalid;

        var value: ?*const Environment.ExpressionNode = null;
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

    // A field whose type ends in an application of the inductive
    // type itself, possibly under argument binders (a reflexive
    // field). The index arguments are in the context of the
    // parameters, the previous fields and the argument binders.
    const RecursiveField = struct {
        argument_binders: []const Environment.Binder,
        index_arguments: []const *const Environment.ExpressionNode,
    };

    const ConstructorAnalysis = struct {
        constructor: Environment.Constructor,
        field_binders: []const Environment.Binder,
        field_sorts: []const *const Environment.Level,
        recursive_fields: []const ?RecursiveField,
        /// The constructor result's index arguments, in the
        /// context of the parameters and the fields.
        result_index_arguments: []const *const Environment.ExpressionNode,
    };

    const InductiveAnalysis = struct {
        inductive_type: Environment.InductiveType,
        recursor: Environment.Recursor,
        parameter_binders: []const Environment.Binder,
        index_binders: []const Environment.Binder,
        constructors: []const ConstructorAnalysis,
        /// The sort the motive returns: a fresh level parameter
        /// for a large eliminator, Prop otherwise.
        motive_level: *const Environment.Level,
    };

    fn checkInductiveDeclaration(
        self: *Checker,
        inductive: Environment.InductiveDeclaration,
    ) Error!void {
        // Mutual groups, nested inductives and unsafe inductives
        // are declined, as is a declaration without exactly one
        // recursor.
        if (inductive.types.len != 1 or inductive.recursors.len != 1)
            return error.Unsupported;
        const inductive_type = inductive.types[0];
        const recursor = inductive.recursors[0];
        if (inductive_type.is_unsafe or recursor.is_unsafe or
            inductive_type.number_of_nested != 0)
            return error.Unsupported;
        for (inductive.constructors) |constructor| {
            if (constructor.is_unsafe) return error.Unsupported;
        }
        if (inductive_type.all.len != 1 or
            inductive_type.all[0] != inductive_type.name or
            recursor.all.len != 1 or recursor.all[0] != inductive_type.name)
            return error.Unsupported;
        if (inductive_type.constructors.len != inductive.constructors.len)
            return error.Invalid;
        for (inductive_type.constructors, inductive.constructors) |listed, constructor| {
            if (listed != constructor.name) return error.Invalid;
        }
        if (recursor.number_of_motives != 1 or
            recursor.number_of_minors != inductive.constructors.len or
            recursor.number_of_parameters != inductive_type.number_of_parameters or
            recursor.number_of_indices != inductive_type.number_of_indices or
            recursor.rules.len != inductive.constructors.len)
            return error.Invalid;
        for (recursor.rules, inductive.constructors) |rule, constructor| {
            if (rule.constructor_name != constructor.name or
                rule.number_of_fields != constructor.number_of_fields)
                return error.Invalid;
        }
        for (inductive.constructors, 0..) |constructor, index| {
            if (constructor.inductive_name != inductive_type.name or
                constructor.index != index or
                constructor.number_of_parameters != inductive_type.number_of_parameters or
                !namesEqual(constructor.level_parameters, inductive_type.level_parameters))
                return error.Invalid;
        }
        if (recursor.name.* != .string or
            recursor.name.string.prefix != inductive_type.name or
            !std.mem.eql(u8, recursor.name.string.string, "rec"))
            return error.Invalid;
        if (recursor.is_k and
            (inductive.constructors.len != 1 or
                inductive.constructors[0].number_of_fields != 0))
            return error.Unsupported;

        var visited: std.AutoHashMap(*const Environment.ExpressionNode, void) = .init(self.alloc);
        try self.checkSupported(inductive_type.type, &visited);
        for (inductive.constructors) |constructor| {
            try self.checkSupported(constructor.type, &visited);
        }
        try self.checkSupported(recursor.type, &visited);
        for (recursor.rules) |rule| {
            try self.checkSupported(rule.right_hand_side, &visited);
        }
        try self.checkLevelParametersDeclared(
            inductive_type.level_parameters,
            &.{inductive_type.type},
        );
        for (inductive.constructors) |constructor| {
            try self.checkLevelParametersDeclared(
                inductive_type.level_parameters,
                &.{constructor.type},
            );
        }

        // The type is a pi type over the parameters and indices,
        // ending in a sort.
        const saved_context = self.context.items.len;
        defer self.context.shrinkRetainingCapacity(saved_context);
        var type_binders: std.ArrayList(Environment.Binder) = .empty;
        var current = inductive_type.type;
        const binder_count = @as(usize, inductive_type.number_of_parameters) +
            inductive_type.number_of_indices;
        for (0..binder_count) |_| {
            const normal_form = try self.weakHeadNormalForm(current);
            if (normal_form.* != .forall) return error.Invalid;
            try self.checkIsSort(normal_form.forall.argument_type);
            try self.context.append(self.alloc, normal_form.forall.argument_type);
            try type_binders.append(self.alloc, normal_form.forall);
            current = normal_form.forall.body;
        }
        const result = try self.weakHeadNormalForm(current);
        if (result.* != .sort) return error.Invalid;
        const result_level = result.sort;
        self.context.shrinkRetainingCapacity(saved_context);

        const parameter_binders = type_binders.items[0..inductive_type.number_of_parameters];
        const index_binders = type_binders.items[inductive_type.number_of_parameters..];

        // Constructors refer to the type, so register it before
        // checking them. A failure anywhere below rejects or
        // declines the whole environment, so the registration
        // cannot leak into a later declaration.
        try self.declarations.put(inductive_type.name, .{
            .kind = .inductive,
            .level_parameters = inductive_type.level_parameters,
            .type = inductive_type.type,
        });

        const is_prop = try self.levels.definitionallyEqual(result_level, &Environment.zero_level);
        const constructors = try self.alloc.alloc(
            ConstructorAnalysis,
            inductive.constructors.len,
        );
        for (inductive.constructors, constructors) |constructor, *analysis| {
            analysis.* = try self.analyzeConstructor(
                inductive_type,
                parameter_binders,
                result_level,
                is_prop,
                constructor,
            );
        }
        for (inductive.constructors) |constructor| {
            try self.declarations.put(constructor.name, .{
                .kind = .inductive,
                .level_parameters = constructor.level_parameters,
                .type = constructor.type,
            });
            try self.constructors.put(constructor.name, .{
                .inductive_name = inductive_type.name,
                .index = constructor.index,
                .number_of_parameters = constructor.number_of_parameters,
                .number_of_fields = constructor.number_of_fields,
            });
        }

        if (recursor.is_k) {
            // K-like reduction is only for propositions whose
            // constructor indices are parameters.
            if (!is_prop) return error.Unsupported;
            for (constructors[0].result_index_arguments) |argument| {
                if (argument.* != .bound_variable or
                    argument.bound_variable >= inductive_type.number_of_parameters)
                    return error.Unsupported;
            }
        }

        // A large eliminator's motive may return any sort, given
        // by a fresh level parameter in front of the type's own.
        // That is allowed unless the type is a proposition with
        // several constructors, or one constructor holding data.
        // A sort level that can be zero (a parameter, say) is a
        // proposition for this purpose: elimination into data is
        // only unrestricted when the level is always at least 1,
        // or the type is a subsingleton proposition.
        const one_level: Environment.Level = .{ .successor = &Environment.zero_level };
        var is_subsingleton = inductive.constructors.len == 0;
        if (inductive.constructors.len == 1) {
            is_subsingleton = true;
            const only = constructors[0];
            for (only.field_sorts, 0..) |field_sort, field| {
                if (try self.levels.definitionallyEqual(field_sort, &Environment.zero_level))
                    continue;
                // A field that is itself an index argument is
                // already determined by the type, so eliminating
                // does not extract data from the proof.
                const field_variable = only.field_binders.len - 1 - field;
                var is_index = false;
                for (only.result_index_arguments) |argument| {
                    if (argument.* == .bound_variable and
                        argument.bound_variable == field_variable)
                        is_index = true;
                }
                if (!is_index) is_subsingleton = false;
            }
        }
        const is_large_eliminator = try self.levels.lessOrEqual(
            &one_level,
            result_level,
        ) or is_subsingleton;
        const motive_level: *const Environment.Level = if (is_large_eliminator) blk: {
            if (recursor.level_parameters.len != inductive_type.level_parameters.len + 1 or
                !namesEqual(
                    recursor.level_parameters[1..],
                    inductive_type.level_parameters,
                ) or
                Levels.containsName(
                    inductive_type.level_parameters,
                    recursor.level_parameters[0],
                ))
                return error.Unsupported;
            break :blk try self.levels.create(.{
                .parameter = recursor.level_parameters[0],
            });
        } else blk: {
            if (!namesEqual(recursor.level_parameters, inductive_type.level_parameters))
                return error.Unsupported;
            break :blk &Environment.zero_level;
        };

        const analysis: InductiveAnalysis = .{
            .inductive_type = inductive_type,
            .recursor = recursor,
            .parameter_binders = parameter_binders,
            .index_binders = index_binders,
            .constructors = constructors,
            .motive_level = motive_level,
        };

        // The exported recursor type must be the generated one.
        // A mismatch declines rather than rejects: it may be a
        // shape this generation does not cover yet.
        _ = try self.inferSort(recursor.type);
        const generated_type = try self.generateRecursorType(&analysis);
        if (!try self.definitionallyEqual(generated_type, recursor.type))
            return error.Unsupported;

        try self.declarations.put(recursor.name, .{
            .kind = .inductive,
            .level_parameters = recursor.level_parameters,
            .type = recursor.type,
        });
        try self.recursors.put(recursor.name, .{
            .inductive_name = inductive_type.name,
            .level_parameters = recursor.level_parameters,
            .number_of_parameters = recursor.number_of_parameters,
            .number_of_minors = recursor.number_of_minors,
            .number_of_indices = recursor.number_of_indices,
            .rules = recursor.rules,
            .is_k = recursor.is_k,
            .is_unit_like = inductive.constructors.len == 1 and
                inductive.constructors[0].number_of_fields == 0 and
                inductive_type.number_of_indices == 0,
            .constructor_result_indices = if (recursor.is_k)
                constructors[0].result_index_arguments
            else
                &.{},
        });

        if (inductive.constructors.len == 1 and
            inductive.constructors[0].number_of_fields == 0 and
            inductive_type.number_of_indices == 0)
        {
            try self.unit_like_types.put(
                inductive_type.name,
                inductive_type.number_of_parameters,
            );
        }
        for (recursor.rules, 0..) |rule, index| {
            _ = try self.infer(rule.right_hand_side);
            const generated = try self.generateRuleRightHandSide(&analysis, index);
            if (!try self.definitionallyEqual(generated, rule.right_hand_side))
                return error.Unsupported;
        }
    }

    fn analyzeConstructor(
        self: *Checker,
        inductive_type: Environment.InductiveType,
        parameter_binders: []const Environment.Binder,
        result_level: *const Environment.Level,
        is_prop: bool,
        constructor: Environment.Constructor,
    ) Error!ConstructorAnalysis {
        // The whole type first: this checks every binder type and
        // the result application's arguments.
        _ = try self.inferSort(constructor.type);

        const saved_context = self.context.items.len;
        defer self.context.shrinkRetainingCapacity(saved_context);

        var current = constructor.type;
        for (parameter_binders) |parameter_binder| {
            const normal_form = try self.weakHeadNormalForm(current);
            if (normal_form.* != .forall) return error.Invalid;
            if (!try self.definitionallyEqual(
                normal_form.forall.argument_type,
                parameter_binder.argument_type,
            )) return error.Invalid;
            try self.context.append(self.alloc, parameter_binder.argument_type);
            current = normal_form.forall.body;
        }

        var field_binders: std.ArrayList(Environment.Binder) = .empty;
        var field_sorts: std.ArrayList(*const Environment.Level) = .empty;
        var recursive_fields: std.ArrayList(?RecursiveField) = .empty;
        while (true) {
            const normal_form = try self.weakHeadNormalForm(current);
            if (normal_form.* != .forall) break;
            const field_binder = normal_form.forall;
            const field_sort = try self.inferSort(field_binder.argument_type);
            try field_sorts.append(self.alloc, field_sort);
            // A field may not live in a larger universe than the
            // type itself, unless the type is a proposition.
            if (!is_prop and
                !try self.levels.lessOrEqual(field_sort, result_level))
                return error.Invalid;
            try recursive_fields.append(self.alloc, try self.analyzeField(
                inductive_type,
                field_binders.items.len,
                field_binder.argument_type,
            ));
            try self.context.append(self.alloc, field_binder.argument_type);
            try field_binders.append(self.alloc, field_binder);
            current = field_binder.body;
        }
        if (field_binders.items.len != constructor.number_of_fields)
            return error.Invalid;

        const result = try self.weakHeadNormalForm(current);
        const spine = try self.collectApplication(result);
        if (spine.head.* != .constant or
            spine.head.constant.name != inductive_type.name)
            return error.Invalid;
        const parameter_count = inductive_type.number_of_parameters;
        const index_count = inductive_type.number_of_indices;
        if (spine.arguments.len != parameter_count + index_count)
            return error.Invalid;
        try self.checkLevelArguments(
            spine.head.constant.levels,
            inductive_type.level_parameters,
        );
        for (0..parameter_count) |parameter| {
            const expected = field_binders.items.len +
                (parameter_count - 1 - parameter);
            const argument = spine.arguments[parameter];
            if (argument.* != .bound_variable or
                argument.bound_variable != expected)
                return error.Invalid;
        }
        const result_index_arguments = spine.arguments[parameter_count..];
        for (result_index_arguments) |argument| {
            if (try self.occursConstant(inductive_type.name, argument))
                return error.Unsupported;
        }

        return .{
            .constructor = constructor,
            .field_binders = field_binders.items,
            .field_sorts = field_sorts.items,
            .recursive_fields = recursive_fields.items,
            .result_index_arguments = result_index_arguments,
        };
    }

    // Strict positivity for one field, and whether the field is
    // recursive. The type may occur only as the head of the
    // field type after its argument binders, applied to the
    // parameters; an occurrence under another type constructor
    // is a nested inductive and declines.
    fn analyzeField(
        self: *Checker,
        inductive_type: Environment.InductiveType,
        previous_field_count: usize,
        field_type: *const Environment.ExpressionNode,
    ) Error!?RecursiveField {
        var argument_binders: std.ArrayList(Environment.Binder) = .empty;
        var current = field_type;
        while (true) {
            const normal_form = try self.weakHeadNormalForm(current);
            if (normal_form.* != .forall) {
                current = normal_form;
                break;
            }
            if (try self.occursConstant(
                inductive_type.name,
                normal_form.forall.argument_type,
            )) return error.Invalid;
            try argument_binders.append(self.alloc, normal_form.forall);
            current = normal_form.forall.body;
        }

        const spine = try self.collectApplication(current);
        if (spine.head.* == .constant and
            spine.head.constant.name == inductive_type.name)
        {
            const parameter_count = inductive_type.number_of_parameters;
            const index_count = inductive_type.number_of_indices;
            if (spine.arguments.len != parameter_count + index_count)
                return error.Invalid;
            try self.checkLevelArguments(
                spine.head.constant.levels,
                inductive_type.level_parameters,
            );
            for (0..parameter_count) |parameter| {
                const expected = argument_binders.items.len +
                    previous_field_count +
                    (parameter_count - 1 - parameter);
                const argument = spine.arguments[parameter];
                if (argument.* != .bound_variable or
                    argument.bound_variable != expected)
                    return error.Invalid;
            }
            const index_arguments = spine.arguments[parameter_count..];
            for (index_arguments) |argument| {
                if (try self.occursConstant(inductive_type.name, argument))
                    return error.Unsupported;
            }
            return .{
                .argument_binders = argument_binders.items,
                .index_arguments = index_arguments,
            };
        }
        if (try self.occursConstant(inductive_type.name, field_type)) {
            if (spine.head.* == .constant) return error.Unsupported;
            return error.Invalid;
        }
        return null;
    }

    fn checkLevelArguments(
        self: *Checker,
        levels: []const *const Environment.Level,
        level_parameters: []const *const Environment.Name,
    ) Error!void {
        if (levels.len != level_parameters.len) return error.Invalid;
        for (levels, level_parameters) |level, parameter| {
            const expected: Environment.Level = .{ .parameter = parameter };
            if (!try self.levels.definitionallyEqual(level, &expected))
                return error.Invalid;
        }
    }

    fn occursConstant(
        self: *Checker,
        name: *const Environment.Name,
        expression: *const Environment.ExpressionNode,
    ) Error!bool {
        try self.budget.enter();
        defer self.budget.leave();
        const normal_form = try self.weakHeadNormalForm(expression);
        return switch (normal_form.*) {
            .bound_variable, .sort, .natural_literal, .string_literal => false,
            .constant => |constant| constant.name == name,
            .application => |application| try self.occursConstant(name, application.function) or
                try self.occursConstant(name, application.argument),
            .lambda, .forall => |binder| try self.occursConstant(name, binder.argument_type) or
                try self.occursConstant(name, binder.body),
            .let => |let_expression| try self.occursConstant(name, let_expression.type) or
                try self.occursConstant(name, let_expression.value) or
                try self.occursConstant(name, let_expression.body),
            .projection => |projection| try self.occursConstant(name, projection.structure),
        };
    }

    const ApplicationSpine = struct {
        head: *const Environment.ExpressionNode,
        arguments: []const *const Environment.ExpressionNode,
    };

    fn collectApplication(
        self: *Checker,
        expression: *const Environment.ExpressionNode,
    ) std.mem.Allocator.Error!ApplicationSpine {
        var arguments: std.ArrayList(*const Environment.ExpressionNode) = .empty;
        var head = expression;
        while (head.* == .application) {
            try arguments.append(self.alloc, head.application.argument);
            head = head.application.function;
        }
        std.mem.reverse(*const Environment.ExpressionNode, arguments.items);
        return .{ .head = head, .arguments = arguments.items };
    }

    fn boundVariable(
        self: *Checker,
        index: usize,
    ) std.mem.Allocator.Error!*const Environment.ExpressionNode {
        return self.terms.create(.{ .bound_variable = @intCast(index) });
    }

    fn constantExpression(
        self: *Checker,
        name: *const Environment.Name,
        level_parameters: []const *const Environment.Name,
    ) std.mem.Allocator.Error!*const Environment.ExpressionNode {
        const levels = try self.alloc.alloc(*const Environment.Level, level_parameters.len);
        for (level_parameters, levels) |parameter, *level| {
            level.* = try self.levels.create(.{ .parameter = parameter });
        }
        return self.terms.create(.{ .constant = .{
            .name = name,
            .levels = levels,
        } });
    }

    fn applyArguments(
        self: *Checker,
        function: *const Environment.ExpressionNode,
        arguments: []const *const Environment.ExpressionNode,
    ) std.mem.Allocator.Error!*const Environment.ExpressionNode {
        var applied = function;
        for (arguments) |argument| {
            applied = try self.terms.create(.{ .application = .{
                .function = applied,
                .argument = argument,
            } });
        }
        return applied;
    }

    fn piChain(
        self: *Checker,
        binders: []const Environment.Binder,
        body: *const Environment.ExpressionNode,
    ) std.mem.Allocator.Error!*const Environment.ExpressionNode {
        var result = body;
        var index = binders.len;
        while (index > 0) {
            index -= 1;
            var binder = binders[index];
            binder.body = result;
            result = try self.terms.create(.{ .forall = binder });
        }
        return result;
    }

    fn lambdaChain(
        self: *Checker,
        binders: []const Environment.Binder,
        body: *const Environment.ExpressionNode,
    ) std.mem.Allocator.Error!*const Environment.ExpressionNode {
        var result = body;
        var index = binders.len;
        while (index > 0) {
            index -= 1;
            var binder = binders[index];
            binder.body = result;
            result = try self.terms.create(.{ .lambda = binder });
        }
        return result;
    }

    fn anonymousBinder(
        binder_type: *const Environment.ExpressionNode,
    ) Environment.Binder {
        return .{
            .argument_type = binder_type,
            .body = binder_type,
        };
    }

    // The generated recursor type: parameters, motive, one minor
    // premise per constructor, indices, major premise, and the
    // motive applied to the indices and the major premise.
    fn generateRecursorType(
        self: *Checker,
        analysis: *const InductiveAnalysis,
    ) Error!*const Environment.ExpressionNode {
        const inductive_type = analysis.inductive_type;
        const parameter_count = inductive_type.number_of_parameters;
        const index_count = inductive_type.number_of_indices;
        const minor_count = analysis.constructors.len;

        // The motive takes the indices and an element of the type.
        var motive_binders: std.ArrayList(Environment.Binder) = .empty;
        try motive_binders.appendSlice(self.alloc, analysis.index_binders);
        {
            const arguments = try self.alloc.alloc(
                *const Environment.ExpressionNode,
                parameter_count + index_count,
            );
            for (0..parameter_count) |parameter| {
                arguments[parameter] = try self.boundVariable(
                    index_count + (parameter_count - 1 - parameter),
                );
            }
            for (0..index_count) |index| {
                arguments[parameter_count + index] = try self.boundVariable(
                    index_count - 1 - index,
                );
            }
            const major_type = try self.applyArguments(
                try self.constantExpression(
                    inductive_type.name,
                    inductive_type.level_parameters,
                ),
                arguments,
            );
            try motive_binders.append(self.alloc, anonymousBinder(major_type));
        }
        const motive_type = try self.piChain(
            motive_binders.items,
            try self.terms.create(.{ .sort = analysis.motive_level }),
        );

        var binders: std.ArrayList(Environment.Binder) = .empty;
        try binders.appendSlice(self.alloc, analysis.parameter_binders);
        try binders.append(self.alloc, anonymousBinder(motive_type));
        for (0..minor_count) |minor| {
            try binders.append(self.alloc, anonymousBinder(
                try self.minorPremiseType(analysis, minor),
            ));
        }
        // Index binder types move from the parameters-only
        // context past the motive and minor premises.
        for (analysis.index_binders, 0..) |index_binder, index| {
            const replacements = try self.alloc.alloc(
                *const Environment.ExpressionNode,
                index + parameter_count,
            );
            for (0..index) |previous| {
                replacements[index - 1 - previous] =
                    try self.boundVariable(index - 1 - previous);
            }
            for (0..parameter_count) |parameter| {
                replacements[index + (parameter_count - 1 - parameter)] =
                    try self.boundVariable(
                        index + minor_count + 1 + (parameter_count - 1 - parameter),
                    );
            }
            var binder = index_binder;
            binder.argument_type = try self.terms.substituteMany(index_binder.argument_type, replacements);
            try binders.append(self.alloc, binder);
        }
        {
            const arguments = try self.alloc.alloc(
                *const Environment.ExpressionNode,
                parameter_count + index_count,
            );
            for (0..parameter_count) |parameter| {
                arguments[parameter] = try self.boundVariable(
                    index_count + minor_count + 1 + (parameter_count - 1 - parameter),
                );
            }
            for (0..index_count) |index| {
                arguments[parameter_count + index] = try self.boundVariable(
                    index_count - 1 - index,
                );
            }
            const major_type = try self.applyArguments(
                try self.constantExpression(
                    inductive_type.name,
                    inductive_type.level_parameters,
                ),
                arguments,
            );
            try binders.append(self.alloc, anonymousBinder(major_type));
        }

        const result_arguments = try self.alloc.alloc(
            *const Environment.ExpressionNode,
            index_count + 1,
        );
        for (0..index_count) |index| {
            result_arguments[index] = try self.boundVariable(index_count - index);
        }
        result_arguments[index_count] = try self.boundVariable(0);
        const result = try self.applyArguments(
            try self.boundVariable(index_count + minor_count + 1),
            result_arguments,
        );
        return self.piChain(binders.items, result);
    }

    // One minor premise: the constructor's fields, an induction
    // hypothesis after each recursive field, and the motive
    // applied to the constructor's indices and value. It lives
    // under the parameters, the motive and the previous minors.
    fn minorPremiseType(
        self: *Checker,
        analysis: *const InductiveAnalysis,
        minor: usize,
    ) Error!*const Environment.ExpressionNode {
        const inductive_type = analysis.inductive_type;
        const parameter_count = inductive_type.number_of_parameters;
        const constructor_analysis = analysis.constructors[minor];
        const field_count = constructor_analysis.field_binders.len;

        var binders: std.ArrayList(Environment.Binder) = .empty;
        const field_ordinals = try self.alloc.alloc(usize, field_count);
        for (constructor_analysis.field_binders, 0..) |field_binder, field| {
            const binder_count = binders.items.len;
            const replacements = try self.alloc.alloc(
                *const Environment.ExpressionNode,
                field + parameter_count,
            );
            for (0..field) |previous| {
                replacements[field - 1 - previous] = try self.boundVariable(
                    binder_count - 1 - field_ordinals[previous],
                );
            }
            for (0..parameter_count) |parameter| {
                replacements[field + (parameter_count - 1 - parameter)] =
                    try self.boundVariable(
                        binder_count + minor + 1 + (parameter_count - 1 - parameter),
                    );
            }
            var binder = field_binder;
            binder.argument_type = try self.terms.substituteMany(field_binder.argument_type, replacements);
            field_ordinals[field] = binder_count;
            try binders.append(self.alloc, binder);
        }
        // Induction hypotheses come after all the fields, in
        // field order.
        for (constructor_analysis.recursive_fields, 0..) |recursive_field, field| {
            if (recursive_field) |recursive| {
                const hypothesis_type = try self.inductionHypothesisType(
                    analysis,
                    minor,
                    field,
                    field_ordinals,
                    binders.items.len,
                    recursive,
                );
                try binders.append(self.alloc, anonymousBinder(hypothesis_type));
            }
        }

        const binder_count = binders.items.len;
        const replacements = try self.alloc.alloc(
            *const Environment.ExpressionNode,
            field_count + parameter_count,
        );
        for (0..field_count) |field| {
            replacements[field_count - 1 - field] = try self.boundVariable(
                binder_count - 1 - field_ordinals[field],
            );
        }
        for (0..parameter_count) |parameter| {
            replacements[field_count + (parameter_count - 1 - parameter)] =
                try self.boundVariable(
                    binder_count + minor + 1 + (parameter_count - 1 - parameter),
                );
        }
        const index_arguments = try self.alloc.alloc(
            *const Environment.ExpressionNode,
            constructor_analysis.result_index_arguments.len,
        );
        for (constructor_analysis.result_index_arguments, index_arguments) |argument, *out| {
            out.* = try self.terms.substituteMany(argument, replacements);
        }
        const constructor_arguments = try self.alloc.alloc(
            *const Environment.ExpressionNode,
            parameter_count + field_count,
        );
        for (0..parameter_count) |parameter| {
            constructor_arguments[parameter] = try self.boundVariable(
                binder_count + minor + 1 + (parameter_count - 1 - parameter),
            );
        }
        for (0..field_count) |field| {
            constructor_arguments[parameter_count + field] =
                try self.boundVariable(binder_count - 1 - field_ordinals[field]);
        }
        const constructor_value = try self.applyArguments(
            try self.constantExpression(
                constructor_analysis.constructor.name,
                inductive_type.level_parameters,
            ),
            constructor_arguments,
        );
        var motive_arguments: std.ArrayList(*const Environment.ExpressionNode) = .empty;
        try motive_arguments.appendSlice(self.alloc, index_arguments);
        try motive_arguments.append(self.alloc, constructor_value);
        const result = try self.applyArguments(
            try self.boundVariable(binder_count + minor),
            motive_arguments.items,
        );
        return self.piChain(binders.items, result);
    }

    // The induction hypothesis for a recursive field: the motive
    // at the field's indices and value, under the field's own
    // argument binders for a reflexive field. `binder_count` is
    // the minor premise's binder count including the field.
    fn inductionHypothesisType(
        self: *Checker,
        analysis: *const InductiveAnalysis,
        minor: usize,
        field: usize,
        field_ordinals: []const usize,
        binder_count: usize,
        recursive: RecursiveField,
    ) Error!*const Environment.ExpressionNode {
        const parameter_count = analysis.inductive_type.number_of_parameters;
        const argument_count = recursive.argument_binders.len;

        var argument_binders: std.ArrayList(Environment.Binder) = .empty;
        for (recursive.argument_binders, 0..) |argument_binder, argument| {
            const replacements = try self.alloc.alloc(
                *const Environment.ExpressionNode,
                argument + field + parameter_count,
            );
            for (0..argument) |previous| {
                replacements[argument - 1 - previous] =
                    try self.boundVariable(argument - 1 - previous);
            }
            for (0..field) |previous| {
                replacements[argument + (field - 1 - previous)] =
                    try self.boundVariable(
                        binder_count + argument - 1 - field_ordinals[previous],
                    );
            }
            for (0..parameter_count) |parameter| {
                replacements[argument + field + (parameter_count - 1 - parameter)] =
                    try self.boundVariable(
                        binder_count + argument + minor + 1 +
                            (parameter_count - 1 - parameter),
                    );
            }
            var binder = argument_binder;
            binder.argument_type = try self.terms.substituteMany(argument_binder.argument_type, replacements);
            try argument_binders.append(self.alloc, binder);
        }

        const replacements = try self.alloc.alloc(
            *const Environment.ExpressionNode,
            argument_count + field + parameter_count,
        );
        for (0..argument_count) |argument| {
            replacements[argument_count - 1 - argument] =
                try self.boundVariable(argument_count - 1 - argument);
        }
        for (0..field) |previous| {
            replacements[argument_count + (field - 1 - previous)] =
                try self.boundVariable(
                    binder_count + argument_count - 1 - field_ordinals[previous],
                );
        }
        for (0..parameter_count) |parameter| {
            replacements[argument_count + field + (parameter_count - 1 - parameter)] =
                try self.boundVariable(
                    binder_count + argument_count + minor + 1 +
                        (parameter_count - 1 - parameter),
                );
        }
        const index_arguments = try self.alloc.alloc(
            *const Environment.ExpressionNode,
            recursive.index_arguments.len,
        );
        for (recursive.index_arguments, index_arguments) |argument, *out| {
            out.* = try self.terms.substituteMany(argument, replacements);
        }
        const field_arguments = try self.alloc.alloc(
            *const Environment.ExpressionNode,
            argument_count,
        );
        for (0..argument_count) |argument| {
            field_arguments[argument] =
                try self.boundVariable(argument_count - 1 - argument);
        }
        const field_value = try self.applyArguments(
            try self.boundVariable(
                argument_count + binder_count - 1 - field_ordinals[field],
            ),
            field_arguments,
        );
        var motive_arguments: std.ArrayList(*const Environment.ExpressionNode) = .empty;
        try motive_arguments.appendSlice(self.alloc, index_arguments);
        try motive_arguments.append(self.alloc, field_value);
        const result = try self.applyArguments(
            try self.boundVariable(binder_count + argument_count + minor),
            motive_arguments.items,
        );
        return self.piChain(argument_binders.items, result);
    }

    // The generated computation rule: parameters, motive, minors
    // and fields in, the minor premise applied to the fields and
    // to a recursive recursor call per recursive field.
    fn generateRuleRightHandSide(
        self: *Checker,
        analysis: *const InductiveAnalysis,
        minor: usize,
    ) Error!*const Environment.ExpressionNode {
        const inductive_type = analysis.inductive_type;
        const parameter_count = inductive_type.number_of_parameters;
        const minor_count = analysis.constructors.len;
        const constructor_analysis = analysis.constructors[minor];
        const field_count = constructor_analysis.field_binders.len;

        var binders: std.ArrayList(Environment.Binder) = .empty;
        try binders.appendSlice(self.alloc, analysis.parameter_binders);
        // The motive and minor binder types are not needed to
        // compare the rule by definitional equality, which looks
        // at binder types; use the generated ones so the
        // comparison is against the real rule type.
        const recursor_type = try self.generateRecursorType(analysis);
        var recursor_binders: std.ArrayList(Environment.Binder) = .empty;
        var current = recursor_type;
        for (0..parameter_count + 1 + minor_count) |_| {
            try recursor_binders.append(self.alloc, current.forall);
            current = current.forall.body;
        }
        try binders.append(self.alloc, recursor_binders.items[parameter_count]);
        for (0..minor_count) |index| {
            try binders.append(
                self.alloc,
                recursor_binders.items[parameter_count + 1 + index],
            );
        }
        if (analysis.recursor.is_k) {
            return self.lambdaChain(
                binders.items,
                try self.boundVariable(minor_count - 1 - minor),
            );
        }
        for (constructor_analysis.field_binders, 0..) |field_binder, field| {
            const replacements = try self.alloc.alloc(
                *const Environment.ExpressionNode,
                field + parameter_count,
            );
            for (0..field) |previous| {
                replacements[field - 1 - previous] =
                    try self.boundVariable(field - 1 - previous);
            }
            for (0..parameter_count) |parameter| {
                replacements[field + (parameter_count - 1 - parameter)] =
                    try self.boundVariable(
                        field + minor_count + 1 + (parameter_count - 1 - parameter),
                    );
            }
            var binder = field_binder;
            binder.argument_type = try self.terms.substituteMany(field_binder.argument_type, replacements);
            try binders.append(self.alloc, binder);
        }

        var arguments: std.ArrayList(*const Environment.ExpressionNode) = .empty;
        for (0..field_count) |field| {
            try arguments.append(self.alloc, try self.boundVariable(field_count - 1 - field));
        }
        for (constructor_analysis.recursive_fields, 0..) |recursive_field, field| {
            if (recursive_field) |recursive| {
                try arguments.append(self.alloc, try self.recursiveCall(
                    analysis,
                    field_count,
                    field,
                    recursive,
                ));
            }
        }
        const body = try self.applyArguments(
            try self.boundVariable(field_count + minor_count - 1 - minor),
            arguments.items,
        );
        return self.lambdaChain(binders.items, body);
    }

    // The recursive recursor call for one recursive field, in
    // the rule body's context: parameters, motive, minors and
    // fields, with the field's argument binders on top for a
    // reflexive field.
    fn recursiveCall(
        self: *Checker,
        analysis: *const InductiveAnalysis,
        field_count: usize,
        field: usize,
        recursive: RecursiveField,
    ) Error!*const Environment.ExpressionNode {
        const parameter_count = analysis.inductive_type.number_of_parameters;
        const minor_count = analysis.constructors.len;
        const argument_count = recursive.argument_binders.len;

        var argument_binders: std.ArrayList(Environment.Binder) = .empty;
        for (recursive.argument_binders, 0..) |argument_binder, argument| {
            const replacements = try self.alloc.alloc(
                *const Environment.ExpressionNode,
                argument + field + parameter_count,
            );
            for (0..argument) |previous| {
                replacements[argument - 1 - previous] =
                    try self.boundVariable(argument - 1 - previous);
            }
            for (0..field) |previous| {
                replacements[argument + (field - 1 - previous)] =
                    try self.boundVariable(argument + field_count - 1 - previous);
            }
            for (0..parameter_count) |parameter| {
                replacements[argument + field + (parameter_count - 1 - parameter)] =
                    try self.boundVariable(
                        argument + field_count + minor_count + 1 +
                            (parameter_count - 1 - parameter),
                    );
            }
            var binder = argument_binder;
            binder.argument_type = try self.terms.substituteMany(argument_binder.argument_type, replacements);
            try argument_binders.append(self.alloc, binder);
        }

        const replacements = try self.alloc.alloc(
            *const Environment.ExpressionNode,
            argument_count + field + parameter_count,
        );
        for (0..argument_count) |argument| {
            replacements[argument_count - 1 - argument] =
                try self.boundVariable(argument_count - 1 - argument);
        }
        for (0..field) |previous| {
            replacements[argument_count + (field - 1 - previous)] =
                try self.boundVariable(argument_count + field_count - 1 - previous);
        }
        for (0..parameter_count) |parameter| {
            replacements[argument_count + field + (parameter_count - 1 - parameter)] =
                try self.boundVariable(
                    argument_count + field_count + minor_count + 1 +
                        (parameter_count - 1 - parameter),
                );
        }
        const index_arguments = try self.alloc.alloc(
            *const Environment.ExpressionNode,
            recursive.index_arguments.len,
        );
        for (recursive.index_arguments, index_arguments) |argument, *out| {
            out.* = try self.terms.substituteMany(argument, replacements);
        }

        var recursor_arguments: std.ArrayList(*const Environment.ExpressionNode) = .empty;
        for (0..parameter_count) |parameter| {
            try recursor_arguments.append(self.alloc, try self.boundVariable(
                argument_count + field_count + minor_count + 1 +
                    (parameter_count - 1 - parameter),
            ));
        }
        try recursor_arguments.append(
            self.alloc,
            try self.boundVariable(argument_count + field_count + minor_count),
        );
        for (0..minor_count) |minor| {
            try recursor_arguments.append(self.alloc, try self.boundVariable(
                argument_count + field_count + minor_count - 1 - minor,
            ));
        }
        try recursor_arguments.appendSlice(self.alloc, index_arguments);
        const field_arguments = try self.alloc.alloc(
            *const Environment.ExpressionNode,
            argument_count,
        );
        for (0..argument_count) |argument| {
            field_arguments[argument] =
                try self.boundVariable(argument_count - 1 - argument);
        }
        try recursor_arguments.append(self.alloc, try self.applyArguments(
            try self.boundVariable(argument_count + field_count - 1 - field),
            field_arguments,
        ));
        const call = try self.applyArguments(
            try self.constantExpression(
                analysis.recursor.name,
                analysis.recursor.level_parameters,
            ),
            recursor_arguments.items,
        );
        return self.lambdaChain(argument_binders.items, call);
    }

    fn check(
        self: *Checker,
        expression: *const Environment.ExpressionNode,
        expected: *const Environment.ExpressionNode,
    ) Error!void {
        const actual = try self.infer(expression);
        if (!try self.definitionallyEqual(actual, expected)) return error.Invalid;
    }

    fn infer(
        self: *Checker,
        expression: *const Environment.ExpressionNode,
    ) Error!*const Environment.ExpressionNode {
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
                if (constant.name.is(&.{ "Lean", "trustCompiler" }) or
                    constant.name.is(&.{ "Lean", "ofReduceBool" }))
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
                try self.check(application.argument, function_type.forall.argument_type);
                break :blk try self.terms.substitute(function_type.forall.body, 0, application.argument);
            },
            .lambda => |binder| blk: {
                try self.checkIsSort(binder.argument_type);
                try self.context.append(self.alloc, binder.argument_type);
                defer _ = self.context.pop();
                const body_type = try self.infer(binder.body);
                break :blk try self.terms.create(.{ .forall = .{
                    .argument_name = binder.argument_name,
                    .argument_type = binder.argument_type,
                    .body = body_type,
                    .info = binder.info,
                } });
            },
            .forall => |binder| blk: {
                const domain_sort = try self.inferSort(binder.argument_type);
                try self.context.append(self.alloc, binder.argument_type);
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
        const p_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "p" } };
        const h_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "h" } };
        const prop: Environment.ExpressionNode = .{ .sort = &Environment.zero_level };
        // axiom p : Prop. (h : p) -> p is a proposition.
        const p: Environment.ExpressionNode = .{ .constant = .{ .name = &p_name } };
        try checker.declarations.put(&p_name, .{
            .kind = .axiom,
            .type = &prop,
        });
        const pi: Environment.ExpressionNode = .{ .forall = .{
            .argument_name = &h_name,
            .argument_type = &p,
            .body = &p,
        } };
        try std.testing.expect(try checker.definitionallyEqual(try checker.infer(&pi), &prop));
    }

    test "infer: Sort u lives in Sort (u + 1)" {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        var checker = try Checker.init(arena.allocator());
        const prop: Environment.ExpressionNode = .{ .sort = &Environment.zero_level };
        const one: Environment.Level = .{ .successor = &Environment.zero_level };
        const type_zero: Environment.ExpressionNode = .{ .sort = &one };
        // Prop : Type 0
        try std.testing.expect(try checker.definitionallyEqual(try checker.infer(&prop), &type_zero));
    }

    test "infer instantiates a constant's universe levels" {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        var checker = try Checker.init(arena.allocator());
        const u_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "u" } };
        const x_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "x" } };
        const id_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "id" } };
        // axiom id.{u} : Sort u -> Sort u. id.{1} : Type 0 -> Type 0.
        const u: Environment.Level = .{ .parameter = &u_name };
        const sort_u: Environment.ExpressionNode = .{ .sort = &u };
        const id_type: Environment.ExpressionNode = .{ .forall = .{
            .argument_name = &x_name,
            .argument_type = &sort_u,
            .body = &sort_u,
        } };
        try checker.declarations.put(&id_name, .{
            .kind = .axiom,
            .level_parameters = &.{&u_name},
            .type = &id_type,
        });
        const one: Environment.Level = .{ .successor = &Environment.zero_level };
        const id_at_one: Environment.ExpressionNode = .{ .constant = .{
            .name = &id_name,
            .levels = &.{&one},
        } };
        const type_zero: Environment.ExpressionNode = .{ .sort = &one };
        const expected: Environment.ExpressionNode = .{ .forall = .{
            .argument_name = &x_name,
            .argument_type = &type_zero,
            .body = &type_zero,
        } };
        try std.testing.expect(try checker.definitionallyEqual(try checker.infer(&id_at_one), &expected));
    }

    test "infer rejects a constant with the wrong number of universe levels" {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        var checker = try Checker.init(arena.allocator());
        const u_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "u" } };
        const x_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "x" } };
        const id_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "id" } };
        // axiom id.{u} : Sort u -> Sort u, used without levels.
        const u: Environment.Level = .{ .parameter = &u_name };
        const sort_u: Environment.ExpressionNode = .{ .sort = &u };
        const id_type: Environment.ExpressionNode = .{ .forall = .{
            .argument_name = &x_name,
            .argument_type = &sort_u,
            .body = &sort_u,
        } };
        try checker.declarations.put(&id_name, .{
            .kind = .axiom,
            .level_parameters = &.{&u_name},
            .type = &id_type,
        });
        const id_without_levels: Environment.ExpressionNode = .{ .constant = .{
            .name = &id_name,
            .levels = &.{},
        } };
        try std.testing.expectError(error.Invalid, checker.infer(&id_without_levels));
    }

    fn inferSort(
        self: *Checker,
        expression: *const Environment.ExpressionNode,
    ) Error!*const Environment.Level {
        const y_type = try self.weakHeadNormalForm(try self.infer(expression));
        if (y_type.* != .sort) return error.Invalid;
        return y_type.sort;
    }

    fn checkIsSort(self: *Checker, expression: *const Environment.ExpressionNode) Error!void {
        _ = try self.inferSort(expression);
    }

    fn definitionallyEqual(
        self: *Checker,
        x: *const Environment.ExpressionNode,
        y: *const Environment.ExpressionNode,
    ) Error!bool {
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

        if (try self.definitionallyEqualByUnitEta(x, y)) return true;
        return self.definitionallyEqualByProofIrrelevance(x, y);
    }

    fn definitionallyEqualByEta(
        self: *Checker,
        lambda: Environment.Binder,
        other: *const Environment.ExpressionNode,
    ) Error!bool {
        const shifted = try self.terms.shift(other, 1, 0);
        const bound_variable_zero = try self.terms.create(.{ .bound_variable = 0 });
        const applied = try self.terms.create(.{
            .application = .{ .function = shifted, .argument = bound_variable_zero },
        });
        try self.context.append(self.alloc, lambda.argument_type);
        defer _ = self.context.pop();
        return self.definitionallyEqual(lambda.body, applied);
    }

    // Any two elements of a unit-like type (one constructor, no
    // fields, no indices) are definitionally equal.
    fn definitionallyEqualByUnitEta(
        self: *Checker,
        x: *const Environment.ExpressionNode,
        y: *const Environment.ExpressionNode,
    ) Error!bool {
        const x_type = self.infer(x) catch |err| switch (err) {
            error.Invalid => return false,
            else => return err,
        };
        const x_normal_form = try self.weakHeadNormalForm(x_type);
        const x_spine = try self.collectApplication(x_normal_form);
        if (x_spine.head.* != .constant) return false;
        const parameter_count = self.unit_like_types.get(
            x_spine.head.constant.name,
        ) orelse return false;
        if (x_spine.arguments.len != parameter_count) return false;
        const y_type = self.infer(y) catch |err| switch (err) {
            error.Invalid => return false,
            else => return err,
        };
        const y_normal_form = try self.weakHeadNormalForm(y_type);
        const y_spine = try self.collectApplication(y_normal_form);
        if (y_spine.head.* != .constant or
            y_spine.head.constant.name != x_spine.head.constant.name or
            y_spine.arguments.len != parameter_count)
            return false;
        for (x_spine.arguments, y_spine.arguments) |x_argument, y_argument| {
            if (!try self.definitionallyEqual(x_argument, y_argument))
                return false;
        }
        return true;
    }

    fn definitionallyEqualByProofIrrelevance(
        self: *Checker,
        x: *const Environment.ExpressionNode,
        y: *const Environment.ExpressionNode,
    ) Error!bool {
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
        if (!try self.levels.definitionallyEqual(sort.sort, &Environment.zero_level)) return false;
        const y_type = self.infer(y) catch |err| switch (err) {
            error.Invalid => return false,
            else => return err,
        };
        return self.definitionallyEqual(x_type, y_type);
    }

    fn definitionallyEqualWeakHeadNormalForms(
        self: *Checker,
        x: *const Environment.ExpressionNode,
        y: *const Environment.ExpressionNode,
    ) Error!bool {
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
        x: Environment.Binder,
        y: Environment.Binder,
    ) Error!bool {
        if (!try self.definitionallyEqual(x.argument_type, y.argument_type)) return false;
        try self.context.append(self.alloc, x.argument_type);
        defer _ = self.context.pop();
        return self.definitionallyEqual(x.body, y.body);
    }

    test definitionallyEqual {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        var checker = try Checker.init(arena.allocator());
        const f_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "f" } };
        const x_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "x" } };
        const prop: Environment.ExpressionNode = .{ .sort = &Environment.zero_level };
        // f and (fun x => f x) are definitionally equal (eta).
        const f: Environment.ExpressionNode = .{ .constant = .{ .name = &f_name } };
        const bound_zero: Environment.ExpressionNode = .{ .bound_variable = 0 };
        const f_applied: Environment.ExpressionNode = .{
            .application = .{ .function = &f, .argument = &bound_zero },
        };
        const eta_expanded: Environment.ExpressionNode = .{ .lambda = .{
            .argument_name = &x_name,
            .argument_type = &prop,
            .body = &f_applied,
        } };
        try std.testing.expect(try checker.definitionallyEqual(&f, &eta_expanded));
        try std.testing.expect(try checker.definitionallyEqual(&eta_expanded, &f));
    }

    test "definitionallyEqual identifies proofs of the same proposition" {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        var checker = try Checker.init(arena.allocator());
        const p_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "p" } };
        const h1_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "h1" } };
        const h2_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "h2" } };
        const prop: Environment.ExpressionNode = .{ .sort = &Environment.zero_level };
        // axiom p : Prop; axiom h1 : p; axiom h2 : p
        const p: Environment.ExpressionNode = .{ .constant = .{ .name = &p_name } };
        try checker.declarations.put(&p_name, .{
            .kind = .axiom,
            .type = &prop,
        });
        try checker.declarations.put(&h1_name, .{
            .kind = .axiom,
            .type = &p,
        });
        try checker.declarations.put(&h2_name, .{
            .kind = .axiom,
            .type = &p,
        });
        const h1: Environment.ExpressionNode = .{ .constant = .{ .name = &h1_name } };
        const h2: Environment.ExpressionNode = .{ .constant = .{ .name = &h2_name } };
        try std.testing.expect(try checker.definitionallyEqual(&h1, &h2));
    }

    test "definitionallyEqual does not identify elements of a type" {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        var checker = try Checker.init(arena.allocator());
        const a_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "a" } };
        const b_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "b" } };
        const one: Environment.Level = .{ .successor = &Environment.zero_level };
        const type_zero: Environment.ExpressionNode = .{ .sort = &one };
        // axiom a : Type 0; axiom b : Type 0
        try checker.declarations.put(&a_name, .{
            .kind = .axiom,
            .type = &type_zero,
        });
        try checker.declarations.put(&b_name, .{
            .kind = .axiom,
            .type = &type_zero,
        });
        const a: Environment.ExpressionNode = .{ .constant = .{ .name = &a_name } };
        const b: Environment.ExpressionNode = .{ .constant = .{ .name = &b_name } };
        try std.testing.expect(!try checker.definitionallyEqual(&a, &b));
    }

    fn weakHeadNormalForm(
        self: *Checker,
        expression: *const Environment.ExpressionNode,
    ) Error!*const Environment.ExpressionNode {
        try self.budget.enter();
        defer self.budget.leave();
        return switch (expression.*) {
            .application => |application| blk: {
                if (try self.iotaReduction(expression)) |reduced|
                    break :blk reduced;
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
        const x_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "x" } };
        const a_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "a" } };
        const prop: Environment.ExpressionNode = .{ .sort = &Environment.zero_level };
        const bound_zero: Environment.ExpressionNode = .{ .bound_variable = 0 };
        const identity: Environment.ExpressionNode = .{ .lambda = .{
            .argument_name = &x_name,
            .argument_type = &prop,
            .body = &bound_zero,
        } };
        const a: Environment.ExpressionNode = .{ .constant = .{ .name = &a_name } };
        // (fun x => x) a reduces to a.
        const applied: Environment.ExpressionNode = .{
            .application = .{ .function = &identity, .argument = &a },
        };
        try std.testing.expectEqual(&a, try checker.weakHeadNormalForm(&applied));
    }

    test "weakHeadNormalForm zeta-reduces a let" {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        var checker = try Checker.init(arena.allocator());
        const x_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "x" } };
        const a_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "a" } };
        const prop: Environment.ExpressionNode = .{ .sort = &Environment.zero_level };
        const bound_zero: Environment.ExpressionNode = .{ .bound_variable = 0 };
        const a: Environment.ExpressionNode = .{ .constant = .{ .name = &a_name } };
        // let x : Prop := a; x reduces to a.
        const let_expression: Environment.ExpressionNode = .{ .let = .{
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
        const x_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "x" } };
        const a_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "a" } };
        const prop: Environment.ExpressionNode = .{ .sort = &Environment.zero_level };
        const bound_zero: Environment.ExpressionNode = .{ .bound_variable = 0 };
        const a: Environment.ExpressionNode = .{ .constant = .{ .name = &a_name } };
        const let_expression: Environment.ExpressionNode = .{ .let = .{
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
        const decl_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "answer" } };
        const prop: Environment.ExpressionNode = .{ .sort = &Environment.zero_level };
        // definition answer : Prop := Prop
        try checker.declarations.put(&decl_name, .{
            .kind = .definition,
            .type = &prop,
            .value = &prop,
        });
        const constant: Environment.ExpressionNode = .{ .constant = .{ .name = &decl_name } };
        try std.testing.expectEqual(&prop, try checker.weakHeadNormalForm(&constant));
    }

    test "weakHeadNormalForm does not unfold an axiom" {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        var checker = try Checker.init(arena.allocator());
        const decl_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "assumed" } };
        const prop: Environment.ExpressionNode = .{ .sort = &Environment.zero_level };
        // axiom assumed : Prop := Prop
        try checker.declarations.put(&decl_name, .{
            .kind = .axiom,
            .type = &prop,
            .value = &prop,
        });
        const constant: Environment.ExpressionNode = .{ .constant = .{ .name = &decl_name } };
        try std.testing.expectEqual(&constant, try checker.weakHeadNormalForm(&constant));
    }

    test "weakHeadNormalForm does not unfold a theorem" {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        var checker = try Checker.init(arena.allocator());
        const decl_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "proved" } };
        const prop: Environment.ExpressionNode = .{ .sort = &Environment.zero_level };
        // theorem proved : Prop := Prop
        try checker.declarations.put(&decl_name, .{
            .kind = .theorem,
            .type = &prop,
            .value = &prop,
        });
        const constant: Environment.ExpressionNode = .{ .constant = .{ .name = &decl_name } };
        try std.testing.expectEqual(&constant, try checker.weakHeadNormalForm(&constant));
    }

    test "weakHeadNormalForm does not unfold an opaque" {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        var checker = try Checker.init(arena.allocator());
        const decl_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "hidden" } };
        const prop: Environment.ExpressionNode = .{ .sort = &Environment.zero_level };
        // opaque hidden : Prop := Prop
        try checker.declarations.put(&decl_name, .{
            .kind = .@"opaque",
            .type = &prop,
            .value = &prop,
        });
        const constant: Environment.ExpressionNode = .{ .constant = .{ .name = &decl_name } };
        try std.testing.expectEqual(&constant, try checker.weakHeadNormalForm(&constant));
    }

    // Iota reduction: a recursor applied to a constructor value
    // reduces by its computation rule. A K-like recursor also
    // reduces when the major premise's indices are definitionally
    // equal to the constructor's, even if the major premise is
    // not a constructor application. Returns null when the
    // application is not a recursor redex.
    fn iotaReduction(
        self: *Checker,
        expression: *const Environment.ExpressionNode,
    ) Error!?*const Environment.ExpressionNode {
        const spine = try self.collectApplication(expression);
        if (spine.head.* != .constant) return null;
        const recursor = self.recursors.get(spine.head.constant.name) orelse
            return null;
        const parameter_count = recursor.number_of_parameters;
        const minor_count = recursor.number_of_minors;
        const index_count = recursor.number_of_indices;
        const major_position = parameter_count + 1 + minor_count + index_count;
        if (spine.arguments.len <= major_position) return null;
        if (spine.head.constant.levels.len != recursor.level_parameters.len)
            return null;

        const major = try self.weakHeadNormalForm(spine.arguments[major_position]);
        const major_spine = try self.collectApplication(major);
        var rule: ?Environment.RecursorRule = null;
        var fields: []const *const Environment.ExpressionNode = &.{};
        if (major_spine.head.* == .constant) {
            if (self.constructors.get(major_spine.head.constant.name)) |constructor| {
                if (constructor.inductive_name == recursor.inductive_name and
                    major_spine.arguments.len ==
                        constructor.number_of_parameters + constructor.number_of_fields)
                {
                    rule = recursor.rules[constructor.index];
                    fields = major_spine.arguments[constructor.number_of_parameters..];
                }
            }
        }
        if (rule == null and (recursor.is_k or recursor.is_unit_like)) {
            if (!try self.kReductionApplies(recursor, spine.arguments, major))
                return null;
            rule = recursor.rules[0];
        }
        const computation_rule = rule orelse return null;

        const right_hand_side = try self.terms.substituteLevels(
            computation_rule.right_hand_side,
            recursor.level_parameters,
            spine.head.constant.levels,
        );
        var arguments: std.ArrayList(*const Environment.ExpressionNode) = .empty;
        // Parameters, motive and minor premises; the indices and
        // major premise are consumed by the reduction.
        try arguments.appendSlice(
            self.alloc,
            spine.arguments[0 .. parameter_count + 1 + minor_count],
        );
        try arguments.appendSlice(self.alloc, fields);
        try arguments.appendSlice(self.alloc, spine.arguments[major_position + 1 ..]);
        const applied = try self.applyArguments(right_hand_side, arguments.items);
        return try self.weakHeadNormalForm(applied);
    }

    // Whether a K-like recursor may reduce on this major
    // premise: its type must be the inductive type applied to
    // the recursor's parameters and to indices definitionally
    // equal to the constructor's.
    fn kReductionApplies(
        self: *Checker,
        recursor: RecursorInfo,
        arguments: []const *const Environment.ExpressionNode,
        major: *const Environment.ExpressionNode,
    ) Error!bool {
        const major_type = self.infer(major) catch |err| switch (err) {
            error.Invalid => return false,
            else => return err,
        };
        const normal_form = try self.weakHeadNormalForm(major_type);
        const spine = try self.collectApplication(normal_form);
        if (spine.head.* != .constant or
            spine.head.constant.name != recursor.inductive_name)
            return false;
        const parameter_count = recursor.number_of_parameters;
        const index_count = recursor.number_of_indices;
        if (spine.arguments.len != parameter_count + index_count) return false;
        for (0..parameter_count) |parameter| {
            if (!try self.definitionallyEqual(
                spine.arguments[parameter],
                arguments[parameter],
            )) return false;
        }
        const replacements = try self.alloc.alloc(
            *const Environment.ExpressionNode,
            parameter_count,
        );
        for (0..parameter_count) |parameter| {
            replacements[parameter_count - 1 - parameter] = arguments[parameter];
        }
        for (recursor.constructor_result_indices, 0..) |index_argument, index| {
            const instantiated = try self.terms.substituteMany(
                index_argument,
                replacements,
            );
            if (!try self.definitionallyEqual(
                spine.arguments[parameter_count + index],
                instantiated,
            )) return false;
        }
        return true;
    }

    // Decline expressions outside the supported fragment wherever
    // they occur, even under binders inference might never reach.
    // The visited set keeps shared subexpressions from being walked
    // repeatedly.
    fn checkSupported(
        self: *Checker,
        expression: *const Environment.ExpressionNode,
        visited: *std.AutoHashMap(*const Environment.ExpressionNode, void),
    ) error{ Unsupported, OutOfBudget, OutOfMemory }!void {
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
                try self.checkSupported(binder.argument_type, visited);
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
        const x_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "x" } };
        const point_name: Environment.Name = .{ .string = .{ .prefix = &Environment.anonymous_name, .string = "Point" } };
        const prop: Environment.ExpressionNode = .{ .sort = &Environment.zero_level };
        // A projection under a binder is declined even though
        // inference might never reach it.
        const bound_zero: Environment.ExpressionNode = .{ .bound_variable = 0 };
        const projection: Environment.ExpressionNode = .{ .projection = .{
            .type_name = &point_name,
            .index = 0,
            .structure = &bound_zero,
        } };
        const lambda: Environment.ExpressionNode = .{ .lambda = .{
            .argument_name = &x_name,
            .argument_type = &prop,
            .body = &projection,
        } };
        var visited: std.AutoHashMap(*const Environment.ExpressionNode, void) = .init(arena.allocator());
        try std.testing.expectError(error.Unsupported, checker.checkSupported(&lambda, &visited));
    }

    fn collectExpressionLevelParameters(
        self: *Checker,
        expression: *const Environment.ExpressionNode,
        visited: *std.AutoHashMap(*const Environment.ExpressionNode, void),
        out: *std.ArrayList(*const Environment.Name),
    ) error{ Unsupported, OutOfBudget, OutOfMemory }!void {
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
                try self.collectExpressionLevelParameters(binder.argument_type, visited, out);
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
        level_parameters: []const *const Environment.Name,
        expressions: []const *const Environment.ExpressionNode,
    ) Error!void {
        var visited: std.AutoHashMap(*const Environment.ExpressionNode, void) = .init(self.alloc);
        var used: std.ArrayList(*const Environment.Name) = .empty;
        for (expressions) |expression| {
            try self.collectExpressionLevelParameters(expression, &visited, &used);
        }
        for (used.items) |parameter| {
            if (!Levels.containsName(level_parameters, parameter)) return error.Invalid;
        }
    }
};

/// Check every declaration. Running out of budget declines the
/// input, like an unsupported feature.
pub fn check(
    alloc: std.mem.Allocator,
    environment: *const Environment,
) error{ Invalid, Unsupported, OutOfMemory }!void {
    var checker = try Checker.init(alloc);
    checker.checkEnvironment(environment) catch |err| switch (err) {
        error.OutOfBudget => return error.Unsupported,
        else => |remaining| return remaining,
    };
}

const meta_line =
    \\{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"x","version":"4.36.0"}}}
    \\
;

fn checkSource(src: []const u8) error{ Invalid, Unsupported, OutOfMemory }!void {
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

test "check accepts an inductive declaration" {
    // inductive Empty : Type, with Empty.rec.{u}
    try checkSource(meta_line ++
        \\{"in":1,"str":{"pre":0,"str":"Empty"}}
        \\{"il":1,"succ":0}
        \\{"ie":0,"sort":1}
        \\{"in":2,"str":{"pre":1,"str":"rec"}}
        \\{"in":3,"str":{"pre":0,"str":"u"}}
        \\{"il":2,"param":3}
        \\{"in":4,"str":{"pre":0,"str":"motive"}}
        \\{"in":5,"str":{"pre":0,"str":"t"}}
        \\{"const":{"name":1,"us":[]},"ie":1}
        \\{"ie":2,"sort":2}
        \\{"forallE":{"binderInfo":"default","body":2,"name":5,"type":1},"ie":3}
        \\{"bvar":1,"ie":4}
        \\{"bvar":0,"ie":5}
        \\{"app":{"arg":5,"fn":4},"ie":6}
        \\{"forallE":{"binderInfo":"default","body":6,"name":5,"type":1},"ie":7}
        \\{"forallE":{"binderInfo":"default","body":7,"name":4,"type":3},"ie":8}
        \\{"inductive":{"ctors":[],"recs":[{"all":[1],"isUnsafe":false,"k":false,"levelParams":[3],"name":2,"numIndices":0,"numMinors":0,"numMotives":1,"numParams":0,"rules":[],"type":8}],"types":[{"all":[1],"ctors":[],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}
        \\
    );
}

test "check accepts Bool and its recursor" {
    try checkSource(meta_line ++
        \\{"in":1,"str":{"pre":0,"str":"Bool"}}
        \\{"il":1,"succ":0}
        \\{"ie":0,"sort":1}
        \\{"in":2,"str":{"pre":1,"str":"false"}}
        \\{"in":3,"str":{"pre":1,"str":"true"}}
        \\{"const":{"name":1,"us":[]},"ie":1}
        \\{"in":4,"str":{"pre":1,"str":"rec"}}
        \\{"in":5,"str":{"pre":0,"str":"u"}}
        \\{"il":2,"param":5}
        \\{"in":6,"str":{"pre":0,"str":"motive"}}
        \\{"in":7,"str":{"pre":0,"str":"t"}}
        \\{"ie":2,"sort":2}
        \\{"forallE":{"binderInfo":"default","body":2,"name":7,"type":1},"ie":3}
        \\{"in":8,"str":{"pre":0,"str":"false"}}
        \\{"bvar":0,"ie":4}
        \\{"const":{"name":2,"us":[]},"ie":5}
        \\{"app":{"arg":5,"fn":4},"ie":6}
        \\{"in":9,"str":{"pre":0,"str":"true"}}
        \\{"bvar":1,"ie":7}
        \\{"const":{"name":3,"us":[]},"ie":8}
        \\{"app":{"arg":8,"fn":7},"ie":9}
        \\{"bvar":3,"ie":10}
        \\{"app":{"arg":4,"fn":10},"ie":11}
        \\{"forallE":{"binderInfo":"default","body":11,"name":7,"type":1},"ie":12}
        \\{"forallE":{"binderInfo":"default","body":12,"name":9,"type":9},"ie":13}
        \\{"forallE":{"binderInfo":"default","body":13,"name":8,"type":6},"ie":14}
        \\{"forallE":{"binderInfo":"implicit","body":14,"name":6,"type":3},"ie":15}
        \\{"ie":16,"lam":{"binderInfo":"default","body":7,"name":9,"type":9}}
        \\{"ie":17,"lam":{"binderInfo":"default","body":16,"name":8,"type":6}}
        \\{"ie":18,"lam":{"binderInfo":"default","body":17,"name":6,"type":3}}
        \\{"ie":19,"lam":{"binderInfo":"default","body":4,"name":9,"type":9}}
        \\{"ie":20,"lam":{"binderInfo":"default","body":19,"name":8,"type":6}}
        \\{"ie":21,"lam":{"binderInfo":"default","body":20,"name":6,"type":3}}
        \\{"inductive":{"ctors":[{"cidx":0,"induct":1,"isUnsafe":false,"levelParams":[],"name":2,"numFields":0,"numParams":0,"type":1},{"cidx":1,"induct":1,"isUnsafe":false,"levelParams":[],"name":3,"numFields":0,"numParams":0,"type":1}],"recs":[{"all":[1],"isUnsafe":false,"k":false,"levelParams":[5],"name":4,"numIndices":0,"numMinors":2,"numMotives":1,"numParams":0,"rules":[{"ctor":2,"nfields":0,"rhs":18},{"ctor":3,"nfields":0,"rhs":21}],"type":15}],"types":[{"all":[1],"ctors":[2,3],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}
        \\{"in":10,"str":{"pre":0,"str":"boolRec"}}
        \\{"in":11,"str":{"pre":6,"str":"_@"}}
        \\{"in":12,"str":{"pre":11,"str":"Tutorial"}}
        \\{"in":13,"num":{"i":3772245136,"pre":12}}
        \\{"in":14,"str":{"pre":13,"str":"_hygCtx"}}
        \\{"in":15,"str":{"pre":14,"str":"_hyg"}}
        \\{"in":16,"num":{"i":16,"pre":15}}
        \\{"const":{"name":4,"us":[2]},"ie":22}
        \\{"app":{"arg":10,"fn":22},"ie":23}
        \\{"bvar":2,"ie":24}
        \\{"app":{"arg":24,"fn":23},"ie":25}
        \\{"app":{"arg":7,"fn":25},"ie":26}
        \\{"app":{"arg":4,"fn":26},"ie":27}
        \\{"ie":28,"lam":{"binderInfo":"default","body":27,"name":7,"type":1}}
        \\{"ie":29,"lam":{"binderInfo":"default","body":28,"name":9,"type":9}}
        \\{"ie":30,"lam":{"binderInfo":"default","body":29,"name":8,"type":6}}
        \\{"ie":31,"lam":{"binderInfo":"implicit","body":30,"name":16,"type":3}}
        \\{"def":{"all":[10],"hints":"opaque","levelParams":[5],"name":10,"safety":"safe","type":15,"value":31}}
        \\
    );
}

test "check accepts Eq and its K-like recursor" {
    try checkSource(meta_line ++
        \\{"in":1,"str":{"pre":0,"str":"Eq"}}
        \\{"in":2,"str":{"pre":0,"str":"u_1"}}
        \\{"il":1,"param":2}
        \\{"in":3,"str":{"pre":0,"str":"α"}}
        \\{"ie":0,"sort":1}
        \\{"in":4,"str":{"pre":0,"str":"a"}}
        \\{"in":5,"str":{"pre":4,"str":"_@"}}
        \\{"in":6,"str":{"pre":5,"str":"_internal"}}
        \\{"in":7,"str":{"pre":6,"str":"_hyg"}}
        \\{"in":8,"num":{"i":0,"pre":7}}
        \\{"bvar":0,"ie":1}
        \\{"bvar":1,"ie":2}
        \\{"ie":3,"sort":0}
        \\{"forallE":{"binderInfo":"default","body":3,"name":8,"type":2},"ie":4}
        \\{"forallE":{"binderInfo":"default","body":4,"name":8,"type":1},"ie":5}
        \\{"forallE":{"binderInfo":"implicit","body":5,"name":3,"type":0},"ie":6}
        \\{"in":9,"str":{"pre":1,"str":"refl"}}
        \\{"const":{"name":1,"us":[1]},"ie":7}
        \\{"app":{"arg":2,"fn":7},"ie":8}
        \\{"app":{"arg":1,"fn":8},"ie":9}
        \\{"app":{"arg":1,"fn":9},"ie":10}
        \\{"forallE":{"binderInfo":"default","body":10,"name":4,"type":1},"ie":11}
        \\{"forallE":{"binderInfo":"implicit","body":11,"name":3,"type":0},"ie":12}
        \\{"in":10,"str":{"pre":1,"str":"rec"}}
        \\{"in":11,"str":{"pre":0,"str":"u"}}
        \\{"il":2,"param":11}
        \\{"in":12,"str":{"pre":0,"str":"motive"}}
        \\{"in":13,"str":{"pre":0,"str":"t"}}
        \\{"bvar":2,"ie":13}
        \\{"app":{"arg":13,"fn":7},"ie":14}
        \\{"app":{"arg":2,"fn":14},"ie":15}
        \\{"app":{"arg":1,"fn":15},"ie":16}
        \\{"ie":17,"sort":2}
        \\{"forallE":{"binderInfo":"default","body":17,"name":13,"type":16},"ie":18}
        \\{"forallE":{"binderInfo":"default","body":18,"name":8,"type":2},"ie":19}
        \\{"in":14,"str":{"pre":0,"str":"refl"}}
        \\{"app":{"arg":2,"fn":1},"ie":20}
        \\{"const":{"name":9,"us":[1]},"ie":21}
        \\{"app":{"arg":13,"fn":21},"ie":22}
        \\{"app":{"arg":2,"fn":22},"ie":23}
        \\{"app":{"arg":23,"fn":20},"ie":24}
        \\{"bvar":3,"ie":25}
        \\{"bvar":4,"ie":26}
        \\{"app":{"arg":26,"fn":7},"ie":27}
        \\{"app":{"arg":25,"fn":27},"ie":28}
        \\{"app":{"arg":1,"fn":28},"ie":29}
        \\{"app":{"arg":2,"fn":25},"ie":30}
        \\{"app":{"arg":1,"fn":30},"ie":31}
        \\{"forallE":{"binderInfo":"default","body":31,"name":13,"type":29},"ie":32}
        \\{"forallE":{"binderInfo":"implicit","body":32,"name":8,"type":25},"ie":33}
        \\{"forallE":{"binderInfo":"default","body":33,"name":14,"type":24},"ie":34}
        \\{"forallE":{"binderInfo":"implicit","body":34,"name":12,"type":19},"ie":35}
        \\{"forallE":{"binderInfo":"implicit","body":35,"name":8,"type":1},"ie":36}
        \\{"forallE":{"binderInfo":"implicit","body":36,"name":3,"type":0},"ie":37}
        \\{"ie":38,"lam":{"binderInfo":"default","body":1,"name":14,"type":24}}
        \\{"ie":39,"lam":{"binderInfo":"default","body":38,"name":12,"type":19}}
        \\{"ie":40,"lam":{"binderInfo":"default","body":39,"name":8,"type":1}}
        \\{"ie":41,"lam":{"binderInfo":"implicit","body":40,"name":3,"type":0}}
        \\{"inductive":{"ctors":[{"cidx":0,"induct":1,"isUnsafe":false,"levelParams":[2],"name":9,"numFields":0,"numParams":2,"type":12}],"recs":[{"all":[1],"isUnsafe":false,"k":true,"levelParams":[11,2],"name":10,"numIndices":1,"numMinors":1,"numMotives":1,"numParams":2,"rules":[{"ctor":9,"nfields":0,"rhs":41}],"type":37}],"types":[{"all":[1],"ctors":[9],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[2],"name":1,"numIndices":1,"numNested":0,"numParams":2,"type":6}]}}
        \\{"in":15,"str":{"pre":0,"str":"eqRec"}}
        \\{"const":{"name":10,"us":[2,1]},"ie":42}
        \\{"def":{"all":[15],"hints":"opaque","levelParams":[11,2],"name":15,"safety":"safe","type":37,"value":42}}
        \\
    );
}

test "check rejects a negative occurrence in a field" {
    // inductive indNeg | mk : (indNeg -> indNeg) -> indNeg
    try std.testing.expectError(error.Invalid, checkSource(meta_line ++
        \\{"in":1,"str":{"pre":0,"str":"indNeg"}}
        \\{"il":1,"succ":0}
        \\{"ie":0,"sort":1}
        \\{"in":2,"str":{"pre":1,"str":"mk"}}
        \\{"in":3,"str":{"pre":0,"str":"x"}}
        \\{"const":{"name":1,"us":[]},"ie":1}
        \\{"forallE":{"binderInfo":"default","body":1,"name":3,"type":1},"ie":2}
        \\{"forallE":{"binderInfo":"default","body":1,"name":3,"type":2},"ie":3}
        \\{"in":4,"str":{"pre":1,"str":"rec"}}
        \\{"ie":4,"sort":0}
        \\{"inductive":{"ctors":[{"cidx":0,"induct":1,"isUnsafe":false,"levelParams":[],"name":2,"numFields":1,"numParams":0,"type":3}],"recs":[{"all":[1],"isUnsafe":false,"k":false,"levelParams":[],"name":4,"numIndices":0,"numMinors":0,"numMotives":0,"numParams":0,"rules":[],"type":4}],"types":[{"all":[1],"ctors":[2],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}
        \\
    ));
}

test "check rejects a field in a larger universe than the type" {
    // inductive T : Type | mk : Type -> T
    try std.testing.expectError(error.Invalid, checkSource(meta_line ++
        \\{"in":1,"str":{"pre":0,"str":"typeWithTooHighTypeField"}}
        \\{"il":1,"succ":0}
        \\{"ie":0,"sort":1}
        \\{"in":2,"str":{"pre":1,"str":"mk"}}
        \\{"in":3,"str":{"pre":0,"str":"x"}}
        \\{"const":{"name":1,"us":[]},"ie":1}
        \\{"forallE":{"binderInfo":"default","body":1,"name":3,"type":0},"ie":2}
        \\{"in":4,"str":{"pre":1,"str":"rec"}}
        \\{"ie":3,"sort":0}
        \\{"inductive":{"ctors":[{"cidx":0,"induct":1,"isUnsafe":false,"levelParams":[],"name":2,"numFields":1,"numParams":0,"type":2}],"recs":[{"all":[1],"isUnsafe":false,"k":false,"levelParams":[],"name":4,"numIndices":0,"numMinors":0,"numMotives":0,"numParams":0,"rules":[],"type":3}],"types":[{"all":[1],"ctors":[2],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}
        \\
    ));
}
