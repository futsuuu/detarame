// Throwaway benchmark: export.parse (std.json typed + node graph) vs typed-only vs dynamic Value.
// Usage: zig build-exe -O ReleaseFast bench_json.zig -- <mode> <file> <iters>
//   mode = export | typed | value
const std = @import("std");
const lean4export = @import("src/lean4export.zig");

const NameStr = struct { pre: u32, str: []const u8 };
const NameNum = struct { pre: u32, i: u32 };
const Const = struct { name: u32, us: []const u32 };
const App = struct { @"fn": u32, arg: u32 };
const Binder = struct {
    name: u32,
    type: u32,
    body: u32,
    binderInfo: enum { default, implicit, strictImplicit, instImplicit },
};
const Let = struct { name: u32, type: u32, value: u32, body: u32, nondep: bool };
const Proj = struct { typeName: u32, idx: u32, @"struct": u32 };
const Mdata = struct { expr: u32, data: std.json.Value };
const Axiom = struct { name: u32, levelParams: []const u32, type: u32, isUnsafe: bool };
const Def = struct {
    name: u32,
    levelParams: []const u32,
    type: u32,
    value: u32,
    hints: std.json.Value,
    safety: enum { unsafe, safe, partial },
    all: []const u32,
};
const Thm = struct { name: u32, levelParams: []const u32, type: u32, value: u32, all: []const u32 };
const Opaque = struct {
    name: u32,
    levelParams: []const u32,
    type: u32,
    value: u32,
    isUnsafe: bool,
    all: []const u32,
};
const Quot = struct {
    name: u32,
    levelParams: []const u32,
    type: u32,
    kind: enum { type, ctor, lift, ind },
};
const IndType = struct {
    name: u32,
    levelParams: []const u32,
    type: u32,
    numParams: u32,
    numIndices: u32,
    all: []const u32,
    ctors: []const u32,
    numNested: u32,
    isRec: bool,
    isUnsafe: bool,
    isReflexive: bool,
};
const Ctor = struct {
    name: u32,
    levelParams: []const u32,
    type: u32,
    induct: u32,
    cidx: u32,
    numParams: u32,
    numFields: u32,
    isUnsafe: bool,
};
const Rule = struct { ctor: u32, nfields: u32, rhs: u32 };
const Rec = struct {
    name: u32,
    levelParams: []const u32,
    type: u32,
    all: []const u32,
    numParams: u32,
    numIndices: u32,
    numMotives: u32,
    numMinors: u32,
    rules: []const Rule,
    k: bool,
    isUnsafe: bool,
};
const Inductive = struct {
    types: []const IndType,
    ctors: []const Ctor,
    recs: []const Rec,
};
const Meta = struct {
    exporter: struct { name: []const u8, version: []const u8 },
    format: struct { version: []const u8 },
    lean: struct { githash: []const u8, version: []const u8 },
};

// Ordered roughly by frequency in real exports: std.json dispatches
// struct fields by linear scan in declaration order.
const Line = struct {
    ie: ?u32 = null,
    app: ?App = null,
    lam: ?Binder = null,
    in: ?u32 = null,
    forallE: ?Binder = null,
    str: ?NameStr = null,
    num: ?NameNum = null,
    @"const": ?Const = null,
    bvar: ?u32 = null,
    def: ?Def = null,
    thm: ?Thm = null,
    letE: ?Let = null,
    inductive: ?Inductive = null,
    proj: ?Proj = null,
    il: ?u32 = null,
    sort: ?u32 = null,
    natVal: ?[]const u8 = null,
    succ: ?u32 = null,
    param: ?u32 = null,
    max: ?[2]u32 = null,
    strVal: ?[]const u8 = null,
    imax: ?[2]u32 = null,
    quot: ?Quot = null,
    axiom: ?Axiom = null,
    @"opaque": ?Opaque = null,
    mdata: ?Mdata = null,
    meta: ?Meta = null,
};

pub fn main(init: std.process.Init) !void {
    const alloc = init.arena.allocator();
    const args = try init.minimal.args.toSlice(alloc);
    const mode = args[1];
    const src = try std.Io.Dir.cwd().readFileAlloc(init.io, args[2], alloc, .limited(1 << 31));
    const iters = try std.fmt.parseInt(usize, args[3], 10);

    var total: usize = 0;
    for (0..iters) |_| {
        var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
        defer arena.deinit();
        const a = arena.allocator();
        if (std.mem.eql(u8, mode, "export")) {
            const env = try lean4export.parse(a, src);
            total += env.exprs.len + env.decls.len;
        } else if (std.mem.eql(u8, mode, "typed")) {
            var lines = std.mem.splitScalar(u8, src, '\n');
            while (lines.next()) |line| {
                if (line.len == 0) continue;
                const v = try std.json.parseFromSliceLeaky(Line, a, line, .{});
                total += @intFromBool(v.app != null) + @intFromBool(v.def != null);
            }
        } else if (std.mem.eql(u8, mode, "value")) {
            var lines = std.mem.splitScalar(u8, src, '\n');
            while (lines.next()) |line| {
                if (line.len == 0) continue;
                const v = try std.json.parseFromSliceLeaky(std.json.Value, a, line, .{});
                total += v.object.count();
            }
        } else return error.UnknownMode;
    }
    std.debug.print("{s}: total={d}\n", .{ mode, total });
}
