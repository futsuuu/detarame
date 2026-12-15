//! Lean Kernel Arena checker entry point.
//!
//! Usage: detarame [--stats] <export.ndjson>
//!
//! Exit codes follow the Arena contract:
//!   0  accept   - every declaration checked
//!   1  reject   - the input is invalid
//!   2  decline  - well-formed input this checker cannot handle,
//!                 or a resource limit was hit

const std = @import("std");
const lean4export = @import("lean4export.zig");
const checker = @import("checker.zig");

pub fn main(init: std.process.Init) void {
    const alloc = init.arena.allocator();
    const args = init.minimal.args.toSlice(alloc) catch
        std.process.exit(2);

    var stats = false;
    var path: ?[]const u8 = null;
    for (args[1..]) |arg| {
        if (std.mem.eql(u8, arg, "--stats")) {
            stats = true;
        } else if (path == null) {
            path = arg;
        } else {
            std.debug.print("usage: detarame [--stats] <export.ndjson>\n", .{});
            std.process.exit(2);
        }
    }
    const file_path = path orelse {
        std.debug.print("usage: detarame [--stats] <export.ndjson>\n", .{});
        std.process.exit(2);
    };

    const src = std.Io.Dir.cwd().readFileAlloc(
        init.io,
        file_path,
        alloc,
        .limited(8 * 1024 * 1024 * 1024),
    ) catch |err| {
        std.debug.print("decline: cannot read input: {s}\n", .{@errorName(err)});
        std.process.exit(2);
    };

    const environment = lean4export.parse(alloc, src) catch |err| switch (err) {
        error.Invalid => {
            std.debug.print("reject: invalid export\n", .{});
            std.process.exit(1);
        },
        error.Unsupported => {
            std.debug.print("decline: unsupported export feature\n", .{});
            std.process.exit(2);
        },
        error.OutOfMemory => {
            std.debug.print("decline: out of memory\n", .{});
            std.process.exit(2);
        },
    };

    if (stats) {
        std.debug.print(
            "format={s} lean={s} names={d} levels={d} expressions={d} declarations={d} " ++
                "(axiom={d} definition={d} theorem={d} opaque={d} quotient={d} inductive={d})\n",
            .{
                environment.format_version,
                environment.lean_version,
                environment.names.len,
                environment.levels.len,
                environment.expressions.len,
                environment.declarations.len,
                environment.declarationCount(.axiom),
                environment.declarationCount(.definition),
                environment.declarationCount(.theorem),
                environment.declarationCount(.@"opaque"),
                environment.declarationCount(.quotient),
                environment.declarationCount(.inductive),
            },
        );
    }

    checker.check(alloc, &environment) catch |err| switch (err) {
        error.Invalid => {
            std.debug.print("reject: type checking failed\n", .{});
            std.process.exit(1);
        },
        error.Unsupported => {
            std.debug.print("decline: unsupported feature\n", .{});
            std.process.exit(2);
        },
        error.OutOfMemory => {
            std.debug.print("decline: out of memory\n", .{});
            std.process.exit(2);
        },
    };
    std.process.exit(0);
}

test {
    _ = @import("environment.zig");
    _ = @import("lean4export.zig");
    _ = @import("budget.zig");
    _ = @import("levels.zig");
    _ = @import("terms.zig");
    _ = @import("checker.zig");
}
