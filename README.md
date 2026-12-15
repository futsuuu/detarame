# detarame

An independent Lean 4 kernel checker written in Zig, aimed at the
[Lean Kernel Arena](https://arena.lean-lang.org/).

Design corner: struct-of-arrays term tables addressed by `u32` handles,
arena allocation only (no GC, no per-term heap objects), typed
`std.json` parsing against a comptime schema, and explicit resource
limits.
Anything the checker cannot decide is declined (exit 2), never accepted:
under the Arena scoring a wrong accept is far worse than a decline.

## Status

Milestones 1-2 (parser + tables, type-checking core) done:

- Parses lean4export NDJSON (format 3.1.0) with `std.json` typed
  parsing (the `Line` struct in `src/export.zig` is the schema) into
  SoA tables for names, levels and expressions; declarations are
  recorded with their level parameters and type/value expression
  slots. Each line is parsed into a scratch arena reset per line, and
  unescaped strings stay as slices into the input.
- Structural validation: duplicate table indices, dangling references,
  duplicate universe parameters, and declaration name collisions
  (including renamed duplicates) are rejected.
- Unknown shapes are declined, not silently ignored.
- Type checking (`src/checker.zig`): axiom / def / thm / opaque over
  sort / const / app / lam / forall / let, universe levels with a
  decision procedure for `max`/`imax` equality, beta/delta/zeta
  reduction, eta and proof irrelevance. Terms are hash-consed;
  substitution and whnf are memoized; fuel and depth limits turn
  non-terminating inputs into declines. Unsafe/partial declarations
  are recorded but not checked, and safe declarations may not
  reference them. Inductive/quotient declarations, projections and
  Nat/String literals are declined for now.
- Against the Arena test tarball (140 good / 98 bad): good = 31 accept
  + 109 decline, bad = 19 reject + 79 decline, no crashes, no wrong
  accepts, no wrong rejects. The tutorial sequence is accepted up to
  the first inductive test.

Next milestones follow the Arena tutorial order: inductives and
recursors, projections, K / quotients, Nat/String literals, then
Init, Std, Mathlib.

## Build and run

Requires Zig 0.16.0 (the version in the Arena's Nix dev shell,
nixpkgs `nixos-26.05`).

```sh
zig build -Doptimize=ReleaseFast
./zig-out/bin/detarame [--stats] <export.ndjson>
echo $?   # 0 accept, 1 reject, 2 decline
zig build test
```

## Arena tests

```sh
curl -O https://arena.lean-lang.org/lean-arena-tests.tar.gz
mkdir -p /tmp/arena-tests && tar xzf lean-arena-tests.tar.gz -C /tmp/arena-tests
python3 tests/run_arena.py /tmp/arena-tests
```

## Submitting to the Arena

`arena/detarame.yaml` is the checker definition template. Zig is not
yet in the Arena's language list, so the submission PR also needs:

- `"zig"` added to the `language` enum in `schemas/checker.json`
- `"zig": ("Zig", "zig.svg")` added to `LANGUAGES` in `lka.py`
- a Zig logo at `templates/static/lang/zig.svg`

The Arena dev shell already provides `zig`, so the build command needs
no extra toolchain setup.
