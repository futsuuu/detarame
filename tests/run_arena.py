#!/usr/bin/env python3
"""Run the checker over an extracted Arena test tarball.

Usage:
    curl -O https://arena.lean-lang.org/lean-arena-tests.tar.gz
    tar xzf lean-arena-tests.tar.gz -d /tmp/arena-tests
    python3 tests/run_arena.py /tmp/arena-tests [path-to-binary]

Reports accept / reject / decline / crash per expected outcome.
A wrong accept (bad test accepted) is the one result that must never
happen; it is listed first and makes the script exit non-zero.
"""

import subprocess
import sys
from pathlib import Path

VERDICTS = {0: "accept", 1: "reject", 2: "decline"}


def main() -> int:
    root = Path(sys.argv[1])
    binary = sys.argv[2] if len(sys.argv) > 2 else "zig-out/bin/detarame"

    counts = {}
    wrong_accepts = []
    crashes = []
    for expected in ("good", "bad"):
        for path in sorted((root / expected).rglob("*.ndjson")):
            proc = subprocess.run(
                [binary, str(path)], capture_output=True, timeout=120
            )
            verdict = VERDICTS.get(proc.returncode, f"crash({proc.returncode})")
            counts[(expected, verdict)] = counts.get((expected, verdict), 0) + 1
            if expected == "bad" and verdict == "accept":
                wrong_accepts.append(str(path))
            if verdict.startswith("crash"):
                crashes.append((str(path), proc.stderr.decode(errors="replace")[:200]))

    for expected in ("good", "bad"):
        row = {v: counts.get((expected, v), 0) for v in ("accept", "reject", "decline")}
        crash = sum(c for (e, v), c in counts.items() if e == expected and v.startswith("crash"))
        print(f"{expected}: accept={row['accept']} reject={row['reject']} "
              f"decline={row['decline']} crash={crash}")
    for path in wrong_accepts:
        print(f"WRONG ACCEPT: {path}")
    for path, err in crashes:
        print(f"CRASH: {path}: {err}")
    return 1 if wrong_accepts or crashes else 0


if __name__ == "__main__":
    sys.exit(main())
