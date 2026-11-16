#!/usr/bin/env python3
"""Project modules in the root module's import closure, as Lean loads them (ruling R-019).

Used by `scripts/kernel_replay.sh`, whose single `leanchecker --fresh` replay covers
exactly this closure; every other project module gets the per-module replay. The
closure is taken from Lean itself, not from parsing sources: a probe file in a fresh
temporary directory imports the root module and prints the environment's
`header.moduleNames` (the modules a fresh replay of the root loads).

It also fails unless every SEALED anchor of `frozen-anchors.json` is in this closure
(Lean's view, independent of the guard's lexical reading of imports).

Usage: python3 scripts/root_closure.py [--root-module YangMillsGlobal]
Prints `PROJECT <module>` lines, then `ROOT-CLOSURE OK …`. Any failure exits nonzero.
"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PROBE = """import {root}

open Lean in
#eval show CoreM Unit from do
  for m in (← getEnv).header.moduleNames do
    IO.println s!"MODULE\\t{{m}}"
"""


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root-module", default="YangMillsGlobal")
    parser.add_argument("--manifest", type=Path, default=ROOT / "frozen-anchors.json")
    args = parser.parse_args()
    project = args.root_module.split(".")[0]
    with tempfile.TemporaryDirectory(prefix="ymg-closure-") as tmp:
        probe = Path(tmp) / "ClosureProbe.lean"
        probe.write_text(PROBE.format(root=args.root_module), encoding="utf-8")
        result = subprocess.run(["nice", "-n", "5", "lake", "env", "lean", str(probe)],
                                cwd=ROOT, capture_output=True, text=True)
    if result.returncode != 0:
        print(result.stdout + result.stderr, file=sys.stderr)
        print("ROOT-CLOSURE FAILED: probe did not elaborate", file=sys.stderr)
        return 1
    names = [line.split("\t", 1)[1] for line in result.stdout.splitlines() if line.startswith("MODULE\t")]
    ours = sorted(n for n in names if n == project or n.startswith(project + "."))
    if args.root_module not in ours or len(set(names)) != len(names):
        print(result.stdout, file=sys.stderr)
        print("ROOT-CLOSURE FAILED: root module missing or duplicate modules", file=sys.stderr)
        return 1
    for name in ours:
        print(f"PROJECT {name}")
    # Lean's closure is the authority: every SEALED anchor (theorem or definition) must be in
    # it, independently of the guard's lexical reading of imports (guard rule 1).
    manifest = json.loads(args.manifest.read_text(encoding="utf-8"))
    sealed = [a for a in manifest["anchors"] if a.get("state") == "SEALED"]
    outside = sorted(a["id"] for a in sealed
                     if a["path"].removesuffix(".lean").replace("/", ".") not in ours)
    if outside:
        print(f"ROOT-CLOSURE FAILED: SEALED anchors outside the root closure: {', '.join(outside)}",
              file=sys.stderr)
        return 1
    print(f"ROOT-CLOSURE OK {len(ours)} project modules, {len(names) - len(ours)} external;"
          f" all {len(sealed)} SEALED anchors inside")
    return 0


if __name__ == "__main__":
    sys.exit(main())
