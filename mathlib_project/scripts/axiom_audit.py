#!/usr/bin/env python3
"""Axiom audit of every manifest export (YangMillsGlobal campaign).

Writes an UNTRACKED probe file to a fresh temporary directory, runs
`lake env lean` on it, and parses `#print axioms` output.  Rules:

- allowed axioms everywhere: propext, Classical.choice, Quot.sound;
- a SEALED theorem, every definition, and every provider export of a SEALED
  theorem must depend on no other axiom (in particular no `sorryAx`);
- a DRAFT_SORRY theorem is expected to depend on `sorryAx`; it is reported as
  FROZEN_UNPROVED and never counted as proved.

This is an axiom report, not a kernel check: run scripts/kernel_replay.sh too.
Exit 0 and print `AXIOM-AUDIT OK` only when every rule holds.
"""
from __future__ import annotations

import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def main() -> int:
    root = Path(sys.argv[1] if len(sys.argv) > 1 else ".").resolve()
    manifest = json.loads((root / "frozen-anchors.json").read_text(encoding="utf-8"))
    targets: list[tuple[str, str, str]] = []  # (export, module, state)
    for anchor in manifest["anchors"]:
        module = anchor["path"][:-len(".lean")].replace("/", ".")
        targets.append((anchor["export"], module, anchor["state"] if anchor["kind"] == "theorem" else "DEFINITION"))
        for companion in anchor.get("companion_instances", []):  # YangMillsGlobal patch (2026-11-13)
            targets.append((companion, module, "DEFINITION"))
        if anchor["kind"] == "theorem" and anchor["state"] == "SEALED":
            impl = anchor["implementation"]
            targets.append((impl["export"], impl["module"], "PROVIDER_OF_SEALED"))
    modules = sorted({module for _, module, _ in targets})
    probe = "\n".join([f"import {m}" for m in modules] + [""] +
                      [f"#print axioms {export}" for export, _, _ in targets]) + "\n"
    with tempfile.TemporaryDirectory(prefix="ymg-axioms-") as tmp:
        path = Path(tmp) / "AxiomProbe.lean"
        path.write_text(probe, encoding="utf-8")
        result = subprocess.run(["nice", "-n", "5", "lake", "env", "lean", str(path)],
                                cwd=root, capture_output=True, text=True)
    output = result.stdout + result.stderr
    if result.returncode != 0:
        print(output, file=sys.stderr)
        print("AXIOM-AUDIT FAILED: probe did not elaborate", file=sys.stderr)
        return 1
    blocks = re.split(r"(?=^'[^']+' (?:depends on axioms|does not depend on any axioms))", output, flags=re.M)
    found: dict[str, set[str]] = {}
    for block in blocks:
        head = re.match(r"^'([^']+)' (depends on axioms: \[(.*?)\]|does not depend on any axioms)", block, re.S)
        if head:
            axioms = set() if head.group(3) is None else {a.strip() for a in head.group(3).split(",") if a.strip()}
            found[head.group(1)] = axioms
    errors: list[str] = []
    for export, module, state in targets:
        if export not in found:
            errors.append(f"{export}: no #print axioms output")
            continue
        axioms = found[export]
        extra = axioms - STANDARD
        if state == "DRAFT_SORRY":
            note = "FROZEN_UNPROVED (sorryAx expected)" if "sorryAx" in axioms else "DRAFT without sorryAx?"
            extra -= {"sorryAx"}
            print(f"{export} [{state}]: {sorted(axioms)} -> {note}")
        else:
            print(f"{export} [{state}]: {sorted(axioms)}")
        if extra:
            errors.append(f"{export} [{state}]: non-standard axioms {sorted(extra)}")
    if errors:
        print("AXIOM-AUDIT FAILED:", file=sys.stderr)
        for error in errors:
            print(f"- {error}", file=sys.stderr)
        return 1
    print("AXIOM-AUDIT OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
