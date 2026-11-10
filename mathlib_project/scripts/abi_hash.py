#!/usr/bin/env python3
"""Elaborated-ABI hash of a declaration (YangMillsGlobal campaign).

ABI hash := sha256 of the UTF-8 output of

    set_option pp.all true in
    #check @<export>

run on an untracked temporary file that imports <module>, after removing the
temporary file's path prefix from Lean's message. `pp.all` prints the fully
explicit elaborated type (implicit arguments, instances, universe levels,
coercions), so any change to the type — including through a definition's
elaborated form — changes the hash, while proof bodies do not enter it.

Usage: python3 scripts/abi_hash.py <Module.Name> <Fully.Qualified.Export>
"""
from __future__ import annotations

import hashlib
import subprocess
import sys
import tempfile
from pathlib import Path


def main() -> int:
    if len(sys.argv) != 3:
        print(__doc__, file=sys.stderr)
        return 2
    module, export = sys.argv[1], sys.argv[2]
    root = Path(__file__).resolve().parent.parent
    with tempfile.TemporaryDirectory(prefix="ymg-abi-") as tmp:
        probe = Path(tmp) / "AbiProbe.lean"
        probe.write_text(f"import {module}\n\nset_option pp.all true in\n#check @{export}\n", encoding="utf-8")
        result = subprocess.run(["nice", "-n", "5", "lake", "env", "lean", str(probe)],
                                cwd=root, capture_output=True, text=True)
        output = (result.stdout + result.stderr).replace(str(probe), "<probe>")
    if result.returncode != 0 or "error" in output:
        print(output, file=sys.stderr)
        print("ABI-HASH FAILED", file=sys.stderr)
        return 1
    print(hashlib.sha256(output.encode("utf-8")).hexdigest())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
