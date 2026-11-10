#!/usr/bin/env python3
"""Forbidden-construct lint for project-owned Lean files (YangMillsGlobal campaign).

Runs on code with comments and strings masked (reusing the frozen-anchor
checker's lexer) and matches ANYWHERE on a line, per the landing-guard rules:

- metaprogramming / elaborator definitions: elab, elab_rules, macro,
  macro_rules, syntax, notation-free run commands (run_cmd, run_elab,
  run_meta, run_tac, by_elab), addDecl, and elaborator-registering attributes;
- option overrides: any `set_option` of maxHeartbeats, synthInstance.*,
  maxRecDepth, or debug.*;
- trust escapes: axiom/constant commands, implemented_by, extern,
  unsafe, native_decide, Lean.ofReduceBool, Lean.trustCompiler.

`sorry`/`admit` placement is enforced separately by check_frozen_anchors.py.
Fix a false positive by narrowing a pattern, never by allow-listing a real use.
Exit 0 and print `FORBIDDEN-LINT OK` only when clean.
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_frozen_anchors import Guard  # noqa: E402

PATTERNS: list[tuple[str, re.Pattern[str]]] = [
    ("elaborator/macro command", re.compile(
        r"(?<![\w'.])(?:elab|elab_rules|macro|macro_rules|syntax|declare_syntax_cat)(?![\w'!?])")),
    ("run command", re.compile(r"(?<![\w'.])(?:run_cmd|run_elab|run_meta|run_tac|by_elab)(?![\w'!?])")),
    ("addDecl", re.compile(r"(?<![\w'])addDecl(?![\w'])")),
    ("elaborator attribute", re.compile(
        r"(?:@\[|attribute\s*\[)[^\]]*(?<![\w'.])(?:command_elab|term_elab|tactic|macro|builtin_\w+)(?![\w'])")),
    ("option override", re.compile(
        r"set_option\s+(?:maxHeartbeats|synthInstance\.\w+|maxRecDepth|debug\.\w+|"
        r"backward\.\w+|pp\.proofs\.threshold\s+0|trace\.\w+)")),
    ("trust escape", re.compile(
        r"(?<![\w'.])(?:axiom|constant|implemented_by|extern|unsafe|native_decide|ofReduceBool|"
        r"trustCompiler|opaque)(?![\w'])")),
]


def project_files(root: Path) -> list[Path]:
    return sorted(p for p in root.rglob("*.lean")
                  if ".lake" not in p.parts and ".git" not in p.parts and p.name != "lakefile.lean")


def main() -> int:
    root = Path(sys.argv[1] if len(sys.argv) > 1 else ".").resolve()
    errors: list[str] = []
    files = project_files(root)
    for path in files:
        code = Guard.code_mask(path.read_bytes().decode("utf-8"))
        for lineno, line in enumerate(code.splitlines(), 1):
            for label, pattern in PATTERNS:
                if pattern.search(line):
                    errors.append(f"{path.relative_to(root)}:{lineno}: {label}: {line.strip()[:120]}")
    if errors:
        print("FORBIDDEN-LINT FAILED:", file=sys.stderr)
        for error in errors:
            print(f"- {error}", file=sys.stderr)
        return 1
    print(f"FORBIDDEN-LINT OK ({len(files)} files)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
