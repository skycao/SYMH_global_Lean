#!/usr/bin/env python3
"""Mutation suite for the frozen-anchor guard, forbidden lint and module checker.

Every mutation runs on a throwaway copy of the Lean sources, manifest and
scripts (never on the working tree). A mutation marked PASS must be accepted;
every other mutation must be rejected, and the test records which layer caught
it. Run after any change to these checkers. Exit 0 and print `GUARD-TESTS OK`
only when all behave.
Draft cases rebuild the DRAFT_SORRY baseline of `gronwall_v1` in the copy.
"""
from __future__ import annotations

import hashlib
import json
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Callable

SRC = Path(__file__).resolve().parent.parent
F = "YangMillsGlobal/Frozen/Prelim/Gronwall.lean"
P = "YangMillsGlobal/Proofs/Prelim/Gronwall.lean"
E = "YangMillsGlobal.Proofs.gronwall"
ARGS = "T f a b hf_nonneg ha_nonneg hb_nonneg ha hf hb h"
IMPORT = re.compile(r"(?m)^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z_][A-Za-z0-9_.]*)\s*$")
ROOT_IMPORT = "public import YangMillsGlobal.Frozen.Prelim.Gronwall\n"


def copy(draft: bool = True) -> Path:
    """Copy the tree; with draft=True rebuild the DRAFT_SORRY baseline of gronwall_v1.

    The prefix/suffix hashes are unchanged by sealing, so restoring the body to
    `by sorry` and the state to DRAFT_SORRY reproduces the approved draft exactly.
    """
    d = Path(tempfile.mkdtemp(prefix="ymg-guard-"))
    for p in ["frozen-anchors.json", "YangMillsGlobal.lean", "YangMillsGlobal", "scripts"]:
        (shutil.copytree if (SRC / p).is_dir() else shutil.copy)(SRC / p, d / p)
    if draft:
        text = (d / F).read_text(encoding="utf-8")
        start = text.index("\n", text.index("FROZEN_ANCHOR_PROOF_BEGIN")) + 1
        end = text.rfind("\n", 0, text.index("FROZEN_ANCHOR_PROOF_END")) + 1
        (d / F).write_text(text[:start] + "  by sorry\n" + text[end:], encoding="utf-8")
        provider = (d / P).read_text(encoding="utf-8")
        cut = provider.index("theorem gronwall") if "theorem gronwall" in provider else None
        if cut is not None:  # drop the real provider proof: the seal cases install a stand-in
            (d / P).write_text(provider[:cut] + "end YangMillsGlobal.Proofs\n\nend\n", encoding="utf-8")
        manifest = json.loads((d / "frozen-anchors.json").read_text())
        manifest["anchors"][0]["state"] = "DRAFT_SORRY"
        (d / "frozen-anchors.json").write_text(json.dumps(manifest))
        # A draft may not be imported by the root; per the R-019 freeze recipe the root imports
        # the draft statement's external (Mathlib) imports instead.
        external = "".join(f"public import {m}\n" for m in IMPORT.findall((d / F).read_text(encoding="utf-8"))
                           if not m.startswith("YangMillsGlobal."))
        root = (d / "YangMillsGlobal.lean").read_text(encoding="utf-8")
        (d / "YangMillsGlobal.lean").write_text(
            root.replace("public import YangMillsGlobal.Frozen.Prelim.Gronwall\n", external), encoding="utf-8")
    return d


def guard(d: Path) -> tuple[bool, str]:
    r = subprocess.run([sys.executable, "scripts/check_frozen_anchors.py", "--root", ".",
                        "--manifest", "frozen-anchors.json"], cwd=d, capture_output=True, text=True)
    out = (r.stdout + r.stderr).strip().splitlines()
    return r.returncode == 0 and "FROZEN-ANCHOR GUARD OK" in out[-1], (out[1] if len(out) > 1 else out[-1])


def lint(d: Path) -> tuple[bool, str]:
    r = subprocess.run([sys.executable, "scripts/lint_forbidden.py", "."], cwd=d, capture_output=True, text=True)
    out = (r.stdout + r.stderr).strip().splitlines()
    return r.returncode == 0 and "FORBIDDEN-LINT OK" in out[0], (out[1] if len(out) > 1 else out[-1])


def modules(d: Path) -> tuple[bool, str]:
    r = subprocess.run([sys.executable, "scripts/check_lean_modules.py"],
                       cwd=d, capture_output=True, text=True)
    out = (r.stdout + r.stderr).strip().splitlines()
    return r.returncode == 0 and "check_lean_modules: PASS" in out[0], (out[1] if len(out) > 1 else out[-1])


def edit(path: str, old: str, new: str) -> Callable[[Path], None]:
    def go(d: Path) -> None:
        text = (d / path).read_text(encoding="utf-8")
        assert old in text, (path, old)
        (d / path).write_text(text.replace(old, new, 1), encoding="utf-8")
    return go


def write(path: str, text: str) -> Callable[[Path], None]:
    return lambda d: (d / path).write_text(text, encoding="utf-8")


def seal(body: str) -> Callable[[Path], None]:
    """Seal the draft and, as the seal recipe requires, re-export it from the root."""
    def go(d: Path) -> None:
        edit(F, "  by sorry\n", "  " + body + "\n")(d)
        edit(P, "namespace YangMillsGlobal.Proofs\n", "namespace YangMillsGlobal.Proofs\n\ntheorem gronwall : True := trivial\n")(d)
        edit("YangMillsGlobal.lean", "module\n", "module\n\n" + ROOT_IMPORT)(d)
        manifest = json.loads((d / "frozen-anchors.json").read_text())
        manifest["anchors"][0]["state"] = "SEALED"
        (d / "frozen-anchors.json").write_text(json.dumps(manifest))
    return go


def reprefix(d: Path) -> None:
    """Record the edited draft's new prefix hash (simulates an approved successor statement),
    so that a case exercises the root-closure rules rather than plain prefix drift."""
    text = (d / F).read_text(encoding="utf-8")
    start = text.index("\n", text.index("FROZEN_ANCHOR_PROOF_BEGIN")) + 1
    manifest = json.loads((d / "frozen-anchors.json").read_text())
    manifest["anchors"][0]["prefix_sha256"] = hashlib.sha256(text[:start].encode("utf-8")).hexdigest()
    (d / "frozen-anchors.json").write_text(json.dumps(manifest))


GI = "import YangMillsGlobal.Proofs.Prelim.Gronwall\n"


def draft_import(module: str) -> Callable[[Path], None]:
    return both(edit(F, GI, f"public import {module}\n" + GI), reprefix)


T2 = "YangMillsGlobal/Frozen/Setting/Torus2.lean"
YS = "YangMillsGlobal/Frozen/Setting/YMHSetting.lean"
OF = "YangMillsGlobal/Frozen/Setting/OneFormVal.lean"


def rehash(path: str) -> Callable[[Path], None]:
    """Record the edited file's new hash in the manifest (simulates an approved successor),
    so that a case exercises the declaration rules rather than plain hash drift."""
    def go(d: Path) -> None:
        digest = hashlib.sha256((d / path).read_bytes()).hexdigest()
        manifest = json.loads((d / "frozen-anchors.json").read_text())
        for anchor in manifest["anchors"]:
            if anchor["path"] == path:
                anchor["full_file_sha256"] = digest
            for entry in anchor.get("definition_closure", []):
                if entry["path"] == path:
                    entry["sha256"] = digest
        (d / "frozen-anchors.json").write_text(json.dumps(manifest))
    return go


def both(*steps: Callable[[Path], None]) -> Callable[[Path], None]:
    def go(d: Path) -> None:
        for step in steps:
            step(d)
    return go


def sealed_definition_root_probe(imported: bool) -> Callable[[Path], None]:
    """Install a sealed definition whose root reachability is controlled by the test."""
    module = "YangMillsGlobal.Frozen.Setting.GuardRootProbe"
    path = module.replace(".", "/") + ".lean"
    text = ("module\n\n@[expose] public section\n\nnamespace YangMillsGlobal\n\n"
            "def guardRootProbe : Nat := 0\n\nend YangMillsGlobal\n\nend\n")
    digest = hashlib.sha256(text.encode("utf-8")).hexdigest()

    def go(d: Path) -> None:
        (d / path).write_text(text, encoding="utf-8")
        manifest_path = d / "frozen-anchors.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["anchors"].append({
            "id": "test_guardRootProbe_v1",
            "kind": "definition",
            "author_approval": {
                "approved_by": "test fixture", "approved_at": "test fixture",
                "approval_ref": "test fixture", "approval_version": "1",
            },
            "source": {"revision": "test fixture", "range": "test fixture"},
            "contract": {"id": "test:guard-root-probe", "version": "1"},
            "path": path,
            "export": "YangMillsGlobal.guardRootProbe",
            "split_policy": {
                "source_group": "test:guard-root-probe", "mode": "NOT_SPLIT",
                "ruling_ref": "test fixture",
            },
            "abi_sha256": digest,
            "definition_closure": [],
            "state": "SEALED",
            "full_file_sha256": digest,
        })
        manifest_path.write_text(json.dumps(manifest), encoding="utf-8")
        if imported:
            edit("YangMillsGlobal.lean", "module\n", f"module\n\npublic import {module}\n")(d)

    return go


def anchor_edit(anchor_id: str, change: Callable[[dict], None]) -> Callable[[Path], None]:
    def go(d: Path) -> None:
        manifest = json.loads((d / "frozen-anchors.json").read_text())
        change(next(a for a in manifest["anchors"] if a["id"] == anchor_id))
        (d / "frozen-anchors.json").write_text(json.dumps(manifest))
    return go


def masking_probe(code: str, following: str) -> Callable[[Path], None]:
    return write("YangMillsGlobal/M.lean", f"module\n\n{code}\n\n{following}\n")


RAW_BACKSLASH = r'def text : String := r"\"'
RAW_HASHES = ('def twoHashes : String := r##"a"#b" native_decide"##\n'
              'def text : String := r#"a"b"#')
INTERPOLATED = r'''structure Probe where
  value : Char
def text : String := s!"{(
  let _ := m! /- outer /- } -/ -/ "{'"'}"
  let _ := f!"{("}", '"').2}"
  ({ value := '"' } : Probe).value
)} \{ finished"'''
GUILLEMETS = ('def «a "» : Nat := 0\n'
              'def «/- sorry axiom native_decide set_option maxHeartbeats» : Nat := 1')
# Lexical fixture: an empty string followed immediately by a second string.
ADJACENT_STRINGS = 'def text : String := """sorry axiom"'
SORRY = "theorem maskingProbe : True := sorry"
TRIVIAL = "theorem maskingProbe : True := trivial"


def comparator_masking_probe(*theorems: str) -> Callable[[Path], None]:
    """Give the comparator one real export and one declaration-shaped raw string line."""
    named = 'theorem «quoted " /-» : True := trivial\n'
    return both(
        write("comparator.json", json.dumps({
            "challenge_module": "YangMillsGlobal.Challenge",
            "solution_module": "YangMillsGlobal.Solution",
            "theorem_names": theorems,
            "permitted_axioms": [],
            "enable_nanoda": True,
        })),
        write("YangMillsGlobal/Challenge.lean",
              'module\npublic section\ndef text : String := r#"a"\n'
              'theorem ghost : True := trivial\n"#\ntheorem visible : True := trivial\n' + named + 'end\n'),
        write("YangMillsGlobal/Solution.lean",
              'module\npublic section\ntheorem visible : True := trivial\n'
              'theorem ghost : True := trivial\n' + named + 'end\n'),
    )


CASES: list[tuple[str, bool, Callable[[Path], None]]] = [
    ("baseline (draft)", True, lambda d: None),
    ("statement edit", False, edit(F, "    (hb_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ b s)\n", "")),
    ("draft imported by root module", False, edit("YangMillsGlobal.lean", "module\n", "module\n\npublic import YangMillsGlobal.Frozen.Prelim.Gronwall\n")),
    ("draft imported elsewhere", False, write("YangMillsGlobal/Use.lean", "module\n\nimport YangMillsGlobal.Frozen.Prelim.Gronwall\n")),
    ("provider imported elsewhere", False, write("YangMillsGlobal/Use.lean", "module\n\nimport YangMillsGlobal.Proofs.Prelim.Gronwall\n")),
    ("unregistered sorry", False, edit(P, "end YangMillsGlobal.Proofs", "theorem x : 1 = 2 := sorry\n\nend YangMillsGlobal.Proofs")),
    ("fake seal in DRAFT", False, edit(F, "  by sorry\n", f"  by exact {E}\n")),
    ("one-line elab", False, write("YangMillsGlobal/M.lean", 'module\nopen Lean Elab in elab "fake" : term => pure default\n')),
    ("native_decide", False, write("YangMillsGlobal/M.lean", "module\ntheorem x : True := by native_decide\n")),
    ("heartbeat override", False, write("YangMillsGlobal/M.lean", "module\nset_option maxHeartbeats 0 in\ntheorem x : True := trivial\n")),
    ("project axiom", False, write("YangMillsGlobal/M.lean", "module\naxiom bad : False\n")),
    # Masking of apostrophes (2026-11-24): `∑'` is notation, not a character literal.
    # A standalone `!` before a char literal is a token, so `!'"'` opens a literal (audit A1).
    ("sorry after a bang and a quote char literal", False, write("YangMillsGlobal/M.lean",
        "module\n\ndef b : Bool := !'\"'.isAlpha\n\ntheorem x : False := sorry\n\n"
        "/-- a \"quoted\" word -/\ndef y : Nat := 0\n")),
    ("native_decide after a bang and a quote char literal", False, write("YangMillsGlobal/M.lean",
        "module\n\ndef b : Bool := !'\"'.isAlpha\n\ntheorem x : True := by native_decide\n\n"
        "/-- a \"quoted\" word -/\ndef y : Nat := 0\n")),
    ("sorry between two tsum notations", False, write("YangMillsGlobal/M.lean",
        "module\n\nexample : (∑' n : Fin 2, (0 : ℕ)) = 0 := by\n  sorry\n\n"
        "example : (∑' n : Fin 2, (0 : ℕ)) = 0 := by simp\n")),
    ("native_decide between two tsum notations", False, write("YangMillsGlobal/M.lean",
        "module\n\nexample : (∑' n : Fin 2, (0 : ℕ)) = 0 := by\n  native_decide\n\n"
        "example : (∑' n : Fin 2, (0 : ℕ)) = 0 := by simp\n")),
    ("sorry after a quote char literal", False, write("YangMillsGlobal/M.lean",
        "module\n\ndef c : Char := '\\''\n\ntheorem x : 1 = 2 := sorry\n")),
    ("sorry after a string-quote char literal", False, write("YangMillsGlobal/M.lean",
        "module\n\ndef c : Char := '\"'\n\ntheorem x : 1 = 2 := sorry\n")),
    ("char literals and tsum, no forbidden token", True, write("YangMillsGlobal/M.lean",
        "module\n\ndef c : Char := '\"'\n\ndef d : Char := '\\x41'\n\n"
        "example : (∑' n : Fin 2, (0 : ℕ)) = 0 := by simp\n")),
    ("sorry after a backslash raw string", False, masking_probe(RAW_BACKSLASH, SORRY)),
    ("backslash raw string, no forbidden token", True, masking_probe(RAW_BACKSLASH, TRIVIAL)),
    ("sorry after hash-delimited raw strings", False, masking_probe(RAW_HASHES, SORRY)),
    ("hash-delimited raw strings, no forbidden token", True, masking_probe(RAW_HASHES, TRIVIAL)),
    ("native_decide after a backslash raw string", False,
        masking_probe(RAW_BACKSLASH, "theorem maskingProbe : True := by native_decide")),
    ("sorry after nested string interpolations", False, masking_probe(INTERPOLATED, SORRY)),
    ("nested string interpolations, no forbidden token", True, masking_probe(INTERPOLATED, TRIVIAL)),
    ("sorry inside a string interpolation", False,
        masking_probe('def text : String := s!"value {(by sorry : Nat)}"', TRIVIAL)),
    ("option override after nested string interpolations", False,
        masking_probe(INTERPOLATED, "set_option maxHeartbeats 0 in\n" + TRIVIAL)),
    ("sorry after guillemet identifiers", False, masking_probe(GUILLEMETS, SORRY)),
    ("guillemet identifiers, no forbidden token", True, masking_probe(GUILLEMETS, TRIVIAL)),
    ("axiom after guillemet identifiers", False, masking_probe(GUILLEMETS, "axiom maskingProbe : False")),
    ("sorry after adjacent ordinary strings", False, masking_probe(ADJACENT_STRINGS, SORRY)),
    ("adjacent ordinary strings, no forbidden token", True, masking_probe(ADJACENT_STRINGS, TRIVIAL)),
    ("modules: real exports after raw string", True,
        comparator_masking_probe("visible", '«quoted " /-»')),
    ("modules: declaration text inside raw string", False, comparator_masking_probe("ghost")),
    ("sealed export after a tsum notation is found", True, both(seal(f"by exact {E} {ARGS}"),
        edit(P, "namespace YangMillsGlobal.Proofs\n",
             "namespace YangMillsGlobal.Proofs\n\n"
             "theorem tsumProbe : (∑' n : Fin 2, (0 : ℕ)) = 0 := by simp\n"))),
    ("seal: applied, all binders in order", True, seal(f"by exact {E} {ARGS}")),
    ("seal: bare export", True, seal(f"by exact {E}")),
    ("seal: wrong order", False, seal(f"by exact {E} f T a b hf_nonneg ha_nonneg hb_nonneg ha hf hb h")),
    ("seal: missing binder", False, seal(f"by exact {E} T f a b hf_nonneg ha_nonneg hb_nonneg ha hf hb")),
    ("seal: extra global arg", False, seal(f"by exact {E} {ARGS} le_rfl")),
    ("seal: term argument", False, seal(f"by exact {E} T f a b hf_nonneg ha_nonneg hb_nonneg ha hf hb (by simpa using h)")),
    ("seal: other export", False, seal(f"by exact YangMillsGlobal.Proofs.other {ARGS}")),
    ("seal: tactic block", False, seal(f"by\n    intro t ht\n    exact {E} {ARGS} t ht")),
    # Definition anchors (YangMillsGlobal patch 2026-11-13: def/abbrev/structure + companion instances).
    ("defn: file edit, no rehash", False, edit(OF, "PiLp 2", "PiLp 1")),
    ("defn: abbrev -> def, rehashed", True, both(edit(OF, "abbrev OneFormVal", "def OneFormVal"), rehash(OF))),
    ("defn: structure -> class, rehashed", False, both(edit(YS, "structure YMHSetting", "class YMHSetting"), rehash(YS))),
    ("defn: abbrev -> opaque, rehashed", False, both(edit(OF, "abbrev OneFormVal", "opaque OneFormVal"), rehash(OF))),
    ("defn: extra def, rehashed", False, both(edit(OF, "abbrev OneFormVal", "def extra : Nat := 0\n\nabbrev OneFormVal"), rehash(OF))),
    ("defn: unlisted instance, rehashed", False, both(edit(T2, "abbrev Torus2", "instance extraInst : Fact True := ⟨trivial⟩\n\nabbrev Torus2"), rehash(T2))),
    ("defn: anonymous local instance, rehashed", False, both(edit(T2, "abbrev Torus2", "noncomputable local instance : Fact True := ⟨trivial⟩\n\nabbrev Torus2"), rehash(T2))),
    ("defn: scoped instance, rehashed", False, both(edit(T2, "abbrev Torus2", "scoped instance extraScoped : Fact True := ⟨trivial⟩\n\nabbrev Torus2"), rehash(T2))),
    ("defn: companion as def, rehashed", False, both(edit(T2, "instance fact_two_pi_pos", "def fact_two_pi_pos"), rehash(T2))),
    ("defn: private companion, rehashed", False, both(edit(T2, "instance fact_two_pi_pos", "private instance fact_two_pi_pos"), rehash(T2))),
    ("defn: companion not declared", False, anchor_edit("torus2_v1", lambda a: a["companion_instances"].append("YangMillsGlobal.missingInst"))),
    ("defn: empty companion list", False, anchor_edit("torus2_v1", lambda a: a.update(companion_instances=[]))),
    ("defn: companion on theorem anchor", False, anchor_edit("supermartingale_Z_bound_v1", lambda a: a.update(companion_instances=["YangMillsGlobal.fact_two_pi_pos"]))),
    ("defn: closure hash drift", False, anchor_edit("isYMFlowOn_v1", lambda a: a["definition_closure"][0].update(sha256="0" * 64))),
    # Root closure (YangMillsGlobal patch 2026-11-16, R-019).
    ("root: sealed but not imported by root", False, both(seal(f"by exact {E} {ARGS}"), edit("YangMillsGlobal.lean", ROOT_IMPORT, ""))),
    ("root: draft imports root-closure frozen module", True, draft_import("YangMillsGlobal.Frozen.Setting.Torus2")),
    ("root: draft imports Mathlib outside root", False, draft_import("Mathlib.NumberTheory.FLT.Four")),
    ("root: same, Mathlib added to root", True, both(draft_import("Mathlib.NumberTheory.FLT.Four"),
                                                     edit("YangMillsGlobal.lean", "module\n", "module\n\npublic import Mathlib.NumberTheory.FLT.Four\n"))),
    ("root: draft imports helper outside root", False, both(write("YangMillsGlobal/Helper.lean", "module\n"), draft_import("YangMillsGlobal.Helper"))),
    # `Analysis/IntegralGronwall.lean` (in the root closure) also imports ERealExp directly, so the
    # mutation must drop that import too for no root-closure module to import it (2026-11-24).
    ("root: draft's Mathlib import dropped from root", False, both(
        edit("YangMillsGlobal.lean", "public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp\n", ""),
        edit("YangMillsGlobal/Analysis/IntegralGronwall.lean",
             "public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp\n", ""))),
    ("root: root module missing", False, lambda d: (d / "YangMillsGlobal.lean").unlink()),
    ("root: standalone sealed definition imported by root", True, sealed_definition_root_probe(True)),
    ("root: standalone sealed definition not imported by root", False, sealed_definition_root_probe(False)),
    ("root: draft imports its provider publicly", False, both(edit(F, GI, "public " + GI), reprefix)),
    ("root: declaration in root module", False, edit("YangMillsGlobal.lean", "module\n", "module\n\ndef extra : Nat := 0\n")),
    ("imports: two on one line in draft", False, both(edit(F, GI, "public import YangMillsGlobal.Frozen.Setting.Torus2 public import Mathlib.NumberTheory.FLT.Four\n" + GI), reprefix)),
    ("imports: two on one line elsewhere", False, write("YangMillsGlobal/Helper.lean", "module\n\nimport Mathlib.Logic.Basic import Mathlib.Order.Basic\n")),
    ("imports: one per line elsewhere", True, write("YangMillsGlobal/Helper.lean", "module\n\nimport Mathlib.Logic.Basic\nimport Mathlib.Order.Basic\n")),
]


def main() -> int:
    bad = 0
    for name, should_pass, mutate in [("current tree as-is (sealed)", True, None), *CASES]:
        d = copy(draft=mutate is not None)
        mutate = mutate or (lambda d: None)
        try:
            mutate(d)
            results = {"guard": guard(d), "lint": lint(d), "modules": modules(d)}
        finally:
            shutil.rmtree(d)
        failures = {checker: msg for checker, (passed, msg) in results.items() if not passed}
        accepted = not failures
        caught_by = "+".join(failures) or "-"
        ok = accepted == should_pass
        bad += not ok
        msg = next(iter(failures.values()), "")
        print(f"{'ok ' if ok else 'BAD'} {'accept' if should_pass else 'reject'} | caught by {caught_by:10} | {name} {('| ' + msg[:90]) if msg else ''}")
    if bad:
        print(f"GUARD-TESTS FAILED ({bad} unexpected)")
        return 1
    print(f"GUARD-TESTS OK ({len(CASES)} cases)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
