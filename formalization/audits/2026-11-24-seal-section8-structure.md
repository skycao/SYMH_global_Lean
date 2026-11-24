# Seal audit: Section 8 X-structure

Independent seal audit (Claude Opus 5.5 subagent, not the author) of commit `22ddc18` on `work/105-seal-section8-structure`. Verdict: **PASS WITH NOTES**. The follow-up commit records this report (note 6) and rewords the PROGRESS reference to files not yet landed (note 7). The full gate with kernel replay runs before the merge.

---

# Seal audit: §8 X-structure (#105), commit `22ddc18`

Auditor: independent Claude seal auditor (Opus 5.5). I did not write the audited commit and edited nothing in any repository. No Lean process was run.

Object: commit `22ddc18` on `work/105-seal-section8-structure` in the verification worktree (parent `d15d889`). The worktree was clean at `22ddc18` (`git status --short` empty). 12 files changed (1191+/18−).

**Verdict: PASS WITH NOTES.** No finding blocks the seal. The notes concern record wording.

## 1. Frozen anchors: only the proof body changed

- Both frozen files change in one line each, inside the proof region:
  - `Frozen/Section8/ParacontrolledStructureLocalized.lean` (lines 99–101): `  by sorry` becomes `  by exact YangMillsGlobal.Proofs.Section8.paracontrolled_structure_localized S`.
  - `Frozen/Section8/ParacontrolledStructure.lean` (lines 104–106): `  by sorry` becomes `  by exact YangMillsGlobal.Proofs.Section8.paracontrolled_structure S`.
- I recomputed the prefix (from the start through the `FROZEN_ANCHOR_PROOF_BEGIN` line) and the suffix (from the `FROZEN_ANCHOR_PROOF_END` line to the end) with `shasum -a 256`, at both `22ddc18` and `d15d889`:
  - Localized: prefix `c7a8c226…9a1b`, suffix `169ad007…b164`. Both are identical at the parent and equal to the manifest.
  - Summed: prefix `0bf56b05…408a`, suffix `169ad007…b164`. Both are identical at the parent and equal to the manifest.
  - This matches how `check_frozen_anchors.py` splits the file (`body_start` and `body_end`).
- The provider import (`import YangMillsGlobal.Proofs.Section8.<name>`, line 44) was already in the frozen prefix, so no prefix change was needed.
- `S` is the only explicit binder. The body is the accepted form `by exact <export> S`.

## 2. Manifest and DEPGRAPH

- `frozen-anchors.json` diff: exactly two lines change, the two `"state"` fields (`DRAFT_SORRY` → `SEALED`).
- `implementation` fields:
  - Localized: `{module: YangMillsGlobal.Proofs.Section8.ParacontrolledStructureLocalized, export: YangMillsGlobal.Proofs.Section8.paracontrolled_structure_localized}`.
  - Summed: `{module: …Proofs.Section8.ParacontrolledStructure, export: …Proofs.Section8.paracontrolled_structure}`.
  - Both `draft_allowlist`s are empty.
- `shasum -a 256 mathlib_project/frozen-anchors.json` gives `2f8fec04…31e5`, which equals the new DEPGRAPH `FROZEN_MANIFEST` hash. That hash is the only DEPGRAPH change, so no Lean status was put into the topology.
- Manifest states are now 225 SEALED and 4 DRAFT_SORRY: `global_soft_v1`, `global_hard_v1`, `exists_deterministicSystemSol_with_estimates_v1` and `paracontrolled_estimate_v1`.

## 3. Root imports

- The root gains exactly `public import YangMillsGlobal.Frozen.Section8.ParacontrolledStructure` and `…ParacontrolledStructureLocalized`.
- The root imports none of the four DRAFT_SORRY anchors (`Frozen/Main/GlobalSoft`, `Frozen/Main/GlobalHard`, `Frozen/Section5/DeterministicSystemExistence`, `Frozen/Section8/ParacontrolledEstimate`). Its only `Frozen.Main` imports are the definition modules `IsGlobalSYMHSol`, `IsSYMHLimitOn` and `IsSmoothRoughSplit`.
- The root imports no `Proofs.*` provider.
- Each of the four draft providers is imported only by its own frozen anchor.

## 4. Code files and snapshots

- `diff` against `snap-W29/s8/`:
  - `LocalTheory/ParacontrolledStructure.lean` and `LocalTheory/ParacontrolledMap.lean` are byte-identical to the snapshots.
  - Each provider differs only in its docstring paragraph (lines 17–20), which replaces the quarantine note with: "Registered provider of the SEALED anchor: the frozen anchor's proof is this theorem. As for every provider, no module other than the frozen anchor imports this module; consumers use the sealed export `YangMillsGlobal.<name>` or the internal `YangMillsGlobal.Proofs.<name>_internal`."
- **Docstring wording.** It is accurate and nearly word for word the §5 precedent (`3fce1fa`, provider lines 19–20).
  - The names are right: the frozen theorems are in `namespace YangMillsGlobal`, and the internal theorems `paracontrolled_structure_localized_internal` (line 1065) and `paracontrolled_structure_internal` (line 1191) are in `namespace YangMillsGlobal.Proofs`.
  - The new lines are at most 99 characters. Line 15, which was in the audited snapshot, is exactly 100.
- **Diff against the parent.** The LocalTheory files are pure appends (`ParacontrolledStructure.lean` +887/−0, `ParacontrolledMap.lean` +27/−0). File lengths are 1375 and 892 lines, both within 1500.
- **Provider importers.** Only `Frozen/Section8/ParacontrolledStructure{,Localized}.lean` import `Proofs.Section8.ParacontrolledStructure{,Localized}`.
- **The internal theorems are importable.**
  - `LocalTheory/ParacontrolledStructure.lean` imports no provider and no DRAFT_SORRY anchor.
  - Its frozen imports (`Section7.WeightedDyadicDuhamelBilinearCommutator`, `Section7.CovariantSchauderOne`, `Section7.WeightedDyadicDuhamelCovDCommutator`, `Section8.DuhamelApproximationNoF`, `Section8.TrichotomyTwo`, `Section8.TrichotomyThree`) are all SEALED in the manifest.
  - The guard's transitive quarantine check passes (see 6).
  - The module is not imported directly by the root, but it is in the root's import closure through the providers.

## 5. Records

- **RULINGS A-028.** One added sentence: "The two X-structure theorems are SEALED since 2026-11-24 through their registered providers." It is accurate and parallels A-026. The rest of the row is unchanged, including that `paracontrolled_estimate_v1` was frozen `DRAFT_SORRY`.
- **PROGRESS anchor rows.**
  - The two rows read `SEALED (2026-11-24)` / **PROVED** (independent proof and seal audits and full gate).
  - The `paracontrolled_estimate_v1` row stays `DRAFT_SORRY` / **FROZEN_UNPROVED**.
  - The statuses are kept separate, not collapsed.
- **PROGRESS integration entry.** Its content agrees with the proof-audit record: thin providers; the internal theorems; the far case through the SEALED `trichotomy_two` plus the comparator, and the near case through the three-piece bound; the zero norms handled by genuine vanishing; `Wsum` as a genuine `HasSum`; a constant uniform in `J`; nine reviewed S28-F statements.
- **Proof-audit record** (`audits/2026-11-24-proof-audits-section8-structure.md`). It is consistent with what I observed: the snapshots match, the changes are pure appends, the predecessors are SEALED, and the file lengths are 892/1375/70/76.

## 6. Checkers (from `SYMH_verify3/mathlib_project`)

- `python3 scripts/check_frozen_anchors.py --root . --manifest frozen-anchors.json` printed `FROZEN-ANCHOR GUARD OK` (exit 0).
- `python3 scripts/lint_forbidden.py .` printed `FORBIDDEN-LINT OK (810 files)` (exit 0).
- `python3 scripts/check_lean_modules.py` printed `check_lean_modules: PASS (810 Lean files, 0 comparator configurations)` (exit 0).

## Findings

1. **PASS.** In both frozen anchors only the proof body changed. The prefix and suffix hashes, recomputed, equal the parent and the manifest. Both bodies are the accepted `by exact <export> S` form.
2. **PASS.** The manifest changes only the two state fields. `implementation` names the providers. The DEPGRAPH manifest hash is correct.
3. **PASS.** The root imports both sealed anchors and no DRAFT_SORRY anchor or provider. Each provider is imported only by its anchor.
4. **PASS.** All four code files equal the audited snapshots, apart from the providers' docstring paragraph. Its wording is accurate and matches the §5 precedent. The internal theorems in LocalTheory are importable and quarantine-clean.
5. **PASS.** The checkers pass. `paracontrolled_estimate_v1` is still DRAFT_SORRY. The statuses are not collapsed.
6. **Note (forward references in the records).**
   - The PROGRESS rows and the integration entry link to `audits/2026-11-24-seal-section8-structure.md`, which is not in the commit. This audit is meant to be recorded there.
   - The rows also already say "full gate", which the separate `check_all.sh` run still has to make true.
   - The §5 precedent did the same (`3fce1fa`, with the record added in `d15d889`).
   - Before landing, record this audit at that path and make sure the gate passes. Otherwise the rows overstate the status.
7. **Note (wording, PROGRESS integration entry).**
   - The entry says `paracontrolled_estimate_v1`'s internal steps "are in progress in the three new `LocalTheory/Paracontrolled{Tensors,Reconstruction,Estimate}.lean` files".
   - None of these three files is in `22ddc18` or on `main`. They exist only as untracked files in the workers' checkout.
   - Suggested rewording: "are in progress on #105 (files not yet landed)". Alternatively, drop the file names until they land. This is not blocking.
8. **Note (cosmetic, inherited from the proof audit).** Each provider has a doubled blank line before its theorem, and provider line 15 is at the 100-character limit. This is not blocking.
9. **Note (scope).** I did not run `lake`, `lean` or `leanchecker`, as instructed. The axiom audit and the kernel replay rest on the full gate that runs separately and on the proof audit's `#print axioms`.
