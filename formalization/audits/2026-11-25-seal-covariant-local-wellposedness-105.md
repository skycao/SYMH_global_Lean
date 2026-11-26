# Seal audit: `covariant_local_wellposedness_v1` (#105, #106; A-029, R-043)

The seal makes `main:thm-covariant-local` (TeX L1795–1814) PROVED. One independent Claude Opus 5.5
seal audit reviewed the branch diff against `origin/main` (`3f56a3e`), read-only, and returned
READY WITH FIXES. It found no Lean or manifest problem. Its findings concerned the records, and
the lead fixed them before committing:
- a dead link to this file;
- three stale HANDOFF passages;
- the A-029 wording of the universe note;
- a line count in the wave-47 audit.

The full landing gate result is recorded at the end of this file.

## Checks

1. **Frozen file.** `Frozen/Main/CovariantLocalWellposedness.lean` changes in one line, inside
   the proof markers: `by sorry` becomes
   `by exact YangMillsGlobal.Proofs.covariant_local_wellposedness S`.
   - The auditor re-implemented the prefix and suffix extraction of `check_frozen_anchors.py`.
     Both sha256 values match the manifest (`0e301e2c…`, `169ad007…`), and both regions are
     byte-identical to `origin/main`.
   - The body has the guard's sealed form: the export applied to every explicit binder.
2. **Manifest.** In `frozen-anchors.json` the only changed field is this anchor's `state`, from
   DRAFT_SORRY to SEALED.
   - `abi_sha256` is unchanged (`864ab70f…`). The new manifest sha256 (`7678c001…`) equals the
     `FROZEN_MANIFEST` entry in `DEPGRAPH.md`.
   - The counts are 333 anchors: 331 SEALED (248 definitions, 83 theorems) and 2 DRAFT_SORRY
     (`global_soft_v1`, `global_hard_v1`).
3. **Provider.** `Proofs/Main/CovariantLocalWellposedness.lean` exports
   `YangMillsGlobal.Proofs.covariant_local_wellposedness`.
   - Its statement is byte-identical to frozen L51–70. Its body is
     `covariant_local_wellposedness_internal S`.
   - It imports only frozen interface modules, Mathlib, and
     `LocalTheory.LocalAssemblyProviderTwo`.
   - Only the frozen anchor imports it.
4. **Chain.** Every link is unconditional, with no open conditional hypothesis:
   - `covariant_local_wellposedness_internal` (statement byte-identical to the frozen text) is
     proved by `covariant_local_wellposedness_of_enhancementEvent`. Its only hypothesis, `hEvent`,
     is discharged by `exists_cutoffEnhancedData_event`.
   - That theorem follows from `_of_tail` with `cutoffEnhancedData_size_tail_and_cauchy`.
   - That one follows from `_of_components` with `cutoffQuadraticSolNorms_control` and
     `cutoffDerivativeEntries_control`.
   - That one follows from `_of_contraction23` with `cutoffDerivativeContraction23_control`.
   - That one follows from `renorm23_control_of_cutoffLastHighSum_control` with
     `cutoffLastHighSum_control`.

   The statements of §14–§16 equal the plan text. The sealed `localPropMain` is used through its
   frozen export. No new file contains a forbidden construct.
5. **Root and guard.** The root module imports `Frozen.Main.CovariantLocalWellposedness` and the
   eleven new modules, with no duplicates. It does not import `GlobalSoft`, `GlobalHard` or their
   providers (HARD RULE 4).
6. **Soundness.** The helper's `Type u` binder is instantiated where the internal theorem, which
   is stated with the frozen `Type*`, applies the helper. Two earlier audits confirmed the
   universe ruling: the provider audit, by a scratch Lean check of a verbatim copy of the frozen
   statement, and this seal audit.

## Prior audits on the path

- Proof audits of every job: waves 39–47 (`2026-11-25-proof-audits-wave39.md` …
  `…-wave47.md`).
- The conditional provider: J181 (PASS WITH NOTES), in `2026-11-25-proof-audits-wave47.md`.

## Gate

`LEAN_NUM_THREADS=4 scripts/check_all.sh` was run on this branch's Lean content, which is the
committed content. Only Markdown records changed after the run. Every step printed its success
marker:
- `FORBIDDEN-LINT OK` (1216 files);
- `check_lean_modules: PASS` (1205 files, then 11 new);
- `FROZEN-ANCHOR GUARD OK`;
- `AXIOM-AUDIT OK`;
- `ROOT-CLOSURE OK` (1210 project modules; all 331 SEALED anchors inside);
- `KERNEL-REPLAY OK`;
- `CHECK-ALL OK`.

Axiom audit:
- `YangMillsGlobal.covariant_local_wellposedness` [SEALED] and its provider
  `YangMillsGlobal.Proofs.covariant_local_wellposedness` both depend only on `propext`,
  `Classical.choice` and `Quot.sound`.
- The only `sorryAx` entries are the two remaining DRAFT_SORRY anchors, `global_soft` and
  `global_hard`, both expected.
