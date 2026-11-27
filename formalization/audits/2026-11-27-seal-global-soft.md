# Audits for the seal of `global_soft` (#104)

The proof is Sky Cao's #104 campaign, landed in PRs #662–#681; the provider is in PR #681. Each
PR passed the landing queue's full gate on its combined state. The audits below are by Claude
Opus 5.5, read-only, and their auditors wrote none of the code.

## Pre-seal audit of PR #681 — READY WITH NOTES

1. **The statement matches.** The provider's `YangMillsGlobal.Proofs.global_soft`
   (`Proofs/Main/GlobalSoft.lean`) diffs character-identical against the frozen statement
   (`Frozen/Main/GlobalSoft.lean`). That covers `MeasurableSet[𝓕 0] s`, `Ω : Type u`,
   `Filtration ℝ≥0 mΩ`, `[𝓕.IsRightContinuous]`, `Set.Ici`, `ENNReal.ofReal (C p)` and the order
   of the quantifiers.
   - The PR text prints the type with `MeasurableSet s`, which is only how Lean pretty-prints
     `@MeasurableSet _ (𝓕 0) s`.
   - The provider has the same `variable` block and `universe u`.
   - Its two extra opens (`Set`, `ENNReal`) cause no clash with any name in the statement.
2. **No new hypotheses.** `global_soft` takes only `S`. The helpers have distinct `_internal`
   names.
3. **The quarantine held.** Only the frozen anchor imported the provider, and the provider does
   not import the anchor.
4. **The new modules pass the static checks.**
   - `Heat/MeasurableHiggsPropagation.lean` (1185 lines) and
     `InvNorm/MeasurableGaugeInvNormWitness.lean` (1095 lines) are well-formed modules with no
     forbidden construct.
   - They import no draft anchor or provider.
   - `global_soft_v1` was the only DRAFT_SORRY anchor.
5. **The proof structure is sound.**
   - `C` is fixed before Ω, the data and ρ.
   - One pasted solution and one set of stopping times carry both the moment bounds and
     measurability.
   - For each `t ≥ 0` (including `t = 0`), the argument runs as follows:
     - fixed-time adaptedness comes from `IsGlobalSYMHSol`;
     - membership in the negative Hölder space comes from its component `IsLocBddNegHolder`;
     - the exceptional set is null, so the frozen null-set premise makes it `𝓕 0`-measurable;
     - on that set the data are replaced by 0;
     - the deterministic `measurable_gaugeInvNorm_of_tested_little_internal` gives
       measurability, which `AEMeasurable.congr` transfers back.
6. **The seal edit is safe.** The frozen file already imports the provider, and only the proof
   body changes.

Notes:
- The two large new files join the root closure, and so the kernel replay.
- The provider's stale "QUARANTINED" docstring and the PROGRESS/HANDOFF text calling the provider
  "empty" are updated in this landing.

## Lead's seal edits

- `Frozen/Main/GlobalSoft.lean`: the proof body is now
  `by exact YangMillsGlobal.Proofs.global_soft S`. The prefix and suffix are unchanged.
- `frozen-anchors.json`: the `global_soft_v1` state goes from DRAFT_SORRY to SEALED. No other field
  changes.
- `YangMillsGlobal.lean`: adds `public import YangMillsGlobal.Frozen.Main.GlobalSoft` and updates
  the docstring.
- The provider docstring no longer says QUARANTINED.
- `formalization/DEPGRAPH.md`: the frozen-manifest hash is updated.

## Seal-diff audit (commit 6240e0a against the #681 head c1e2640) — PASS WITH NOTES

1. **Frozen file.** Only line 64 changed: `by sorry` became
   `by exact YangMillsGlobal.Proofs.global_soft S`. The audit recomputed the prefix and suffix the
   way `check_frozen_anchors.py` does. Both equal the manifest's `prefix_sha256` and
   `suffix_sha256`, and the body has the form the guard accepts.
2. **Manifest.** The only change is the `global_soft_v1` state, which goes to SEALED. All 442
   states are now SEALED, and `implementation` names the provider.
3. **`DEPGRAPH.md`.** `FROZEN_MANIFEST` equals the sha256 of the new manifest.
4. **Root module.** The anchor import is added and the docstring is updated. Nothing else changed.
5. **Provider.** Only the docstring changed. The statement is still identical to the frozen one,
   and only the frozen anchor imports or names the provider.
6. **Records.** They are accurate. Fixed in this landing:
   - N1: the obligations wording now covers (a)–(e);
   - N2: this section, and the gate result below, were added before merging;
   - N4: the main-theorems obligations paragraph is now marked historical.

   N3: the dates are UTC (2026-11-27), as in the other records of this day.
7. **Forbidden constructs.** None appear in the changed `.lean` files.

## Landing gate

The combined state `main` `bc024d2` (with #681) + #682 + the seal commit (`c28bf71`, combined tree
`1a4eba6`) passed `scripts/check_all.sh` with every success marker:
- FORBIDDEN-LINT OK (1459 files) and `check_lean_modules: PASS`;
- FROZEN-ANCHOR GUARD OK;
- a successful library build (11024 jobs);
- AXIOM-AUDIT OK;
- ROOT-CLOSURE OK (1456 project modules; **all 442 SEALED anchors inside**);
- KERNEL-REPLAY OK;
- CHECK-ALL OK.

`formalization/tools/lint_graph.sh --reviewed --check` passed (exit 0). This section was added
after the gate, in a documentation-only commit.
