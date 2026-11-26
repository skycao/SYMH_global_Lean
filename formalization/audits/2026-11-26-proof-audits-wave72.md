# Proof audits, wave 72: #98 J10 and J7

One independent Claude Opus 5.5 audit per worker job, read-only. No auditor wrote what it
audited.

## J267 — shortened-step moments (`Global/ModifiedShortenedMoments.lean`)

Verdict: **PASS WITH NOTES**.

- **Statement:** the brief's header for the sheet's goal; 14 private helpers.
- **Fidelity: OK.**
  - On the shortened event the split is unmodified, and conditioning is at `G m`.
  - The frozen heat comparison is applied with every hypothesis discharged.
  - The stronger loss bound on the doubled slab comes from the `HasIterationWitness` rough-curvature
    component.
  - C3's restricted inverse moment is applied after a correct localization from the frozen
    random-level tail.
- **Constants: OK.** The bound is chosen before δ and ignores it, which is stronger than required.
- **Note F-1:** an equivalent route to the printed one (TeX L14731–14737 uses the uniform 2p sup
  moment and Hölder with P(τ<τ*)^{1/2}).
- **Integrity: OK.**

## J269 — modified basic bounds (`Global/ModifiedAdjacentBasic.lean`)

Verdict: **PASS WITH NOTES**.

- **Statement:** the brief's header for the sheet's goal; 24 private helpers.
- **Fidelity: OK.**
  - Every row of `OrdinaryBasicBounds` is discharged at state m+1.
  - J5b's crude T⁻⁴ bound is used on active completion, otherwise the deterministic endpoint bound
    (L14485).
  - J6 is used at β = 2δ.
  - R-055's factor stays in the frozen `PreparedSlabBounds`.
  - The parameter intersection is valid in `ForModifiedRuns`' order.
- **Notes:**
  - the first conjunct comes from `OrdinaryMapData` (sheet review F3);
  - about 850 lines are verbatim copies of private lemmas in `OrdinaryAdjacentBasic.lean`, which
    are not public;
  - the sheet's second clause starts at m ≥ 1, so the first slab's F-bounds are not exported;
  - the constant C depends on ε but not on `Cchange` or ρ, so a uniform variant is cheap.
- **Integrity: OK.**

## Lead's checks

The full gate on the combined state (`scripts/check_all.sh`, CHECK-ALL OK).
