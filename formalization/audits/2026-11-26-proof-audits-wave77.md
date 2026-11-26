# Proof audits, wave 77: #98 H

One independent Claude Opus 5.5 audit per worker job, read-only. No auditor wrote what it
audited.

## J275 — first fluctuations (`Global/ModifiedFirstFluctuations{,Two,Three}.lean`)

Verdict: **PASS WITH NOTES**.

- **Statement: OK.** `firstFluctuationGoal_internal_thm (S : YMHSetting n 𝔤 V) :
  firstFluctuationGoal.{uLaw, _, _} S` adds no hypothesis.
  - The only conditional helper, `firstFluctuationGoal_of_fixed_rows_and_rareErrors`, is
    discharged by F's theorem and by the private `firstFluctuation_fixed_rows_internal`.
  - The new definition `FirstFluctuationFixedAt` is exposed, documented and discharged, not assumed.
- **Fidelity: OK** (L15096–15225).
  - One kernel, measurable for `H j` times the path space, equals the forecast along the
    observation. For every history and almost every fresh sample it also equals the fixed-carrier
    rows, under the product law, at every moment order.
  - Centering is at `H (m+1)`, with the outer bounds at `G m`.
  - The rare part is bounded by F's row with conditional Jensen and the tower property.
  - The cutoff is local, `H`-measurable, and contains agreement almost surely.
  - The higher order q satisfies q ≥ max(2, p) and p(1−κ) ≤ qκ.
  - The connection rows use the sealed `centered_curl_square_fluctuations`, `cross_term_expansion`
    and `decay_mechanism_fluctuations`, with their hypotheses discharged.
  - The constants of the fixed rows do not depend on δ.
- **Notes:**
  - The Higgs route differs from the source: the Gaussian chaos lemma plus G's pointwise bound,
    instead of `phi_cross_term_estimate` with L⁶ interpolation. It needs `γ₁ − 2 ≤ γ₀(1 − 2κ)`,
    which holds in the restricted parameter regime.
  - `firstFluctuation_centered_scalar` is public but unused.
  - The docstring of the frozen `Frozen/Section10/PhiCrossTermEstimate.lean` (L68) still calls
    the Gaussian chaos lemma "still sorry". That lemma is proved on `main`; the comment is stale and
    has no effect on any statement.
- **Integrity: OK.** The import closure is acyclic and contains no in-flux file.

## Lead's checks

- #640, #648 and #649 (collaborator PRs):
  - additions only, in files within the scope of #104 and #108 (including the modules approved on
    2026-11-26);
  - no frozen file and no forbidden construct;
  - every file stays at most 1500 lines on the combined state.
- The full gate on the combined state (`main` `12f3158` + #640 + #648 + #649 + this wave;
  `scripts/check_all.sh`).
