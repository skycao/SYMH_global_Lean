# Proof audits, wave 74: #98 J12, E and G

One independent Claude Opus 5.5 audit per worker job, read-only. No auditor wrote what it
audited.

## J271 — rare events (`Global/ModifiedRareEvents.lean`)

Verdict: **PASS WITH NOTES**.

- **Statement: OK.** `modifiedRareGoal_internal_thm (S : YMHSetting n 𝔤 V) : modifiedRareGoal.{uLaw, _, _} S`.
  The file defines nothing new, and every conditional private helper is discharged inside it.
- **Fidelity: OK** (L14643–14710, L15019–15024).
  - The decomposition `agreeᶜ ⊆ Aᶜ ∪ B ∪ N` rests on the least-index property.
  - Shortening uses C3 at `R.stop m`.
  - Next-step shortening uses `nextCap_eq_forecast` and C3 at step j+1, then the tower.
  - The level excess is a Chebyshev bound at `H j` from J9's uniform kernel bound, proved before the
    tower to `G m`.
  - The constants come only from C3, J7 and the δ-uniform kernel constant, never from the
    δ-dependent J9 conclusion, so they are uniform in δ.
- **Notes:**
  - the Higgs excess branch is conditioned at `H j` where the source uses the history at t_{m−1},
    inherited from J9's row (harmless);
  - the imports differ from the sheet's list.
- **Integrity: OK.**

## J266 — unrestricted forecast moments (`Global/ModifiedForecastMoments{,Two,Three,Four}.lean`)

Verdict: **PASS WITH NOTES**.

- **Statement: OK.** `unrestrictedForecastGoal_internal_thm (S : YMHSetting n 𝔤 V) :
  unrestrictedForecastGoal.{uLaw, _, _} S`.
  - The chain of conditional helpers is discharged inside the job.
  - The new definitions `ForecastBranchMomentsAt` and `ForecastFirstFreshAt` are exposed and
    documented.
- **Fidelity: OK** (L15026, L15141–15147, L15256–15262).
  - The scales are T^{−10p} for the energy at `G m`, T^{−4p} for the active second row, and T₂^{−4p}
    for the first forecast at `H j`.
  - The first-forecast kernel identification is proved, not assumed: one `H j`-measurable kernel
    equals the forecast along the observation and the fixed-carrier rows for almost every fresh
    sample, and the fresh law is the product law.
  - The midpoint transfer enters only through the `H j`-measurable starting connection.
  - The constants follow the order of `ForModifiedRuns`, and `Cp` does not depend on δ.
- **Notes:**
  - four public helpers are unused;
  - Four copies some of G's private adapters.
- **Integrity: OK.** The one-way dependency (E.Two ← G.Two ← E.Four) is acyclic. The two E.Two
  lemmas that G uses are fully proved, with only data and vocabulary hypotheses.

## J268 — first-group mean (`Global/ModifiedFirstMean{,Two}.lean`)

Verdict: **FAIL (integrity B1 only); resolved by the lead, see below.** The statement, the
mathematics, the measurability and the parameter ordering pass.

- **Statement: OK.** `firstMeanGoal_internal_thm (S : YMHSetting n 𝔤 V) : firstMeanGoal.{uLaw, _, _} S`.
  Neither file defines anything new.
- **Fidelity: OK.**
  - The first-group observables are identified with their forecasts on agreement for both offsets.
  - The signed bound is conditioned at `H j`, with a nonnegative majorant conditioned before the
    agreement restriction, through the partial-history law and the ordinary signed forecast theorem.
  - The full-window Higgs moment on the forecast flow is proved.
- **Ordering: OK.**
  - The geometry, square and cross constants are chosen right after ϰ and hold for every ε, δ, ρ
    and `Cchange`.
  - `CchangeMin` is set at its slot independently of ε, `Cchange`, ρ and δ.
- **B1:** `ModifiedFirstMeanTwo.lean` imports E's `ModifiedForecastMomentsTwo.lean`, which was
  still in progress when G was audited, and uses two of its lemmas
  (`midpointTransfer_weightedJet_le_internal`, `exists_forecastTransfer_kernel_internal`).
  - **Lead's resolution (option b of the audit):** E and G land together, and the two lemmas are
    fixed API.
  - E's audit checked both lemmas (fully proved, data hypotheses only) and the acyclicity of the
    imports.
  - The lead rebuilt G and J12 against E's final files: both built.
- **Notes:**
  - two public `…_of_…` helpers are unused (allowed as internal lemmas);
  - `R.H` is the connection-only partial history, as the vocabulary fixes it.

## Lead's checks

- G and J12 rebuilt against E's final files (`lake build`, both passed).
- The full gate on the combined state (`scripts/check_all.sh`).
