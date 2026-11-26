# Proof audits, wave 69: #98 scheme vocabulary, modified chain, bracket-trace comparison

Independent Claude Opus 5.5 reviews and audits, read-only. No auditor wrote what it audited.

## J247 + J256 — shared vocabulary (`Global/ModifiedIteration.lean`)

- **Interface review (first round):** READY WITH FIXES, eight fixes. The interface was faithful to
  `defn:final_timestep` and `defn:time_steps_mod`; HARD RULE 2 passed; no vacuous clause.
- **Audit after the fixes:** FAIL until one line was fixed, PASS WITH NOTES once fixed.
  - Fixes 1–8 are applied, with no regressions against the TeX. R-058 holds, the small lemmas are
    sound, and the Lean hygiene is OK.
  - **B1 (blocking):** `ModifiedConstructionFrom` quantified δ > 0, while the uniform preparation
    provider covers δ ∈ (0, 1]. Fixed by the lead to `∀ δ ∈ Ioc (0 : ℝ) 1`.
  - **N1:** `Krough` must be chosen before ε, so that the final packet can reuse the base's
    ordinary rows. Fixed by the lead.
  - **N2 and N3 (for the J0a and J0d briefs):** the initial-class adapter from
    `IsCapPreparation`, and the measurability of the planned decrease.
- **J256 (style cleanup):** it removed `open scoped Classical` (keeping a local `open Classical
  in` for one definition), a redundant `@[expose]`, nine long lines and one missing space. The 72
  signatures are byte-identical before and after (`#check` diff); the audit's token-level diff
  confirms that no statement changed.

## J258 — the modified chain (`Global/ModifiedIterationChain.lean`)

Verdict: **PASS WITH NOTES**.

- **Statement:** the brief's header for the vocabulary's `ModifiedChainFrom`; six private
  helpers.
- **Soundness: OK.**
  - The step is (t + ordinary duration, modified next) through
    `exists_measurable_ordinaryRestartChain`, and both Wiener events are lifted.
  - The actual midpoint is `min(planned midpoint, t_{m+1})`, distinct from the planned one.
  - `PartialData` is genuine. The transfer is measurable in the partial history through the
    clipped kernel, and the forecast comes from `measurableSmoothForecast_internal_thm`, repaired
    only on a null set.
  - The zero term fields are unconstrained by `RunData`/`PartialData` and are replaced by J0c.
- **Measurability: OK.** The completeness helper is correct, and the repairs land in the right
  σ-algebras.
- **Note:** the partial history is at L14609–14612.

## J254 — bracket-trace comparison (`Stochastic/NearYMWholeSlabComparison.lean`)

Verdict: **PASS WITH NOTES**.

- **Statements:** byte-identical to the brief (decay plan, job 5).
- **Fidelity: OK.**
  - The trace is the signed terminal bracket expectation in Itô-isometry form.
  - The comparison has the corollary's hypotheses with R-054's ordering and follows L12986–13025:
    a three-window split, outer windows with terminal lag ≥ T/2, and a middle window with the
    curl/div bound A/(t₁ − m).
  - The drift route (heat mass, ∫(r−s)^{−3/2}, AM–GM with the dissipation bound) uses only the
    R-054 lag.
- **Non-vacuity: OK.** Joint integrability is proved for every 0 ≤ a < b < t ≤ T.
- **Notes:**
  - identifying the trace with the actual expectation is job 6's work;
  - the file is at the 1500-line cap;
  - a `Stochastic` module imports `Global.AdmissibleRestartSmallness` (no cycle).

## Lead's checks

The full gate on the combined state (`scripts/check_all.sh`, CHECK-ALL OK).
