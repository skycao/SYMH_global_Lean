# Proof audits, wave 68: #98 decay components (window, semisimple bound, scalar parts)

One independent Claude Opus 5.5 audit per worker job, read-only. No auditor wrote what it
audited.

## J252 — short-window selection (`Stochastic/NearYMWholeSlabWindow.lean`)

Verdict: **PASS WITH NOTES**.

- **Statement:** byte-identical to the brief (decay plan, job 2); nine private helpers.
- **Fidelity: OK.**
  - It uses the source's construction: d = T/L, t₀ = t_min + d, m = t₀ + a₀d, t₁ = t₀ + a₀d·log L
    with t_min ∈ [T/8, T/4] (L12850–12854).
  - The conclusion has R-054's ordering exactly.
  - t_min is chosen by averaging the dissipation, whose integrability is proved, so it is not a
    junk 0.
  - The output matches `exists_nearYM_terminalCurvature_expectation_logarithmic_le` literally.
- **Constants: OK.** A first, then job 1's constant, then a₀, so the growth stays below L^{1/100}.
- **Notes:**
  - the printed lemma's pointwise lower-bound clause is covered by job 3 and is to be listed as a
    deviation in the job 6 approval packet;
  - the closed-slab flow hypothesis matches the consumer proposition.
- **Integrity: OK.**

## J253 — semisimple lower bound (`Stochastic/NearYMWholeSlabSemisimple.lean`)

Verdict: **PASS WITH NOTES**.

- **Statement:** byte-identical to the brief (decay plan, job 3); seven private helpers.
- **Fidelity: OK** against `le:semisimple_part` (L13025–13068).
  - The central projection gives a YM flow with mean-zero curvature, bounded by 3C₁/T via the
    Fourier energy drop.
  - The complement gets the ad lower bound.
  - The covariant Nash inequality is used exactly as landed.
- **Non-vacuity: OK.** In the abelian case the premises are inconsistent for small T, as in the
  source; this is the only vacuous case, and it is harmless.
- **Notes (cosmetic):** four extra proof-only imports; an unused `universe` and an unused
  notation.
- **Integrity: OK.**

## J255 — scalar parts (`Stochastic/NearYMWholeSlabScalar.lean`)

Verdict: **PASS WITH NOTES**.

- **Statements:** byte-identical to the brief (decay plan, job 6a).
- **Fidelity: OK.**
  - Jensen gives ∫A²e^{2τA} ≥ (M²/V)e^{2τM/V} with V the actual torus measure (2π)². The TeX display
    at L13088 omits these volume factors.
  - The asymptotic comparison is the one the final assembly needs. Its denominator is ≥ 1 on the
    eventual range.
- **Non-vacuity: OK.** V > 0, and the bound is sharp at A ≡ 1, τ = 0.
- **Notes:**
  - job 6 must supply the continuity of the integrand;
  - the `let V` needs an `intro`;
  - the docstring line ranges are slightly off.
- **Integrity: OK.**

## Lead's checks

The full gate on the combined state (`scripts/check_all.sh`, CHECK-ALL OK).
