# Mathlib API inventory for the pilot (Sonnet search worker, 2026-11-10)

Pinned Mathlib `v4.36.0-rc2` (`9d581dff`). Evidence for planning only.

## Gronwall (`lemma:gronwall`)

Present: `eLpNorm_exponent_top`, `ae_le_eLpNormEssSup`, `eLpNorm_one_eq_lintegral_enorm`,
`eLpNorm_mono_measure`, `eLpNormEssSup_mono_measure`, `essSup_mono_measure'`,
ODE `gronwallBound` / `le_gronwallBound_of_liminf_deriv_right_le` (differential
form, constant K only), `discrete_gronwall`.

Missing (to build):
1. Integral-form Gronwall `u ≤ β + ∫₀ᵗ a u ⇒ u ≤ β exp ∫₀ᵗ a` (a ≥ 0, a ∈ L¹, u bounded measurable) — medium.
2. a.e. comparison `f s ≤ ‖f‖_{L^∞[0,s]}` — medium-small.
3. ENNReal/real assembly — small-medium.

## Z-supermartingale (`prelim:lem-Z-supermartingale-bound`)

`condLExp` (ℝ≥0∞, `ConditionalLExpectation.lean`) has: measurability,
set-lintegral characterization, uniqueness, `condLExp_mono`, additivity,
scalar mult., `condLExp_tsum`, bridges `toReal_condLExp` / `condLExp_ofReal`
(integrable case only, `ConditionalExpectation/LebesgueBochner.lean`).

Missing for `condLExp`: tower property, pull-out (file's own To-do), Jensen /
conditional Hölder, conditional monotone convergence, conditional Markov.
Real `condExp` has tower, pull-out, `ConcaveOn.condExp_map_le` (needs
integrability + semicontinuity), `Integrable.norm_condExp_rpow_le`.

Martingales: `Supermartingale` uses `StronglyAdapted`; `Adapted` is now
`∀ i, Measurable[f i] (u i)`. Optional stopping exists only for submartingales,
bounded stopping times, unconditional expectation. Hitting times:
`hittingBtwn`, `hittingAfter`. Missing: `Supermartingale.stoppedProcess`
(small, via `.neg`), conditional optional stopping with unbounded times for
nonnegative supermartingales (medium; truncation + Fatou).

Estimated infrastructure for the Z-lemma in its faithful `condLExp` form:
medium-large (a reusable "generalized conditional expectation" layer).
