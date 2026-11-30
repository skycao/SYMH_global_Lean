/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `curl_square_expectation_smoothB_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Process.Filtration
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Noise.IsCylindricalWiener
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.Curvature
public import YangMillsGlobal.Frozen.Setting.TwoFormNorm
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagationCurv
public import YangMillsGlobal.Frozen.InvNorm.CovDTwoForm
public import YangMillsGlobal.Frozen.SYMHEps.CovCodiff
public import YangMillsGlobal.Frozen.SYMHEps.NoisePathIntegral
public import YangMillsGlobal.Frozen.CurvNorm.TwoFormL1LinfNorm
public import YangMillsGlobal.Frozen.CurvNorm.GronwallFactor
public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
import YangMillsGlobal.Proofs.Section10.CurlSquareExpectationSmoothB

/-!
# Section 10 statement (le:curl_square_expectation_smoothB)

Source: `Yang-Mills_Global.tex` L12450–12461.
Approval: `formalization/RULINGS.md#A-018`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

namespace Section10Draft

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Candidate for `le:curl_square_expectation_smoothB` (L12450–12461), smooth background without
jump as printed, Q4 slab, field by Q1 (pathwise `r ↓ a` of `∫_r^σ`). `K` is the direct curl/div
kernel at `(t, x)`: component `0` is `curl_{B(t)} 𝔮_B(s, y; t, ·) v (x)`, component `1` is
`div_{B(t)} = −∇^*_{B(t)}`. For every a.s. limit `X` of the pathwise integrals at this `(t, x)`,
`E|curl|² + E|div|² ≤ C₁ (t − σ)^{−1} + C Gr_σ(2C₀F_B)(1 + 𝓕_{σ,0})² (σ − a)^{4/3} (t − σ)^{−1/3}
‖𝔭^{1/2} ∇_B F_B‖²_{L²([a,σ])} + C Gr_t(2C₀F_B)(1 + 𝓕_{t,0})² (σ − a)^{1/2} (t − σ)^{1/2}
‖𝔭^{1/2} ∇_B F_B‖²_{L²([σ,t])}`. `C₁` is chosen before `C₀` (remark L12464: the constant in
front of `(t − σ)^{−1}` does not depend on the Gronwall constant).
Helpers: `IsCylindricalWiener.integral_sq_norm_curl_eq_div_shift_of_pathwise_tendsto`,
`integral_sq_norm_curl_shift_le_finrank_mul_of_duhamel_bound`, `RefinedExpectations` (forcing),
`RefinedUhBound`/`RefinedUhWeighted` (`le:uh_bound`), `RoughBackgroundScalarDuhamel`. Missing:
#97 (curl equation; not importable while `DRAFT_SORRY`) and the final assembly; the `Gr`/`𝓕`
transfer (`exp(c‖[·,·]‖∫sup|F₀₁|)` → `gronwallFactor (2 * C₀)`, `curvNorm`); `p₀` ↔
`torusHeatKernel`. -/
theorem curl_square_expectation_smoothB (S : YMHSetting n 𝔤 V) :
    ∃ C₁ : ℝ, ∀ᶠ C₀ in atTop, ∃ C : ℝ, ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
      {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
      {W : Ω → ℝ → TestDual (OneFormVal 𝔤)} {a σ t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
      {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {p₀ : ℝ → Torus2 → ℝ → Torus2 → ℝ →L[ℝ] ℝ}
      {K : ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤} {X : Ω → OneFormVal 𝔤} (x : Torus2),
      IsCylindricalWiener 𝓕 P W → 0 ≤ a → a < σ → σ < t → t ≤ a + 2 →
      IsYMFlowOn S (Icc a (a + 2)) B →
      IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q →
      IsCovHeatKernel (0 : 𝔤 →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) 2 (fun _ _ => 0) p₀ →
      (∀ s ∈ Ioo a t, ∀ y v,
        K s y v 0 = covD S.bracket (B t) 0 (fun x' => q (s - a) y (t - a) x' v 1) x -
          covD S.bracket (B t) 1 (fun x' => q (s - a) y (t - a) x' v 0) x ∧
        K s y v 1 = -covCodiff S.bracket (B t) (fun x' => q (s - a) y (t - a) x' v) x) →
      (∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω) K r σ) (𝓝[>] a) (𝓝 (X ω))) →
      (∫⁻ ω, ‖X ω 0‖ₑ ^ 2 ∂P) + (∫⁻ ω, ‖X ω 1‖ₑ ^ 2 ∂P) ≤
        ENNReal.ofReal (C₁ * (t - σ)⁻¹) +
        ENNReal.ofReal (C * (σ - a) ^ (4 / 3 : ℝ) * (t - σ) ^ (-(1 / 3) : ℝ)) *
          gronwallFactor (2 * C₀) (fun r => curvature S (B r)) a σ *
          (1 + curvNorm S B (fun r => curvature S (B r)) a σ 0) ^ 2 *
          (∫⁻ s in Icc a σ, ∫⁻ y, ENNReal.ofReal (p₀ (s - a) y (t - a) x 1) *
            ∑ i : Fin 2, ENNReal.ofReal
              (twoFormNorm (covDTwoForm S.bracket (B s) i (curvature S (B s)) y)) ^ 2) +
        ENNReal.ofReal (C * (σ - a) ^ (1 / 2 : ℝ) * (t - σ) ^ (1 / 2 : ℝ)) *
          gronwallFactor (2 * C₀) (fun r => curvature S (B r)) a t *
          (1 + curvNorm S B (fun r => curvature S (B r)) a t 0) ^ 2 *
          ∫⁻ s in Icc σ t, ∫⁻ y, ENNReal.ofReal (p₀ (s - a) y (t - a) x 1) *
            ∑ i : Fin 2, ENNReal.ofReal
              (twoFormNorm (covDTwoForm S.bracket (B s) i (curvature S (B s)) y)) ^ 2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Section10.curl_square_expectation_smoothB S
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Section10Draft

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
