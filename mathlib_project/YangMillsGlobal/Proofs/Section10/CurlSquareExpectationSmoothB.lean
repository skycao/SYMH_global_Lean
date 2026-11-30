/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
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

import Mathlib.MeasureTheory.Function.L2Space
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.FlatCovHeatKernel
import YangMillsGlobal.Stochastic.CurlSquareDualityBound
import YangMillsGlobal.Stochastic.ShiftedLinearField

/-!
# Curl-square expectation for a smooth background

Source L12450–12461 of `Yang-Mills_Global.tex`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal.Proofs.Section10

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem curlGradientHeatWeight_eq_flat (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {a b c t : ℝ} (hab : a ≤ b) (hct : c ≤ t)
    (ht : t ≤ a + 2) {p₀ : ℝ → Torus2 → ℝ → Torus2 → ℝ →L[ℝ] ℝ}
    (hp₀ : IsCovHeatKernel (0 : 𝔤 →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) 2 (fun _ _ => 0) p₀)
    (x : Torus2) :
    curlGradientHeatWeight S B b c t x =
      ∫⁻ s in Icc b c, ∫⁻ y, ENNReal.ofReal (p₀ (s - a) y (t - a) x 1) *
        ∑ i : Fin 2, ENNReal.ofReal (twoFormNorm
          (covDTwoForm S.bracket (B s) i (curvature S (B s)) y)) ^ 2 := by
  unfold curlGradientHeatWeight
  rw [← restrict_Ioo_eq_restrict_Icc]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := b) (b := c))] with s hs
  apply lintegral_congr
  intro y
  rw [isCovHeatKernel_zero_apply_eq_torusHeatKernel_mul hp₀ (sub_pos.mpr (hab.trans_lt hs.1))
    (sub_lt_sub_right (hs.2.trans_le hct) a) (by linarith : t - a ≤ 2) y x 1,
    mul_one, sub_sub_sub_cancel_right]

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
              (twoFormNorm (covDTwoForm S.bracket (B s) i (curvature S (B s)) y)) ^ 2 := by
  obtain ⟨Cf, Cd, hCf, hCd, hdual⟩ := exists_norm_sq_covariantCurl_duhamel_shift_le S
  let D : ℝ := 2 * (Module.finrank ℝ 𝔤 : ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D * Cf, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * ‖S.bracket.toContinuousBilinearMap‖)] with C₀ hC₀
  refine ⟨D * Cd, ?_⟩
  intro Ω mΩ 𝓕 P hP W a σ t B q p₀ K X x hW ha haσ hσt ht hB hq hp₀ hK hX
  have hB' : IsYMFlowOn S (Ioc 0 2) (fun r => B (a + r)) :=
    (hB.comp_const_add a).mono fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  obtain ⟨p, hp⟩ := (exists_isCovHeatKernel_bracket_and_unique_on S hB').1
  obtain ⟨hW₁, hW₂, hM⟩ := hdual haσ hσt ht hB hq hp x
  let W₁ := curlGradientHeatWeight S B a σ t x
  let W₂ := curlGradientHeatWeight S B σ t t x
  let A := Cd * curlEarlyWeight a σ t
  let B' := Cd * curlLateWeight a σ t
  let M := Cf * (t - σ)⁻¹ + A * curlCorrectionGrowth S B a σ * W₁.toReal +
    B' * curlCorrectionGrowth S B a t * W₂.toReal
  have hm₁ : 0 ≤ σ - a := sub_nonneg.mpr haσ.le
  have hm₂ : 0 ≤ t - σ := sub_nonneg.mpr hσt.le
  have hA : 0 ≤ A := by dsimp [A, curlEarlyWeight]; positivity
  have hB'₀ : 0 ≤ B' := by dsimp [B', curlLateWeight]; positivity
  have hM₀ : 0 ≤ M := by dsimp only [M, curlCorrectionGrowth]; positivity
  let σnn : ℝ≥0 := ⟨σ, ha.trans haσ.le⟩
  have heq := hW.integral_sq_norm_curl_eq_div_shift_of_pathwise_tendsto
    S ha hB hq (σ := σnn) haσ hσt ht (B t) x hK hX
  have ⟨hi₀, hle⟩ := hW.integral_sq_norm_curl_shift_le_finrank_mul_of_duhamel_bound
    S ha hB hq (σ := σnn) haσ hσt ht (B t) x hK hX hM₀ hM
  have hXLp := hW.memLp_curlDiv_shift_of_pathwise_tendsto
    S ha hB hq (σ := σnn) haσ hσt ht (B t) x hK hX
  have hi₁ : Integrable (fun ω => ‖X ω 1‖ ^ 2) P := by
    let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) 1
    have hproj := proj.comp_memLp' hXLp
    exact (memLp_two_iff_integrable_sq_norm hproj.aestronglyMeasurable).mp hproj
  have hconvert (i : Fin 2) (hi : Integrable (fun ω => ‖X ω i‖ ^ 2) P) :
      ENNReal.ofReal (∫ ω, ‖X ω i‖ ^ 2 ∂P) = ∫⁻ ω, ‖X ω i‖ₑ ^ 2 ∂P := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
    simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hmoment :
      (∫⁻ ω, ‖X ω 0‖ₑ ^ 2 ∂P) + (∫⁻ ω, ‖X ω 1‖ₑ ^ 2 ∂P) ≤ ENNReal.ofReal (D * M) := by
    rw [← hconvert 0 hi₀, ← hconvert 1 hi₁, ← heq, ← ENNReal.ofReal_add
      (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (Module.finrank ℝ 𝔤 : ℝ) * M + (Module.finrank ℝ 𝔤 : ℝ) * M := add_le_add hle hle
      _ = D * M := by dsimp only [D]; ring
  have hG {b : ℝ} (hab : a ≤ b) :
      ENNReal.ofReal (curlCorrectionGrowth S B a b) ≤
        gronwallFactor (2 * C₀) (fun r => curvature S (B r)) a b := by
    refine (ofReal_exp_curvature01_le_gronwallFactor S B (by positivity) hab).trans ?_
    apply gronwallFactor_mono_const
    linarith
  have hterm (L : ℝ) (hL : 0 ≤ L) {b : ℝ} (hab : a ≤ b) {U : ℝ≥0∞} (hU : U < ⊤) :
      ENNReal.ofReal (D * L * curlCorrectionGrowth S B a b * U.toReal) ≤
        ENNReal.ofReal (D * L) * gronwallFactor (2 * C₀) (fun r => curvature S (B r)) a b *
          (1 + curvNorm S B (fun r => curvature S (B r)) a b 0) ^ 2 * U := by
    have hOne : (1 : ℝ≥0∞) ≤ (1 + curvNorm S B (fun r => curvature S (B r)) a b 0) ^ 2 := by
      exact one_le_pow₀ le_self_add
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ D * L * curlCorrectionGrowth S B a b),
      ENNReal.ofReal_mul (mul_nonneg hD hL), ENNReal.ofReal_toReal hU.ne]
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    calc
      _ ≤ ENNReal.ofReal (D * L) * gronwallFactor (2 * C₀) (fun r => curvature S (B r)) a b :=
        mul_le_mul_of_nonneg_left (hG hab) zero_le
      _ ≤ _ := le_mul_of_one_le_right zero_le hOne
  refine hmoment.trans ?_
  have hsplit : D * M = D * Cf * (t - σ)⁻¹ +
      D * A * curlCorrectionGrowth S B a σ * W₁.toReal +
      D * B' * curlCorrectionGrowth S B a t * W₂.toReal := by dsimp only [M]; ring
  rw [hsplit, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  have hearly := hterm A hA haσ.le hW₁
  have hlate := hterm B' hB'₀ (haσ.trans hσt).le hW₂
  change _ ≤ _ * _ * _ * W₁ at hearly
  change _ ≤ _ * _ * _ * W₂ at hlate
  rw [show W₁ = _ from curlGradientHeatWeight_eq_flat S B le_rfl hσt.le ht hp₀ x] at hearly
  rw [show W₂ = _ from curlGradientHeatWeight_eq_flat S B haσ.le le_rfl ht hp₀ x] at hlate
  simpa only [A, B', curlEarlyWeight, curlLateWeight, mul_assoc] using
    add_le_add (add_le_add le_rfl hearly) hlate

end YangMillsGlobal.Proofs.Section10

end
