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

import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Stochastic.JumpCurlDiv

/-!
# Provider for the frozen Section 10 anchor `centered_curl_square_fluctuations_v1`

Source: `Yang-Mills_Global.tex` L15187–15194.
The jump curl/div kernel controls the centered moment of the curl component.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal.Proofs.Section10

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Centered squared curl companion of `le:curl_square_fluctuations`, used at L15188 and L15288.
The printed estimate controls squares of individual derivative components. The curl square
also contains the cross term between the two derivatives. The jointly measurable field `U`
uses the paired kernel from the expectation calculation, with curl in component `0`. Write
`X = ‖U₀‖²_{L²_x}`. The estimate is
`‖X − E X‖_{L^p(Ω)} ≤ C p Gr_t(2C₀F_B) (1 + 𝓕_{[σ,t],1})² (σ − a)^{1/2} (t − σ)⁻¹`.
Hypothesis H is the finite curvature norm condition (FINDINGS F-c).
The no-jump helper is `exists_eLpNorm_wick_integral_sq_norm_curlDiv_shiftField_le`.
The jump proof needs the glued kernel, its derivative bounds, the two-window field limit,
and the transfer to `gronwallFactor` and `curvNorm`. -/
theorem centered_curl_square_fluctuations (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∃ C : ℝ, ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
      {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
      {W : Ω → ℝ → TestDual (OneFormVal 𝔤)} {a σ t κ p : ℝ}
      {B Bm : ℝ → Torus2 → OneFormVal 𝔤}
      {qm Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {K : Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {U : Torus2 × Ω → OneFormVal 𝔤},
      IsCylindricalWiener 𝓕 P W → 0 ≤ a → a < σ → σ < t → t ≤ a + 2 →
      IsYMFlowOn S (Ioc a σ) Bm → (∀ r ∈ Ioo a σ, Bm r = B r) →
      IsYMFlowOn S (Icc σ (a + 2)) B →
      twoFormL1LinfNorm (fun r => curvature S (B r)) a t ≠ ⊤ →
      IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm →
      0 < κ → κ < 1 / 2 →
      (∀ s ∈ Ioo a σ, ∀ y v, ∃ u₀ : TestDual (OneFormVal 𝔤),
        IsRepresentedBy u₀ (fun z => qm (s - a) y (σ - a) z v) ∧
        IsCovHeatPropagationCurv S S.bracket κ (a + 2 - σ) (fun τ => B (σ + τ)) u₀
          (fun τ x => Q s y (σ + τ) x v)) →
      (∀ x, ∀ s ∈ Ioo a σ, ∀ y v,
        K x s y v 0 = covD S.bracket (B t) 0 (fun x' => Q s y t x' v 1) x -
          covD S.bracket (B t) 1 (fun x' => Q s y t x' v 0) x ∧
        K x s y v 1 = -covCodiff S.bracket (B t) (fun x' => Q s y t x' v) x) →
      AEStronglyMeasurable U ((volume : Measure Torus2).prod P) →
      (∀ x, Tendsto (fun r : ℝ × ℝ => eLpNorm (fun ω =>
          noisePathIntegral (W ω) (K x) r.1 r.2 - U (x, ω)) 2 P)
        (𝓝[>] a ×ˢ 𝓝[<] σ) (𝓝 0)) →
      2 ≤ p →
      (∀ᵐ ω ∂P, Integrable (fun x => ‖U (x, ω) 0‖ ^ 2)) ∧
        Integrable (fun ω => ∫ x, ‖U (x, ω) 0‖ ^ 2) P ∧
        eLpNorm (fun ω => (∫ x, ‖U (x, ω) 0‖ ^ 2) - ∫ ω', (∫ x, ‖U (x, ω') 0‖ ^ 2) ∂P)
            (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (C * p * (σ - a) ^ (1 / 2 : ℝ) * (t - σ)⁻¹) *
            gronwallFactor (2 * C₀) (fun r => curvature S (B r)) a t *
            (1 + curvNorm S B (fun r => curvature S (B r)) σ t 1) ^ 2 := by
  obtain ⟨c, hc, hwick⟩ :=
    exists_eLpNorm_wick_integral_sq_norm_curlDiv_jumpField_le (n := n) (𝔤 := 𝔤) (V := V)
  let D := max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖) ^ 2
  have hD : 0 < D := pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _
  filter_upwards [eventually_ge_atTop (4 * ‖S.bracket.toContinuousBilinearMap‖)] with C₀ hC₀
  refine ⟨c * D, ?_⟩
  intro Ω mΩ 𝓕 P _ W a σ t κ p B Bm qm Q K U
    hW ha haσ hσt ht hBm hBmB hB hH hqm hκ hκhalf hprop hK hU hlim hp
  have hInt := intervalIntegrable_iSup_curvature01_of_twoFormL1LinfNorm_ne_top
    S haσ.le hσt.le hBm hBmB hH
  obtain ⟨qp, hqp, Kp, hKp⟩ := exists_jumpKernel_data S (hσt.trans_le ht) hB
  have hQ := jumpKernel_eq_integral_comp_of_isCovHeatPropagationCurv
    S hB hqm hqp hKp hκ (by linarith) hprop
  have ht' : t ∈ Ioc σ (a + 2) := ⟨hσt, ht⟩
  obtain ⟨_, _, hbound⟩ :=
    exists_norm_curlDivKernel_jump_le_uniform S hBm hInt hB hqm hqp hKp hQ ht'
  have hSmooth (x : Torus2) :=
    contDiffOn_curlDivKernel_jump_source S hB hqm hqp hKp hQ ht' x (hK x)
  have hcont := continuous_curlDivKernel_jump_target S hB hqm hqp hKp hQ ht' hK
  have hMem := hW.memLp_windowField ha haσ hSmooth (fun x => hbound x (hK x)) hcont hU hlim
  have hCurl := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) 0).comp_memLp' hMem
  have hSpatial : ∀ᵐ ω ∂P, Integrable (fun x => ‖U (x, ω) 0‖ ^ 2) := by
    filter_upwards [ae_memLp_two_section_of_memLp_prod hCurl] with ω hω
    exact hω.norm.integrable_sq
  obtain ⟨hExpect, _, hMoment⟩ := hwick S 0 hW ha haσ hBm hInt hB hqm hqp hKp hQ
    hσt ht hK hU hlim hp
  refine ⟨hSpatial, hExpect, hMoment.trans ?_⟩
  let A := c * p * (σ - a) ^ (1 / 2 : ℝ) * (t - σ)⁻¹
  let E := Real.exp (8 * ‖S.bracket.toContinuousBilinearMap‖ *
    ((∫ r in a..σ, ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) +
      ∫ r in σ..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖))
  let H := (1 + weightedCurvatureGradient01L1 S S.bracket B σ t) ^ 2
  have hA : 0 ≤ A := by
    have hp₀ : 0 < p := by linarith
    have hδ := sub_pos.mpr haσ
    have hgap := sub_pos.mpr hσt
    dsimp only [A]
    positivity
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hGr : ENNReal.ofReal E ≤
      gronwallFactor (2 * C₀) (fun r => curvature S (B r)) a t :=
    (ofReal_exp_jump_le_gronwallFactor S (c := 8 * ‖S.bracket.toContinuousBilinearMap‖)
      (by positivity) haσ.le hσt.le le_rfl hBmB).trans
      (gronwallFactor_mono_const (by linarith) _ a t)
  have hWeight : ENNReal.ofReal H ≤ ENNReal.ofReal D *
      (1 + curvNorm S B (fun r => curvature S (B r)) σ t 1) ^ 2 :=
    ofReal_one_add_weightedCurvatureGradient01L1_sq_le_curvNorm S hσt.le
      ((hB.1.mono (prod_mono (Icc_subset_Icc_right ht) Subset.rfl)).of_le (by simp))
  calc
    _ = ENNReal.ofReal A * ENNReal.ofReal E * ENNReal.ofReal H := by
      rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (mul_nonneg hA hE)]
      congr 1
      simp only [A, E, H, Real.sqrt_eq_rpow, div_eq_mul_inv]
      ring
    _ ≤ ENNReal.ofReal A * gronwallFactor (2 * C₀) (fun r => curvature S (B r)) a t *
        (ENNReal.ofReal D * (1 + curvNorm S B (fun r => curvature S (B r)) σ t 1) ^ 2) :=
      mul_le_mul' (mul_le_mul_of_nonneg_left hGr zero_le) hWeight
    _ = _ := by
      have hScale : ENNReal.ofReal A * ENNReal.ofReal D =
          ENNReal.ofReal (c * D * p * (σ - a) ^ (1 / 2 : ℝ) * (t - σ)⁻¹) := by
        rw [mul_comm (ENNReal.ofReal A), ← ENNReal.ofReal_mul hD.le]
        congr 1
        dsimp only [A]
        ring
      rw [← hScale]
      ac_rfl

end YangMillsGlobal.Proofs.Section10

end
