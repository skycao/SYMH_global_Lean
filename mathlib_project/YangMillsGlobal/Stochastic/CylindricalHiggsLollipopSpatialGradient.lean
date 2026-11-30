/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Stochastic.HiggsDerivativeClosedRows

import Mathlib.MeasureTheory.Measure.Haar.Unique
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeKernelRepresentation
import YangMillsGlobal.Stochastic.CylindricalLollipopTerminalVariation
import YangMillsGlobal.Stochastic.RefinedFluctuations
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

/-! # The outgoing Higgs kernel's terminal covariant gradient -/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace YangMillsGlobal

private theorem norm_sq_integral_comp_le_heat_convolution {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r s A : ℝ} (hr : 0 < r) (hs : 0 < s) (x y : Torus2)
    {K L : Torus2 → E →L[ℝ] E} (hK : Continuous K) (hL : Continuous L)
    (hKb : ∀ z, ‖K z‖ ^ 2 ≤ A * torusHeatKernel s (x - z))
    (hLb : ∀ z, ‖L z‖ ≤ torusHeatKernel r (z - y)) :
    ‖∫ z, (K z).comp (L z)‖ ^ 2 ≤ A * torusHeatKernel (r + s) (x - y) := by
  let w (z : Torus2) := torusHeatKernel r (z - y)
  let f (z : Torus2) := Real.sqrt (w z)
  let g (z : Torus2) := f z * ‖K z‖
  have hw : Continuous w :=
    (continuous_torusHeatKernel hr).comp (continuous_id.sub continuous_const)
  have hw₀ (z : Torus2) : 0 ≤ w z := (torusHeatKernel_pos hr _).le
  have hf : Continuous f := hw.sqrt
  have hg : Continuous g := hf.mul hK.norm
  have hf₂ : MemLp f 2 volume :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
      ((hf.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
  have hg₂ : MemLp g 2 volume :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2
      ((hg.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
  have hNorm : ‖∫ z, (K z).comp (L z)‖ ≤ ∫ z, f z * g z := by
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono ((hK.clm_comp hL).norm.integrable_of_hasCompactSupport (.of_compactSpace _))
        ((hf.mul hg).integrable_of_hasCompactSupport (.of_compactSpace _)) fun z => ?_)
    refine ((K z).opNorm_comp_le (L z)).trans ?_
    dsimp only [g]
    rw [← mul_assoc, ← pow_two, show f z ^ 2 = w z from Real.sq_sqrt (hw₀ z),
      mul_comm (w z) ‖K z‖]
    exact mul_le_mul_of_nonneg_left (hLb z) (norm_nonneg (K z))
  have hfMass : (∫ z, f z ^ 2) = 1 := by
    rw [show (fun z => f z ^ 2) = w from funext (fun z => Real.sq_sqrt (hw₀ z))]
    dsimp only [w]
    rw [integral_sub_right_eq_self, integral_torusHeatKernel hr]
  have hCS : (∫ z, f z * g z) ≤ Real.sqrt (∫ z, f z ^ 2) * Real.sqrt (∫ z, g z ^ 2) := by
    simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using
      integral_mul_le_Lp_mul_Lq_of_nonneg (f := f) (g := g) Real.HolderConjugate.two_two
        (ae_of_all _ fun _ => Real.sqrt_nonneg _) (ae_of_all _ fun _ =>
          mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        (by simpa using hf₂) (by simpa using hg₂)
  have hNormSq : ‖∫ z, (K z).comp (L z)‖ ^ 2 ≤ ∫ z, g z ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (hNorm.trans hCS) 2
    rwa [hfMass, Real.sqrt_one, one_mul, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at h
  have hHs : Continuous (fun z => torusHeatKernel s (x - z)) :=
    (continuous_torusHeatKernel hs).comp (continuous_const.sub continuous_id)
  refine hNormSq.trans ((integral_mono
    ((hg.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hw.mul (hHs.const_mul A)).integrable_of_hasCompactSupport (.of_compactSpace _))
    fun z => ?_).trans_eq ?_)
  · change (f z * ‖K z‖) ^ 2 ≤ w z * (A * torusHeatKernel s (x - z))
    rw [mul_pow, show f z ^ 2 = w z from Real.sq_sqrt (hw₀ z)]
    exact mul_le_mul_of_nonneg_left (hKb z) (hw₀ z)
  · calc
      _ = A * ∫ z, torusHeatKernel s (z - x) * torusHeatKernel r (z - y) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [] with z
        rw [← neg_sub x z, torusHeatKernel_neg hs]
        simp only [w, Pi.mul_apply]
        ring
      _ = _ := by rw [integral_torusHeatKernel_mul_sub_sub hs hr, add_comm s r]

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The first covariant derivative has a squared heat bound across the
full lollipop lag. Only the outgoing half-lag contributes curvature mass. -/
theorem exists_norm_sq_higgsLollipop_terminalGradient_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V)
      {B : ℝ → Torus2 → OneFormVal 𝔤} {U s t : ℝ}, IsYMFlowOn S (Ioc 0 U) B →
      ∀ {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) U B K →
        0 < s → s < t → t ≤ U → t - s ≤ 2 → ∀ (j : Fin 2) (y x : Torus2),
          ‖higgsTerminalGradientKernel S B K j s y t x‖ ^ 2 ≤
            C * (1 + (2 * ‖((ContinuousLinearMap.coeLM ℝ).comp
                S.ρStar).toContinuousBilinearMap‖) ^ 2 *
              weightedCurvature01L2Sq S B ((s + t) / 2) t) *
              (t - s)⁻¹ ^ 2 * torusHeatKernel (t - s) (x - y) := by
  obtain ⟨C, hC, hGrad⟩ := exists_norm_sq_higgsTerminalGradientKernel_le
    (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨4 * C, by positivity, ?_⟩
  intro S B U s t hB K hK hs hst ht hLag j y x
  let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  let r := (s + t) / 2
  let K₁ (z : Torus2) := higgsTerminalGradientKernel S B K j r z t x
  let K₂ (z : Torus2) := K s y r z
  let M := 1 + (2 * ‖act.toContinuousBilinearMap‖) ^ 2 * weightedCurvature01L2Sq S B r t
  have hsr : s < r := by dsimp only [r]; linarith
  have hrt : r < t := by dsimp only [r]; linarith
  have hrt₁ : t - r ≤ 1 := by dsimp only [r]; linarith
  have hComp {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hc : c ≤ U)
      (x y : Torus2) : K a y c x = ∫ z, (K b z c x).comp (K a y b z) :=
    Proofs.isCovHeatKernel_comp act S.inner_rhoStar_left hK ha hab hbc hc
      (hB.1.mono fun _ hz => ⟨⟨(ha.trans hab).trans_le hz.1.1, hz.1.2⟩, hz.2⟩) y x
  have hEq : higgsTerminalGradientKernel S B K j s y t x = ∫ z, (K₁ z).comp (K₂ z) :=
    (Proofs.mixedKernelRow_eq_integral_midpoint act hB.1 hK.1 hComp hs hsr hrt ht
      [some j] [] (d := 0) (by decide) y x).2
  have hK₁ : Continuous K₁ :=
    continuous_terminalKernel_sourceSlice
      (contDiffOn_higgsTerminalGradientKernel S ((hs.trans hst).trans_le ht) hB hK j)
      (hs.trans hsr) hrt ht x
  have hK₂ : Continuous K₂ := by
    let s₀ : Ioo (0 : ℝ) r := ⟨s, hs, hsr⟩
    exact (continuous_fundamentalSol_terminal_slice
      (show IsFundamentalSolOn _ U K from hK) (hrt.le.trans ht)).comp
        ((continuous_const (y := s₀)).prodMk ((continuous_const (y := y)).prodMk continuous_id))
  have hK₁b (z : Torus2) : ‖K₁ z‖ ^ 2 ≤ (C * M / (t - r) ^ 2) * torusHeatKernel (t - r) (x - z) :=
    (hGrad S hB hK (hs.trans hsr) hrt ht hrt₁ j z x).trans_eq (by dsimp only [M, act]; ring)
  have hK₂b (z : Torus2) : ‖K₂ z‖ ≤ torusHeatKernel (r - s) (z - y) :=
    Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew act S.inner_rhoStar_left hK
      hs hsr (hrt.le.trans ht) (fun u hu =>
        (contDiff_torusLift_slice hB.1
          (show u ∈ Ioc 0 U from ⟨hs.trans hu.1, hu.2.le.trans (hrt.le.trans ht)⟩)).of_le
            (by simp)) y z
  rw [hEq]
  refine (norm_sq_integral_comp_le_heat_convolution (sub_pos.mpr hsr) (sub_pos.mpr hrt)
    x y hK₁ hK₂ hK₁b hK₂b).trans_eq ?_
  rw [show r - s + (t - r) = t - s by ring, show t - r = (t - s) / 2 by dsimp only [r]; ring]
  rw [div_pow, div_div_eq_mul_div, div_eq_mul_inv]
  simp only [inv_pow]
  dsimp only [M, r, act]
  ring

/-- Integrating the outgoing Higgs gradient's squared kernel in the
source position costs two inverse powers of the positive lag. -/
theorem exists_integral_norm_sq_higgsLollipop_terminalGradient_le (S : YMHSetting n 𝔤 V) :
    ∃ C : ℝ, 0 < C ∧ ∀ {C₀ U : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      0 ≤ C₀ → IsYMFlowOn S (Ioc 0 U) B →
      ∀ {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) U B K →
        let M := gronwallPertLoss S C₀ U B 2
        M ≠ ⊤ → ∀ {s t : ℝ}, 0 < s → s < t → t ≤ U → t - s ≤ 2 →
          ∀ (j : Fin 2) (x : Torus2),
            (∫ y, ‖higgsTerminalGradientKernel S B K j s y t x‖ ^ 2) ≤
              C * M.toReal * (t - s)⁻¹ ^ 2 := by
  obtain ⟨C, hC, hGrad⟩ := exists_norm_sq_higgsLollipop_terminalGradient_le
    (n := n) (𝔤 := 𝔤) (V := V)
  let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  let A := (2 * ‖act.toContinuousBilinearMap‖) ^ 2
  have hA : 0 ≤ A := sq_nonneg _
  refine ⟨C * (1 + A), mul_pos hC (by positivity), ?_⟩
  intro C₀ U B hC₀ hB K hK M hM s t hs hst ht hLag j x
  let r := (s + t) / 2
  let W := weightedCurvature01L2Sq S B r t
  let F := fun u => curvature S (B u)
  let R := curvNorm S B F 0 U 0
  have hsr : s < r := by dsimp only [r]; linarith
  have hrt : r < t := by dsimp only [r]; linarith
  have hW : 0 ≤ W :=
    intervalIntegral.integral_nonneg hrt.le (fun _ hu =>
      mul_nonneg (sub_nonneg.mpr hu.1) (sq_nonneg _))
  have hP : (1 + R) ^ 2 ≤ M := by
    change _ ≤ gronwallFactor C₀ F 0 U * (1 + curvNorm S B F 0 U 2) ^ 2
    rw [← one_mul ((1 + R) ^ 2)]
    exact mul_le_mul' (one_le_gronwallFactor hC₀ F 0 U)
      (pow_le_pow_left' (add_le_add le_rfl (curvNorm_mono_k S B F 0 U (by decide : 0 ≤ 2))) 2)
  have h₁ : 1 ≤ M := by
    have h : (1 : ℝ≥0∞) ≤ 1 + R := le_self_add
    exact (by simpa only [one_pow] using pow_le_pow_left' h 2 :
      (1 : ℝ≥0∞) ≤ (1 + R) ^ 2).trans hP
  have hW₂ : ENNReal.ofReal W ≤ M := by
    have h : ENNReal.ofReal (Real.sqrt W) ≤ R :=
      ofReal_sqrt_weightedCurvature01L2Sq_le_curvNorm S B (hs.trans hsr).le hrt.le ht
    have hSq : ENNReal.ofReal W ≤ R ^ 2 := by
      simpa only [← ENNReal.ofReal_pow (Real.sqrt_nonneg W), Real.sq_sqrt hW] using
        pow_le_pow_left' h 2
    exact hSq.trans ((pow_le_pow_left' (le_add_self : R ≤ 1 + R) 2).trans hP)
  have hWb : 1 + A * W ≤ (1 + A) * M.toReal := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + A), ENNReal.ofReal_toReal hM,
      ENNReal.ofReal_add zero_le_one (mul_nonneg hA hW), ENNReal.ofReal_mul hA,
      ENNReal.ofReal_add zero_le_one hA, ENNReal.ofReal_one, add_mul, one_mul]
    exact add_le_add h₁ (mul_le_mul' le_rfl hW₂)
  let D := C * (1 + A * W) * (t - s)⁻¹ ^ 2
  have hCont : Continuous (fun y => higgsTerminalGradientKernel S B K j s y t x) :=
    continuous_terminalKernel_sourceSlice
      (contDiffOn_higgsTerminalGradientKernel S ((hs.trans hst).trans_le ht) hB hK j) hs hst ht x
  have hδ := sub_pos.mpr hst
  have hHeat : Continuous (fun y => torusHeatKernel (t - s) (x - y)) :=
    (continuous_torusHeatKernel hδ).comp (continuous_const.sub continuous_id)
  calc
    _ ≤ ∫ y, D * torusHeatKernel (t - s) (x - y) :=
      integral_mono ((hCont.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
        ((hHeat.const_mul D).integrable_of_hasCompactSupport (.of_compactSpace _))
        (fun y => hGrad S hB hK hs hst ht hLag j y x)
    _ = D := by
      have hEven : (fun y => torusHeatKernel (t - s) (x - y)) =
          fun y => torusHeatKernel (t - s) (y - x) := by
        funext y
        rw [← neg_sub y x, torusHeatKernel_neg hδ]
      rw [integral_const_mul, hEven, integral_sub_right_eq_self,
        integral_torusHeatKernel hδ, mul_one]
    _ ≤ _ := by
      dsimp only [D]
      rw [mul_assoc C (1 + A)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWb hC.le) (sq_nonneg _)

end YangMillsGlobal

end
