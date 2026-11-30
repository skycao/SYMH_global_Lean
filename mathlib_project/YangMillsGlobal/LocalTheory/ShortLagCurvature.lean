/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.CurvNorm.TwoFormL1LinfNorm
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicCutoffN
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Heat.KernelCurvatureDifference
public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.TimeReflectionCurvatureNorm
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.SmoothData.EnergyIdentity

/-! # Short-lag curvature control

TeX L10295–10307. Estimate the integrated curvature potential on short slabs and
the weighted scalar heat integral on a dyadic lag window.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- TeX L4313–4323 and L10298–10300. Project the order-zero L¹ summand of the
short-slab curvature estimate with the stronger initial-time weight. -/
theorem exists_shortLag_twoFormL1Linf_le_internal (S : YMHSetting n 𝔤 V) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s t T α : ℝ}, 0 ≤ s → s < t → t ≤ T →
      α ∈ Icc (0 : ℝ) 1 → ∀ {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Ioc 0 T) B →
      twoFormL1LinfNorm (fun r => curvature S (B r)) s t ≤
        ENNReal.ofReal (C * (t - s) ^ ((1 - α) / 2)) *
          curvNorm S B (fun r x i j => r ^ (-(1 - α) / 2) • curvature S (B r) x i j)
            0 T 1 := by
  obtain ⟨C, hC, h⟩ := exists_curvNorm_subslab_le_strongerCurvNorm_internal S
  refine ⟨C, hC, ?_⟩
  intro s t T α hs hst ht hα B hB
  exact (twoFormL1LinfNorm_le_curvNorm S B _ s t 1).trans (h hs hst ht hα hB)

/-- TeX L8366–8370 and L10295–10301. Dominate the integrated curvature potential
by the short-slab curvature bound and absorb its exponential into the loss. -/
theorem shortLag_curvaturePotential_loss_le_internal
    (S : YMHSetting n 𝔤 V) {C C₀ ϰ T s t : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hC : 0 < C) (hC₀ : 2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
    let a := (1 - roughDataWeightOf ϰ) / 2
    let I := ∫ r in s..t, curvatureKernelPotentialSup S S.bracket B r
    twoFormL1LinfNorm (fun r => curvature S (B r)) s t ≤
      ENNReal.ofReal (C * (t - s) ^ a) *
        curvNorm S B (fun r x i j => r ^ (-(1 - roughDataWeightOf ϰ) / 2) •
          curvature S (B r) x i j) 0 T 1 →
    ENNReal.ofReal (I * Real.exp I) ≤
      ENNReal.ofReal (C * (1 + 2 * ‖S.bracket.toContinuousBilinearMap‖)) *
        ENNReal.ofReal (T ^ (-a)) * lossFactor S C₀ ϰ T B *
        ENNReal.ofReal ((t - s) ^ a) := by
  intro a I hshort
  let c := 2 * ‖S.bracket.toContinuousBilinearMap‖
  let F := fun r => curvature S (B r)
  let W := curvNorm S B (fun r x i j => r ^ (-(1 - roughDataWeightOf ϰ) / 2) •
    F r x i j) 0 T 1
  let P := 1 + curvNorm S B F 0 T 100 + ENNReal.ofReal (T ^ a) * W
  let G := gronwallFactor C₀ F 0 T
  have hc : 0 ≤ c :=
    mul_nonneg zero_le_two (ContinuousLinearMap.opNorm_nonneg _)
  have hT : 0 < T := (hs.trans hst).trans_le ht
  have hI : ENNReal.ofReal I ≤ ENNReal.ofReal c * twoFormL1LinfNorm F s t := by
    refine (ofReal_intervalIntegral_le_lintegral hst.le fun r _ => ?_).trans ?_
    · exact Real.iSup_nonneg fun x =>
        ContinuousLinearMap.opNorm_nonneg (curvatureHeatPotential S S.bracket (B r) x)
    · rw [twoFormL1LinfNorm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun r => (ofReal_iSup_le_iSup_ofReal _).trans ?_
      rw [ENNReal.mul_iSup]
      refine iSup_mono fun x => ?_
      rw [twoFormNorm_curvature_eq_norm, ← ENNReal.ofReal_mul hc]
      exact ENNReal.ofReal_le_ofReal (norm_curvatureHeatPotential_bracket_le S (B r) x)
  have hExp : ENNReal.ofReal (Real.exp I) ≤ G := by
    have hLocal : ENNReal.ofReal (Real.exp I) ≤ gronwallFactor c F s t := by
      simpa only [I, curvatureKernelPotentialSup, one_mul] using
        ofReal_exp_curvatureHeatPotential_le_gronwallFactor S B (c := 1) zero_le_one hst.le
    exact hLocal.trans ((gronwallFactor_mono_const hC₀ F s t).trans
      (gronwallFactor_mono_interval (hc.trans hC₀) F hs.le ht))
  have hP : 1 ≤ P := le_self_add.trans le_self_add
  have hWeight : W ≤ ENNReal.ofReal (T ^ (-a)) * P ^ (100 : ℕ) := by
    calc
      W = ENNReal.ofReal (T ^ (-a)) * (ENNReal.ofReal (T ^ a) * W) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _),
          ← Real.rpow_add hT, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (T ^ (-a)) * P :=
        mul_le_mul' le_rfl le_add_self
      _ ≤ ENNReal.ofReal (T ^ (-a)) * P ^ (100 : ℕ) := by
        refine mul_le_mul' le_rfl ?_
        simpa only [pow_one] using pow_le_pow_right₀ hP (by norm_num : 1 ≤ (100 : ℕ))
  change twoFormL1LinfNorm F s t ≤ ENNReal.ofReal (C * (t - s) ^ a) * W at hshort
  change ENNReal.ofReal (I * Real.exp I) ≤
    ENNReal.ofReal (C * (1 + c)) * ENNReal.ofReal (T ^ (-a)) *
      (G * P ^ (100 : ℕ)) * ENNReal.ofReal ((t - s) ^ a)
  have hc' : ENNReal.ofReal c ≤ ENNReal.ofReal (1 + c) :=
    ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)
  rw [ENNReal.ofReal_mul' (Real.exp_pos _).le, ENNReal.ofReal_mul hC.le]
  calc
    ENNReal.ofReal I * ENNReal.ofReal (Real.exp I) ≤
        (ENNReal.ofReal c * twoFormL1LinfNorm F s t) * G :=
      mul_le_mul' hI hExp
    _ ≤ (ENNReal.ofReal (1 + c) * (ENNReal.ofReal (C * (t - s) ^ a) * W)) * G :=
      mul_le_mul' (mul_le_mul' hc' hshort) le_rfl
    _ ≤ (ENNReal.ofReal (1 + c) *
          (ENNReal.ofReal (C * (t - s) ^ a) * (ENNReal.ofReal (T ^ (-a)) * P ^ (100 : ℕ)))) *
          G :=
      mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' le_rfl hWeight)) le_rfl
    _ = _ := by
      rw [ENNReal.ofReal_mul hC.le]
      ac_rfl

/-- TeX L10303–10305. The scalar integrand has mass one in space. Restrict the
time integral to the cutoff window and integrate the initial-time weight. -/
theorem exists_integrableOn_weighted_dyadic_torusHeatKernel {η a : ℝ}
    (hη : -2 < η) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {χ : ℝ → ℝ}, χ ∈ dyadicCutoffClass →
      ∀ {N t : ℝ}, 0 < N → 0 < t → ∀ x : Torus2,
        let g (z : ℝ × Torus2) :=
          dyadicCutoffN χ N (t - z.1) * z.1 ^ (η / 2) *
            (t - z.1) ^ a * torusHeatKernel (t - z.1) (x - z.2)
        let D := Ioo (0 : ℝ) t ×ˢ (univ : Set Torus2)
        IntegrableOn g D ∧ t ^ (-η / 2) * (∫ z in D, g z) ≤ C * N ^ (-2 - 2 * a) := by
  obtain ⟨C, hC, hWindow⟩ := exists_rpow_neg_mul_integral_rpow_window_le (c := 16) hη
  refine ⟨(16 : ℝ) ^ a * C, mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hC, ?_⟩
  intro χ hχ N t hN ht x g D
  let U := Ioo (0 : ℝ) t
  let W := Ioc (max 0 (t - 16 / N ^ 2)) t
  let μ := (volume : Measure ℝ).restrict U
  let ν : Measure Torus2 := volume
  let f (s : ℝ) := dyadicCutoffN χ N (t - s) * s ^ (η / 2) * (t - s) ^ a
  let M := (16 / N ^ 2) ^ a
  let m := W.indicator (fun s => M * s ^ (η / 2))
  have hN₂ : 0 < N ^ 2 := pow_pos hN _
  have hM : 0 ≤ M := Real.rpow_nonneg (div_nonneg (by norm_num) hN₂.le) _
  have hχcont : Continuous (fun s : ℝ => dyadicCutoffN χ N (t - s)) :=
    hχ.1.continuous.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hLag : Continuous (fun s : ℝ => t - s) := continuous_const.sub continuous_id
  have hStart : ContinuousOn (fun s : ℝ => s ^ (η / 2)) U :=
    continuous_id.continuousOn.rpow_const fun s hs => Or.inl (show 0 < s from hs.1).ne'
  have hfcont : ContinuousOn f U :=
    (hχcont.continuousOn.mul hStart).mul
      (hLag.continuousOn.rpow_const fun _ _ => Or.inr ha)
  have hf₀ (s : ℝ) (hs : s ∈ U) : 0 ≤ f s :=
    mul_nonneg (mul_nonneg (hχ.2.1 _ (mul_nonneg hN₂.le (sub_pos.mpr hs.2).le)).1
      (Real.rpow_nonneg hs.1.le _)) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
  have hm : Integrable m (volume : Measure ℝ) :=
    (integrable_indicator_iff measurableSet_Ioc).2 ((hWindow N t).1.const_mul M)
  have hm₀ (s : ℝ) : 0 ≤ m s := by
    by_cases hs : s ∈ W
    · rw [show m s = M * s ^ (η / 2) from indicator_of_mem hs _]
      exact mul_nonneg hM (Real.rpow_nonneg ((le_max_left _ _).trans hs.1.le) _)
    · rw [show m s = 0 from indicator_of_notMem hs _]
  have hf_le : ∀ᵐ s ∂μ, f s ≤ m s := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := U) measurableSet_Ioo,
      μ.ae_ne (t - 16 / N ^ 2)] with s hs hne
    by_cases hc : dyadicCutoffN χ N (t - s) = 0
    · simpa only [f, hc, zero_mul] using hm₀ s
    have hsupport := hχ.2.2.1 (Function.mem_support.mpr hc)
    have hlagLower : 1 / (16 * N ^ 2) ≤ t - s := by
      rw [← div_div]
      exact (div_le_iff₀ hN₂).2 (by simpa only [mul_comm] using hsupport.1)
    have hlag₀ : 0 ≤ t - s := (by positivity : 0 ≤ 1 / (16 * N ^ 2)).trans hlagLower
    have hlag : t - s ≤ 16 / N ^ 2 :=
      (le_div_iff₀ hN₂).2 (by simpa only [mul_comm] using hsupport.2)
    have hsW : s ∈ W :=
      ⟨max_lt hs.1 (lt_of_le_of_ne (by linarith) (Ne.symm hne)), hs.2.le⟩
    rw [show m s = M * s ^ (η / 2) from indicator_of_mem hsW _]
    calc
      f s ≤ 1 * s ^ (η / 2) * (t - s) ^ a :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hχ.2.1 _ (mul_nonneg hN₂.le hlag₀)).2
            (Real.rpow_nonneg hs.1.le _)) (Real.rpow_nonneg hlag₀ _)
      _ = (t - s) ^ a * s ^ (η / 2) := by rw [one_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hlag₀ hlag ha) (Real.rpow_nonneg hs.1.le _)
  have hf : Integrable f μ :=
    hm.integrableOn.mono_nonneg (hfcont.aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_mem measurableSet_Ioo).mono hf₀) hf_le
  -- Joint continuity descends from the lift, so Fubini applies on the restricted product.
  have hKernel : ContinuousOn (fun z : ℝ × Torus2 => torusHeatKernel z.1 z.2)
      (Ioi (0 : ℝ) ×ˢ univ) := by
    let π : ℝ × (Fin 2 → ℝ) → ℝ × Torus2 := Prod.map id torusProj
    have hπ : IsOpenQuotientMap π := IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
    rw [continuousOn_iff_continuous_domRestrict]
    apply (hπ.restrictPreimage (Ioi (0 : ℝ) ×ˢ univ)).continuous_comp_iff.mp
    exact continuousOn_iff_continuous_domRestrict.mp contDiffOn_torusHeatKernel_lift.continuousOn
  have hshift : Continuous (fun z : ℝ × Torus2 => (t - z.1, x - z.2)) :=
    (continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)
  have hgcont : ContinuousOn g D :=
    (hfcont.comp continuous_fst.continuousOn fun _ (hz : _ ∈ D) => hz.1).mul
      (hKernel.comp hshift.continuousOn fun _ (hz : _ ∈ D) =>
        ⟨sub_pos.mpr hz.1.2, mem_univ _⟩)
  have hmeasure : (volume : Measure (ℝ × Torus2)).restrict D = μ.prod ν := by
    rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
  have hgm : AEStronglyMeasurable g (μ.prod ν) := by
    rw [← hmeasure]
    exact hgcont.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
  have hRow (s : ℝ) (hs : s ∈ U) : Integrable (fun y : Torus2 => g (s, y)) ν := by
    have hcont : Continuous (fun y : Torus2 => g (s, y)) :=
      hgcont.comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ => ⟨hs, mem_univ _⟩)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hMass (s : ℝ) (hs : s ∈ U) : (∫ y : Torus2, g (s, y) ∂ν) = f s := by
    change (∫ y : Torus2, f s * torusHeatKernel (t - s) (x - y)) = f s
    rw [integral_const_mul, integral_sub_left_eq_self _ volume x,
      integral_torusHeatKernel (sub_pos.mpr hs.2), mul_one]
  have hNorm : (fun s => f s) =ᵐ[μ] fun s => ∫ y, ‖g (s, y)‖ ∂ν := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := U) measurableSet_Ioo]
      with s hs
    rw [← hMass s hs]
    exact integral_congr_ae (Eventually.of_forall fun y => (Real.norm_of_nonneg
      (mul_nonneg (hf₀ s hs) (torusHeatKernel_pos (sub_pos.mpr hs.2) (x - y)).le)).symm)
  have hg : Integrable g (μ.prod ν) :=
    (integrable_prod_iff hgm).2 ⟨(ae_restrict_mem measurableSet_Ioo).mono hRow, hf.congr hNorm⟩
  have hIntegral : (∫ z in D, g z) ≤ M * (∫ s in W, s ^ (η / 2)) := by
    rw [hmeasure, integral_prod _ hg]
    calc
      (∫ s, ∫ y, g (s, y) ∂ν ∂μ) = ∫ s, f s ∂μ :=
        integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono hMass)
      _ ≤ ∫ s, m s ∂μ := integral_mono_ae hf hm.integrableOn hf_le
      _ ≤ ∫ s, m s := setIntegral_le_integral (s := U) hm (Eventually.of_forall hm₀)
      _ = _ := by rw [show m = W.indicator (fun s => M * s ^ (η / 2)) from rfl,
        integral_indicator measurableSet_Ioc, integral_const_mul]
  refine ⟨by rwa [IntegrableOn, hmeasure], ?_⟩
  calc
    t ^ (-η / 2) * (∫ z in D, g z) ≤
        t ^ (-η / 2) * (M * (∫ s in W, s ^ (η / 2))) :=
      mul_le_mul_of_nonneg_left hIntegral (Real.rpow_nonneg ht.le _)
    _ = M * (t ^ (-η / 2) * (∫ s in W, s ^ (η / 2))) := by ac_rfl
    _ ≤ M * (C / N ^ 2) := mul_le_mul_of_nonneg_left (hWindow N t).2 hM
    _ = (16 : ℝ) ^ a * C * N ^ (-2 - 2 * a) := by
      dsimp only [M]
      rw [Real.div_rpow (by norm_num) hN₂.le, ← Real.rpow_natCast_mul hN.le,
        Real.rpow_sub hN, show (-2 : ℝ) = -(2 : ℝ) by rfl, Real.rpow_neg hN.le,
        show N ^ (2 : ℝ) = N ^ (2 : ℕ) from Real.rpow_natCast N 2]
      push_cast
      simp only [div_eq_mul_inv]
      ac_rfl

end YangMillsGlobal.Proofs

end
