/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel
public import YangMillsGlobal.LocalTheory.LocalCutoffNonlinearity
public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Heat.PositiveTimeKernel
public import YangMillsGlobal.YMFlow.FlatHeat.FirstJet
public import YangMillsGlobal.Frozen.SYMHEps.IsSYMHEpsSol
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.RoughDataWeightOf

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.TorusCalculus
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.ParametrixResidualRegularity
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.SlabSmoothApproximation
import YangMillsGlobal.Stochastic.CylindricalKernelCutoffScale
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantDuhamel
import YangMillsGlobal.YMFlow.RoughBackgroundLateHessianLimit
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import YangMillsGlobal.YMFlow.RoughBackgroundSmoothForcedEvolution
import YangMillsGlobal.LocalTheory.LocalCutoffClassical
import YangMillsGlobal.YMFlow.Gauge.ChartSmoothBootstrap

/-! # Covariant Duhamel restarts and smooth responses on positive slabs -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal TensorProduct Topology

namespace YangMillsGlobal.Proofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem cutoff_continuous_kernel_history
    {T a : ℝ} (haT : a ≤ T)
    {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hK : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) =>
      K z.1 (torusProj z.2.1) z.2.2.1 (torusProj z.2.2.2))
      {z | 0 < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 ≤ T}) :
    ContinuousOn (fun z : (ℝ × Torus2) × Torus2 => K z.1.1 z.1.2 a z.2)
      ((Ioo 0 a ×ˢ univ) ×ˢ univ) := by
  let P : (ℝ × (Fin 2 → ℝ)) × (Fin 2 → ℝ) → (ℝ × Torus2) × Torus2 :=
    Prod.map (Prod.map id torusProj) torusProj
  have hP : IsOpenQuotientMap P :=
    (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap).prodMap torusProj_isOpenQuotientMap
  rw [continuousOn_iff_continuous_domRestrict]
  apply (hP.restrictPreimage ((Ioo (0 : ℝ) a ×ˢ (univ : Set Torus2)) ×ˢ
    (univ : Set Torus2))).continuous_comp_iff.mp
  let Q (z : (ℝ × (Fin 2 → ℝ)) × (Fin 2 → ℝ)) := (z.1.1, z.1.2, a, z.2)
  have hQ : Continuous Q := (continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd))
  exact hK.comp_continuous (hQ.comp continuous_subtype_val)
    (fun z => ⟨z.2.1.1.1, z.2.1.1.2, haT⟩)

private theorem cutoff_integral_kernel_history_norm_le
    {s a : ℝ} (hsa : s < a) (y : Torus2)
    {K R : Torus2 → E →L[ℝ] E} {M D : ℝ} (hD : 0 ≤ D)
    (hK : ∀ x, ‖K x‖ ≤ M * torusHeatKernel (a - s) (x - y))
    (hR : ∀ x, ‖R x‖ ≤ D) (v : E) :
    (∫ x, ‖R x (K x v)‖) ≤ D * M * ‖v‖ := by
  have hd : 0 < a - s := sub_pos.mpr hsa
  have hdom : Integrable (fun x : Torus2 =>
      (D * M * ‖v‖) * torusHeatKernel (a - s) (x - y)) :=
    ((continuous_torusHeatKernel hd).comp (continuous_id.sub continuous_const)).const_mul _
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  calc
    _ ≤ ∫ x : Torus2, (D * M * ‖v‖) * torusHeatKernel (a - s) (x - y) := by
      apply integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) hdom
      refine .of_forall fun x => ((R x).le_opNorm _).trans ?_
      have h := ((K x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hK x) (norm_nonneg v))
      calc
        _ ≤ D * ((M * torusHeatKernel (a - s) (x - y)) * ‖v‖) :=
          mul_le_mul (hR x) h (norm_nonneg _) hD
        _ = _ := by ring
    _ = _ := by
      rw [integral_const_mul, integral_sub_right_eq_self, integral_torusHeatKernel hd, mul_one]

private theorem cutoff_compose_history [CompleteSpace E]
    {T a : ℝ} (haT : a ≤ T)
    {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hK : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) =>
      K z.1 (torusProj z.2.1) z.2.2.1 (torusProj z.2.2.2))
      {z | 0 < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 ≤ T})
    {R : Torus2 → E →L[ℝ] E} (hR : Continuous R)
    {F : ℝ → Torus2 → E}
    (hF : ContinuousOn (Function.uncurry F) (Ioo 0 a ×ˢ univ))
    {M : ℝ} (hM : 0 ≤ M)
    (hKernel : ∀ s ∈ Ioo 0 a, ∀ y x, ‖K s y a x‖ ≤ M * torusHeatKernel (a - s) (x - y))
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 a))
    (hbound : ∀ s ∈ Ioo 0 a, ∀ y, ‖F s y‖ ≤ g s)
    (hIntA : ∀ x, IntegrableOn (fun z : ℝ × Torus2 => K z.1 z.2 a x (F z.1 z.2))
      (Ioo 0 a ×ˢ univ)) :
    (∫ x, R x (∫ z in Ioo 0 a ×ˢ univ, K z.1 z.2 a x (F z.1 z.2))) =
      ∫ z in Ioo 0 a ×ˢ univ, ∫ x, R x (K z.1 z.2 a x (F z.1 z.2)) := by
  let I := Ioo (0 : ℝ) a ×ˢ (univ : Set Torus2)
  let μ := (volume : Measure (ℝ × Torus2)).restrict I
  let f (z : (ℝ × Torus2) × Torus2) := R z.2 (K z.1.1 z.1.2 a z.2 (F z.1.1 z.1.2))
  have hI : MeasurableSet I := measurableSet_Ioo.prod MeasurableSet.univ
  have hfc : ContinuousOn f (I ×ˢ univ) :=
    (hR.comp continuous_snd).continuousOn.clm_apply
      ((cutoff_continuous_kernel_history haT hK).clm_apply
        (hF.comp continuous_fst.continuousOn (fun _ hz => hz.1)))
  have hfm : AEStronglyMeasurable f (μ.prod volume) := by
    dsimp only [μ]
    rw [Measure.restrict_prod_eq_prod_univ (s := I), ← Measure.volume_eq_prod]
    exact hfc.aestronglyMeasurable (hI.prod MeasurableSet.univ)
  let D := ‖(⟨R, hR⟩ : C(Torus2, E →L[ℝ] E))‖
  have hRD (x : Torus2) : ‖R x‖ ≤ D :=
    ContinuousMap.norm_coe_le_norm (⟨R, hR⟩ : C(Torus2, E →L[ℝ] E)) x
  have hDom : Integrable (fun z : ℝ × Torus2 => (D * M) * g z.1) μ := by
    rw [show μ = ((volume : Measure ℝ).restrict (Ioo 0 a)).prod volume by
      dsimp only [μ, I]
      rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]]
    simpa only [mul_one] using (hg.const_mul (D * M)).mul_prod
      (integrable_const (1 : ℝ) : Integrable (fun _ : Torus2 => (1 : ℝ)) volume)
  have hD : 0 ≤ D := norm_nonneg (⟨R, hR⟩ : C(Torus2, E →L[ℝ] E))
  have hfi : Integrable f (μ.prod volume) := by
    refine (integrable_prod_iff hfm).mpr ⟨?_, ?_⟩
    · exact ae_restrict_of_forall_mem hI fun z hz => (hfc.comp_continuous
        (continuous_const.prodMk continuous_id) (fun _ => ⟨hz, mem_univ _⟩))
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)
    · apply hDom.mono_nonneg hfm.norm.integral_prod_right'
        (.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _)
      refine ae_restrict_of_forall_mem hI fun z hz => ?_
      exact (cutoff_integral_kernel_history_norm_le hz.1.2 z.2 hD
        (hKernel z.1 hz.1 z.2) hRD (F z.1 z.2)).trans
        (mul_le_mul_of_nonneg_left (hbound z.1 hz.1 z.2) (mul_nonneg hD hM))
  change (∫ x, R x (∫ z, K z.1 z.2 a x (F z.1 z.2) ∂μ)) = ∫ z, (∫ x, f (z, x)) ∂μ
  calc
    _ = ∫ x, ∫ z, f (z, x) ∂μ := by
      refine integral_congr_ae (.of_forall fun x => ?_)
      exact ((R x).integral_comp_comm (hIntA x)).symm
    _ = _ := (integral_integral_swap (f := fun z x => f (z, x)) hfi).symm

/-- Internal. Restart a Duhamel integral across a positive intermediate time. The Gaussian
envelope bounds the history integrals needed for the change of integration order. -/
theorem cutoff_duhamel_restart [CompleteSpace E]
    {T a t : ℝ} (ha : 0 < a) (hat : a < t) (ht : t ≤ T)
    {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hK : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) =>
      K z.1 (torusProj z.2.1) z.2.2.1 (torusProj z.2.2.2))
      {z | 0 < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 ≤ T})
    {F : ℝ → Torus2 → E}
    (hF : ContinuousOn (Function.uncurry F) (Ioo 0 a ×ˢ univ))
    {G M : ℝ} (hM : 0 ≤ M)
    (hKernel : ∀ s ∈ Ioo 0 a, ∀ y x, ‖K s y a x‖ ≤ M * torusHeatKernel (a - s) (x - y))
    (hbound : ∀ s ∈ Ioo 0 a, ∀ y, ‖F s y‖ ≤ G * s ^ (-(3 / 4 : ℝ)))
    (x : Torus2)
    (hcomp : ∀ s ∈ Ioo 0 a, ∀ y,
      K s y t x = ∫ w, (K a w t x).comp (K s y a w))
    (hIntA : ∀ w, IntegrableOn (fun z : ℝ × Torus2 => K z.1 z.2 a w (F z.1 z.2))
      (Ioo 0 a ×ˢ univ))
    (hInt : IntegrableOn (fun z : ℝ × Torus2 => K z.1 z.2 t x (F z.1 z.2))
      (Ioo 0 t ×ˢ univ)) :
    (∫ z in Ioo 0 t ×ˢ univ, K z.1 z.2 t x (F z.1 z.2)) =
      (∫ w, K a w t x (∫ z in Ioo 0 a ×ˢ univ, K z.1 z.2 a w (F z.1 z.2))) +
        ∫ z in Ioo a t ×ˢ univ, K z.1 z.2 t x (F z.1 z.2) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let R (w : Torus2) := K a w t (torusProj ξ)
  have hR : Continuous R := continuous_of_continuous_comp_torusProj (continuousOn_univ.mp
    (hK.comp (show Continuous (fun y : Fin 2 → ℝ => (a, y, t, ξ)) from
      continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
      (fun _ _ => ⟨ha, hat, ht⟩)))
  have hg : IntegrableOn (fun r : ℝ => G * r ^ (-(3 / 4 : ℝ))) (Ioo 0 a) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < -(3 / 4 : ℝ)))).const_mul G
  rw [cutoff_compose_history (hat.le.trans ht) hK hR hF hM hKernel hg hbound hIntA]
  have hEq : ∀ᵐ z ∂(volume.restrict (Ioo 0 a ×ˢ (univ : Set Torus2))),
      K z.1 z.2 t (torusProj ξ) (F z.1 z.2) = ∫ w, R w (K z.1 z.2 a w (F z.1 z.2)) := by
    refine ae_restrict_of_forall_mem (measurableSet_Ioo.prod MeasurableSet.univ) fun z hz => ?_
    have hrow : Continuous (fun w => K z.1 z.2 a w) :=
      (cutoff_continuous_kernel_history (hat.le.trans ht) hK).comp_continuous
        (continuous_const.prodMk continuous_id) (fun _ => ⟨hz, mem_univ _⟩)
    have hi : Integrable (fun w => (R w).comp (K z.1 z.2 a w)) :=
      (hR.clm_comp hrow).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [hcomp z.1 hz.1 z.2, ContinuousLinearMap.integral_apply hi]
    rfl
  rw [← integral_congr_ae hEq, ← setIntegral_union]
  · apply setIntegral_congr_set
    have hnull : ∀ᵐ z : ℝ × Torus2 ∂volume, z.1 ≠ a := by
      rw [Measure.volume_eq_prod]
      have hmeas : MeasurableSet {z : ℝ × Torus2 | z.1 ≠ a} :=
        (measurableSet_singleton a).compl.preimage measurable_fst
      have hne : ∀ᵐ r : ℝ ∂volume, r ≠ a := by
        change ∀ᵐ r : ℝ ∂volume, r ∈ ({a} : Set ℝ)ᶜ
        exact ae_iff.mpr (by simp)
      exact (Measure.ae_prod_iff_ae_ae hmeas).mpr (hne.mono fun _ hz => .of_forall fun _ => hz)
    filter_upwards [hnull] with z hz
    simp only [mem_union, mem_prod, mem_univ, and_true, mem_Ioo, eq_iff_iff]
    have h := lt_or_gt_of_ne hz
    constructor
    · intro h'
      exact h.elim (fun h => Or.inl ⟨h'.1, h⟩) (fun h => Or.inr ⟨h, h'.2⟩)
    · rintro (h' | h')
      · exact ⟨h'.1, h'.2.trans hat⟩
      · exact ⟨ha.trans h'.1, h'.2⟩
  · exact disjoint_left.mpr (fun z h₁ h₂ => (not_lt_of_gt h₁.1.2) h₂.1.1)
  · exact measurableSet_Ioo.prod MeasurableSet.univ
  · exact hInt.mono_set (prod_mono_left (Ioo_subset_Ioo_right hat.le))
  · exact hInt.mono_set (prod_mono_left (Ioo_subset_Ioo_left ha.le))


private theorem cutoff_restart_with_homogeneous [CompleteSpace E]
    {T a t : ℝ} (ha : 0 < a) (hat : a < t) (ht : t ≤ T)
    {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hK : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) =>
      K z.1 (torusProj z.2.1) z.2.2.1 (torusProj z.2.2.2))
      {z | 0 < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 ≤ T})
    {F W v : ℝ → Torus2 → E}
    (hF : ContinuousOn (Function.uncurry F) (Ioo 0 a ×ˢ univ))
    (hW : Continuous (W a)) (hv : Continuous (v a))
    {G M : ℝ} (hM : 0 ≤ M)
    (hKernel : ∀ s ∈ Ioo 0 a, ∀ y x, ‖K s y a x‖ ≤ M * torusHeatKernel (a - s) (x - y))
    (hbound : ∀ s ∈ Ioo 0 a, ∀ y, ‖F s y‖ ≤ G * s ^ (-(3 / 4 : ℝ)))
    (x : Torus2)
    (hcomp : ∀ s ∈ Ioo 0 a, ∀ y, K s y t x = ∫ w, (K a w t x).comp (K s y a w))
    (hhom : (∫ w, K a w t x (v a w)) = v t x)
    (hMild : ∀ s ∈ Ioc 0 T, ∀ y,
      IntegrableOn (fun z : ℝ × Torus2 => K z.1 z.2 s y (F z.1 z.2)) (Ioo 0 s ×ˢ univ) ∧
      W s y = v s y + ∫ z in Ioo 0 s ×ˢ univ, K z.1 z.2 s y (F z.1 z.2)) :
    W t x = (∫ w, K a w t x (W a w)) +
      ∫ z in Ioo a t ×ˢ univ, K z.1 z.2 t x (F z.1 z.2) := by
  have haT : a ∈ Ioc 0 T := ⟨ha, hat.le.trans ht⟩
  have htT : t ∈ Ioc 0 T := ⟨ha.trans hat, ht⟩
  let hist (w : Torus2) := ∫ z in Ioo 0 a ×ˢ univ, K z.1 z.2 a w (F z.1 z.2)
  have hHist (w : Torus2) : hist w = W a w - v a w := by
    rw [(hMild a haT w).2, add_sub_cancel_left]
  have hHistCont : Continuous hist := (hW.sub hv).congr fun w => (hHist w).symm
  have hKrow : Continuous (fun w => K a w t x) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    apply continuous_of_continuous_comp_torusProj
    apply continuousOn_univ.mp
    have hMap : Continuous (fun y : Fin 2 → ℝ => (a, y, t, ξ)) :=
      continuous_const.prodMk (continuous_id.prodMk continuous_const)
    exact hK.comp hMap.continuousOn (fun _ _ => ⟨ha, hat, ht⟩)
  have hIntV := (hKrow.clm_apply hv).integrable_of_hasCompactSupport
    (μ := volume) (.of_compactSpace _)
  have hIntHist := (hKrow.clm_apply hHistCont).integrable_of_hasCompactSupport
    (μ := volume) (.of_compactSpace _)
  have hadd : (∫ w, K a w t x (W a w)) = v t x + ∫ w, K a w t x (hist w) := by
    have hw (w : Torus2) : K a w t x (W a w) =
        K a w t x (v a w) + K a w t x (hist w) := by
      rw [← map_add, hHist, add_comm (v a w), sub_add_cancel]
    simp_rw [hw]
    rw [integral_add hIntV hIntHist, hhom]
  rw [(hMild t htT x).2,
    cutoff_duhamel_restart ha hat ht hK hF hM hKernel hbound x hcomp
      (fun w => (hMild a haT w).1) (hMild t htT x).1, hadd]
  exact (add_assoc _ _ _).symm


private theorem cutoff_kernel_row_continuousOn
    {T a t : ℝ} (ha : 0 ≤ a) (ht : t ≤ T)
    {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hK : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) =>
      K z.1 (torusProj z.2.1) z.2.2.1 (torusProj z.2.2.2))
      {z | 0 < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 ≤ T}) (x : Torus2) :
    ContinuousOn (fun z : ℝ × Torus2 => K z.1 z.2 t x) (Ioo a t ×ˢ univ) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  apply continuousOn_torus_slab_of_lift
  let Q (z : ℝ × (Fin 2 → ℝ)) := (z.1, z.2, t, ξ)
  have hQ : Continuous Q := continuous_fst.prodMk
    (continuous_snd.prodMk continuous_const)
  exact hK.comp hQ.continuousOn (fun _ hz => ⟨ha.trans_lt hz.1.1, hz.1.2, ht⟩)

private theorem cutoff_kernel_row_integral_norm_le {d M N : ℝ} (hd : 0 < d) (hM : 0 ≤ M)
    (x : Torus2) {K : Torus2 → E →L[ℝ] E} {f : Torus2 → E}
    (hK : ∀ y, ‖K y‖ ≤ M * torusHeatKernel d (x - y)) (hf : ∀ y, ‖f y‖ ≤ N) :
    (∫ y, ‖K y (f y)‖) ≤ M * N := by
  have hdom : Integrable (fun y : Torus2 => (M * N) * torusHeatKernel d (x - y)) :=
    ((continuous_torusHeatKernel hd).comp (continuous_const.sub continuous_id)).const_mul _
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  calc
    _ ≤ ∫ y : Torus2, (M * N) * torusHeatKernel d (x - y) := by
      apply integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) hdom
      refine .of_forall fun y => ((K y).le_opNorm _).trans ?_
      calc
        _ ≤ (M * torusHeatKernel d (x - y)) * N :=
          mul_le_mul (hK y) (hf y) (norm_nonneg _)
            (mul_nonneg hM (torusHeatKernel_pos hd _).le)
        _ = _ := by ring
    _ = _ := by
      let r : ℝ≥0 := ⟨d, hd.le⟩
      have hMass : (∫ y, torusHeatKernel d (x - y)) = 1 := by
        have h := flatHeatEvolution_apply_pos_kernel_sub (t := r) hd
          (ContinuousMap.const Torus2 (1 : ℝ)) x
        simpa only [flatHeatEvolution_const, ContinuousMap.const_apply, smul_eq_mul, mul_one,
          show (r : ℝ) = d from rfl] using h.symm
      rw [integral_const_mul, hMass, mul_one]

/-- Internal. On a positive window, a uniformly bounded force gives an integrable kernel
product. The norm of the time-space integral is bounded by the Gaussian constant times
the force bound and the window length. -/
theorem cutoff_positiveDuhamel_bound [CompleteSpace E]
    {T a t : ℝ} (ha : 0 ≤ a) (hat : a < t) (ht : t ≤ T)
    {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hK : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) =>
      K z.1 (torusProj z.2.1) z.2.2.1 (torusProj z.2.2.2))
      {z | 0 < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 ≤ T})
    {F : ℝ → Torus2 → E} (hF : ContinuousOn (Function.uncurry F) (Ioo a t ×ˢ univ))
    {M ε : ℝ} (hM : 0 ≤ M)
    (hKernel : ∀ s ∈ Ioo a t, ∀ y x, ‖K s y t x‖ ≤ M * torusHeatKernel (t - s) (x - y))
    (hε : ∀ s ∈ Ioo a t, ∀ y, ‖F s y‖ ≤ ε) (x : Torus2) :
    let f := fun z : ℝ × Torus2 => K z.1 z.2 t x (F z.1 z.2)
    IntegrableOn f (Ioo a t ×ˢ univ) ∧
      (∫ z in Ioo a t ×ˢ univ, f z) = (∫ s in a..t, ∫ y, f (s, y)) ∧
      ‖∫ z in Ioo a t ×ˢ univ, f z‖ ≤ M * ε * (t - a) := by
  intro f
  let μ := (volume : Measure ℝ).restrict (Ioo a t)
  have hμ : (volume : Measure (ℝ × Torus2)).restrict (Ioo a t ×ˢ univ) = μ.prod volume := by
    change _ = ((volume : Measure ℝ).restrict (Ioo a t)).prod volume
    rw [Measure.restrict_prod_eq_prod_univ, Measure.volume_eq_prod]
  have hfc : ContinuousOn f (Ioo a t ×ˢ univ) :=
    (cutoff_kernel_row_continuousOn ha ht hK x).clm_apply hF
  have hfm : AEStronglyMeasurable f (μ.prod volume) := hμ ▸ hfc.aestronglyMeasurable
    (measurableSet_Ioo.prod MeasurableSet.univ)
  let g (s : ℝ) := ∫ y, ‖f (s, y)‖
  have hg : ∀ᵐ s ∂μ, g s ≤ M * ε :=
    ae_restrict_of_forall_mem measurableSet_Ioo (fun s hs =>
      cutoff_kernel_row_integral_norm_le (sub_pos.mpr hs.2) hM x
        (fun y => hKernel s hs y x) (hε s hs))
  have hBound : Integrable (fun _ : ℝ => M * ε) μ := integrable_const _
  have hgI : Integrable g μ :=
    hBound.mono_nonneg hfm.norm.integral_prod_right' (.of_forall fun _ => integral_nonneg
      (fun _ => norm_nonneg _)) hg
  have hi : Integrable f (μ.prod volume) := (integrable_prod_iff hfm).mpr
    ⟨ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
      (hfc.comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ => ⟨hs, mem_univ _⟩)).integrable_of_hasCompactSupport (.of_compactSpace _),
      hgI⟩
  refine ⟨by rwa [IntegrableOn, hμ], ?_, ?_⟩
  · rw [hμ, integral_prod f hi, intervalIntegral.integral_of_le hat.le,
      ← restrict_Ioo_eq_restrict_Ioc]
  · rw [hμ]
    refine (norm_integral_le_integral_norm f).trans ?_
    rw [integral_prod (fun z => ‖f z‖) hi.norm]
    calc
      (∫ s, g s ∂μ) ≤ ∫ _ : ℝ, M * ε ∂μ := integral_mono_ae hgI hBound hg
      _ = M * ε * (t - a) := by
        simp only [integral_const, smul_eq_mul, measureReal_def, μ, Measure.restrict_apply_univ,
          Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hat.le), mul_comm]

section CutoffPair

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

/-- Internal. The coordinate mild equations of the recomposed cutoff field restart at any
positive intermediate time. -/
theorem cutoffMildIdentity_positiveSlab (S : YMHSetting n 𝔤 V)
    {κ η T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {H₀ : TestDual V}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsInitialClassFlow S κ T A₀ B) (hκ : κ < 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (hp : IsCovHeatKernel (higgsAct S) T B p)
    {v : ℝ → Torus2 → V} (hv : IsCovHeatPropagation (higgsAct S) η T B H₀ v)
    {CA : 𝔤 →ₗ[ℝ] 𝔤} {CΦ : V →ₗ[ℝ] V} {L U : ℝ → Torus2 → Y}
    (hMild : CutoffMildIdentity S T B CA CΦ q p v L U)
    (hW : ContinuousOn (Function.uncurry (U - L)) (Ioc 0 T ×ˢ univ))
    (hF : ContinuousOn (Function.uncurry (cutoffNonlinearity S B CA CΦ U)) (Ioc 0 T ×ˢ univ))
    {G : ℝ} (hG : ∀ s ∈ Ioc 0 T, ∀ y,
      ‖cutoffNonlinearity S B CA CΦ U s y‖ ≤ G * s ^ (-(3 / 4 : ℝ)))
    {a t : ℝ} (ha : 0 < a) (hat : a < t) (ht : t ≤ T) (x : Torus2) :
    let W := U - L
    let F := cutoffNonlinearity S B CA CΦ U
    (W t x).fst = (∫ w, q a w t x (W a w).fst) +
      (∫ z : ℝ × Torus2 in Ioo a t ×ˢ univ, q z.1 z.2 t x (F z.1 z.2).fst) ∧
    (W t x).snd = (∫ w, p a w t x (W a w).snd) +
      (∫ z : ℝ × Torus2 in Ioo a t ×ˢ univ, p z.1 z.2 t x (F z.1 z.2).snd) := by
  intro W F
  let connComplete : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ _
  let higgsComplete : CompleteSpace V := FiniteDimensional.complete ℝ _
  let fst := WithLp.fstL 2 ℝ (OneFormVal 𝔤) V
  let snd := WithLp.sndL 2 ℝ (OneFormVal 𝔤) V
  have haT : a ≤ T := hat.le.trans ht
  have hsub : Ioo 0 a ⊆ Ioc 0 T := fun _ hs => ⟨hs.1, hs.2.le.trans haT⟩
  have hpos : Icc a T ⊆ Ioc 0 T := fun _ hs => ⟨ha.trans_le hs.1, hs.2⟩
  have hBsm := hB.1.2.1.1
  have hSmooth := hBsm.mono (prod_mono_left hpos)
  have hWa : Continuous (W a) := hW.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨⟨ha, haT⟩, mem_univ _⟩)
  have hva : Continuous (v a) := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice hv.1.1 ⟨ha, haT⟩).continuous
  have hPair (s : ℝ) (hs : s ∈ Ioc 0 T) (y : Torus2) :=
    hMild s hs y
  have hConn (s : ℝ) (hs : s ∈ Ioc 0 T) (y : Torus2) :
      IntegrableOn (fun z : ℝ × Torus2 => q z.1 z.2 s y (F z.1 z.2).fst)
        (Ioo 0 s ×ˢ univ) ∧
      (W s y).fst = (0 : OneFormVal 𝔤) +
        ∫ z : ℝ × Torus2 in Ioo 0 s ×ˢ univ, q z.1 z.2 s y (F z.1 z.2).fst := by
    obtain ⟨hi, h⟩ := hPair s hs y
    refine ⟨fst.integrable_comp hi, ?_⟩
    have hh := congrArg fst h
    rw [map_add, ← fst.integral_comp_comm hi] at hh
    exact hh
  have hHiggs (s : ℝ) (hs : s ∈ Ioc 0 T) (y : Torus2) :
      IntegrableOn (fun z : ℝ × Torus2 => p z.1 z.2 s y (F z.1 z.2).snd)
        (Ioo 0 s ×ˢ univ) ∧
      (W s y).snd = v s y + ∫ z : ℝ × Torus2 in Ioo 0 s ×ˢ univ,
        p z.1 z.2 s y (F z.1 z.2).snd := by
    obtain ⟨hi, h⟩ := hPair s hs y
    refine ⟨snd.integrable_comp hi, ?_⟩
    have hh := congrArg snd h
    rw [map_add, ← snd.integral_comp_comm hi] at hh
    exact hh
  constructor
  · obtain ⟨M, hM⟩ := hB.exists_norm_isCovHeatKernelCurv_le_uniform hκ hq
    exact cutoff_restart_with_homogeneous ha hat ht (K := q) hq.1.continuousOn
      (F := fun s y => (F s y).fst) (W := fun s y => (W s y).fst) (v := fun _ _ => 0)
      (fst.continuous.comp_continuousOn (hF.mono (prod_mono_left hsub)))
      (fst.continuous.comp hWa) continuous_const M.coe_nonneg
      (fun s hs y w => hM s a hs.1 hs.2 haT y w)
      (fun s hs y => (WithLp.norm_fst_le _ (F s y)).trans (hG s (hsub hs) y)) x
      (fun s hs y => isCovHeatKernelCurv_bracket_comp S hB.1.2.1 hq hs.1 hs.2 hat ht y x)
      (by simp) hConn
  · have hvClass : IsClassicalSolOn (fun s => covLap (higgsAct S) (B s)) (Icc a T) v :=
      ⟨hv.1.1.mono (prod_mono_left hpos), fun s hs => hv.1.2 s (interior_mono hpos hs)⟩
    have hvProp := integral_covHeatKernel_apply_classical_eq (higgsAct S) S.inner_rhoStar_left hp
      le_rfl ha hat ht hSmooth hvClass x
    refine cutoff_restart_with_homogeneous ha hat ht (K := p) hp.1.continuousOn
      (F := fun s y => (F s y).snd) (W := fun s y => (W s y).snd) (v := v)
      (snd.continuous.comp_continuousOn (hF.mono (prod_mono_left hsub)))
      (snd.continuous.comp hWa) hva (M := 1) zero_le_one ?_
      (fun s hs y => (WithLp.norm_snd_le _ (F s y)).trans (hG s (hsub hs) y)) x
      (fun s hs y => isCovHeatKernel_comp (higgsAct S) S.inner_rhoStar_left hp hs.1 hs.2
        hat ht hSmooth y x) hvProp hHiggs
    intro s hs y w
    rw [one_mul]
    refine norm_isCovHeatKernel_le_torusHeatKernel_of_skew (higgsAct S)
      S.inner_rhoStar_left hp hs.1 hs.2 haT (fun r hr => ?_) y w
    exact (contDiff_torusLift_slice hBsm ⟨hs.1.trans hr.1, hr.2.le.trans haT⟩).of_le (by simp)

end CutoffPair


section CurvedApproximation

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem cutoff_curved_variation_on_slab (S : YMHSetting n 𝔤 V)
    {T a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {u G : ℝ → C(Torus2, OneFormVal 𝔤)}
    (hu : ContinuousOn u (Icc a b)) (hG : ContinuousOn G (Icc a b))
    (hu₂ : ∀ r ∈ Ioo a b, ContDiff ℝ 2 (u r ∘ torusProj))
    (hEq : ∀ r ∈ Ioo a b, ∃ P : C(Torus2, OneFormVal 𝔤),
      HasDerivAt u (P + G r) r ∧ ∀ x, P x = covLapCurv S S.bracket (B r) (u r) x)
    (x : Torus2) :
    u b x = (∫ y, q a y b x (u a y)) + ∫ r in a..b, ∫ y, q r y b x (G r y) := by
  let d := a / 2
  have hd : 0 < d := half_pos ha
  have hda : d < a := half_lt_self ha
  have hB' : IsYMFlowOn S (Icc 0 (T - d)) (fun s => B (d + s)) :=
    (hB.comp_const_add d).mono fun s hs =>
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hq' := IsCovHeatKernelCurv.comp_const_add S S.bracket hd.le hq
  have hSub (s : ℝ) (hs : s ∈ Icc (a - d) (b - d)) : d + s ∈ Icc a b :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hSub' (s : ℝ) (hs : s ∈ Ioo (a - d) (b - d)) : d + s ∈ Ioo a b :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hRep := covariantCurvature_variationOfConstants S S.bracket S.inner_bracket_left
    (sub_pos.mpr hda) (sub_lt_sub_right hab d) (sub_le_sub_right hb d) hB' hq'
    (fun s => u (d + s)) (fun s => G (d + s))
    (hu.comp (continuous_const.add continuous_id).continuousOn hSub)
    (hG.comp (continuous_const.add continuous_id).continuousOn hSub)
    (fun s hs => hu₂ _ (hSub' s hs))
    (fun s hs => by
      obtain ⟨P, hP, hVal⟩ := hEq _ (hSub' s hs)
      refine ⟨P, ?_, hVal⟩
      simpa only [Function.comp_def, one_smul] using
        hP.scomp s ((hasDerivAt_id s).const_add d)) x
  have ha' : d + (a - d) = a := by ring
  have hb' : d + (b - d) = b := by ring
  simp only [ha', hb'] at hRep
  rw [intervalIntegral.integral_comp_add_left (fun r => ∫ y, q r y b x (G r y)) d, ha', hb']
    at hRep
  exact hRep

/-- Internal. Uniformly approximate a continuous force on a positive window. Each smooth
approximation gives a smooth zero-datum connection response represented by the curved kernel. -/
theorem cutoff_exists_smooth_curved_response_approx (S : YMHSetting n 𝔤 V)
    {T a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {F : ℝ → Torus2 → OneFormVal 𝔤}
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : ℝ → Torus2 → OneFormVal 𝔤) (u P : ℝ → C(Torus2, OneFormVal 𝔤)),
      ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => G z.1 (torusProj z.2)) ∧
      (∀ s ∈ Icc a b, ∀ y, ‖G s y - F s y‖ ≤ ε) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
        (Icc a b ×ˢ univ) ∧ u a = 0 ∧
      (∀ s ∈ Ioo a b, HasDerivAt u (P s) s ∧ ∀ y,
        P s y = covLapCurv S S.bracket (B s) (u s) y + G s y) ∧
      ∀ t ∈ Ioc a b, ∀ x, u t x = ∫ s in a..t, ∫ y, q s y t x (G s y) := by
  obtain ⟨g, hg, hgS, hgClose⟩ :=
    exists_smooth_lift_uniform_approx_on_Icc_slab a b hab.le hF hε
  let G (s : ℝ) : C(Torus2, OneFormVal 𝔤) :=
    ⟨fun x => g (s, x), hg.comp (continuous_const.prodMk continuous_id)⟩
  have hG : Continuous G := ContinuousMap.continuous_of_continuous_uncurry _ hg
  have hBg := hB.1.mono (prod_mono_left (show Icc a b ⊆ Ioc 0 T from
    fun _ hs => ⟨ha.trans_le hs.1, hs.2.trans hb⟩))
  obtain ⟨u, P, hu, hUa, _, hDer⟩ := exists_smooth_forcedCovLapCurvSlab_zero S S.bracket
    hab (G := fun s x => G s x) hBg hgS.contDiffOn
  have hUc := continuousOn_torusValuePath_of_lift hu.continuousOn
  have hD (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt u (P s) s :=
    (hDer s (Ioo_subset_Icc_self hs)).1.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  refine ⟨fun s x => G s x, u, P, hgS, fun s hs x => hgClose (s, x) hs, hu, hUa,
    fun s hs => ⟨hD s hs, (hDer s (Ioo_subset_Icc_self hs)).2⟩, ?_⟩
  intro t ht x
  have hSub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have h := cutoff_curved_variation_on_slab S ha ht.1 (ht.2.trans hb) hB hq
    (hUc.mono hSub) hG.continuousOn (fun s hs =>
      contDiff_torusLift_slice (f := fun r y => u r y) (hu.of_le (by simp))
        (hSub (Ioo_subset_Icc_self hs))) (fun s hs => ?_) x
  · simpa only [hUa, ContinuousMap.zero_apply, map_zero, integral_zero, zero_add] using h
  · have hs' : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
    refine ⟨P s - G s, ?_, fun y => ?_⟩
    · rw [sub_add_cancel]
      exact hD s hs'
    · rw [ContinuousMap.sub_apply, (hDer s (Ioo_subset_Icc_self hs')).2 y, add_sub_cancel_right]


/-- Internal. Uniformly approximate a continuous force on a positive window. Each smooth
approximation gives a smooth zero-datum Higgs response represented by the scalar kernel. -/
theorem cutoff_exists_smooth_higgs_response_approx (S : YMHSetting n 𝔤 V)
    {T a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hp : IsCovHeatKernel (higgsAct S) T B p)
    {F : ℝ → Torus2 → V} (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : ℝ → Torus2 → V) (u P : ℝ → C(Torus2, V)),
      ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => G z.1 (torusProj z.2)) ∧
      (∀ s ∈ Icc a b, ∀ y, ‖G s y - F s y‖ ≤ ε) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
        (Icc a b ×ˢ univ) ∧ u a = 0 ∧
      (∀ s ∈ Ioo a b, HasDerivAt u (P s) s ∧ ∀ y,
        P s y = covLap (higgsAct S) (B s) (u s) y + G s y) ∧
      ∀ t ∈ Ioc a b, ∀ x, u t x = ∫ s in a..t, ∫ y, p s y t x (G s y) := by
  obtain ⟨g, hg, hgS, hgClose⟩ :=
    exists_smooth_lift_uniform_approx_on_Icc_slab a b hab.le hF hε
  let G (s : ℝ) (x : Torus2) := g (s, x)
  let act := S.ρStar.toContinuousLinearMap
  have hAct : (ContinuousLinearMap.coeLM ℝ).comp act.toLinearMap = higgsAct S := by
    ext v w
    exact congrArg (fun A : V →L[ℝ] V => A w)
      (congrFun (LinearMap.coe_toContinuousLinearMap' S.ρStar) v)
  let D (j : Fin 2) (s : ℝ) := covLapFirstOrder act (B s) j
  let c (s : ℝ) (x : Torus2) :=
    covLapZerothOrder act (B s) x - ∑ j, torusPartial j (D j s) x
  have hBg := hB.1.mono (prod_mono_left (show Icc a b ⊆ Ioc 0 T from
    fun _ hs => ⟨ha.trans_le hs.1, hs.2.trans hb⟩))
  have hD (j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      D j z.1 (torusProj z.2)) (Icc a b ×ˢ univ) :=
    contDiffOn_covLapFirstOrder_lift act hBg j
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      c z.1 (torusProj z.2)) (Icc a b ×ˢ univ) := by
    rw [contDiffOn_infty]
    intro k
    have hZ := contDiffOn_covLapZerothOrder_lift act hab (m := (k : ℕ∞ω))
      (by simpa only [Nat.cast_succ] using (contDiffOn_infty.mp hBg) k.succ)
    have hDrift (j : Fin 2) := contDiffOn_torusPartial_lift (f := D j) hab (m := (k : ℕ∞ω))
      (by simpa only [Nat.cast_succ] using (contDiffOn_infty.mp (hD j)) k.succ) j
    simpa only [c, Fin.sum_univ_two] using hZ.sub ((hDrift 0).add (hDrift 1))
  obtain ⟨u, P, hu, hUa, _, hEq⟩ :=
    exists_smooth_forcedDivergenceHeatSlab_zero hab D c G hD hc hgS.contDiffOn
  have hu₂ (s : ℝ) (hs : s ∈ Icc a b) : ContDiff ℝ 2 (u s ∘ torusProj) :=
    contDiff_torusLift_slice (f := fun r y => u r y) (hu.of_le (by simp)) hs
  have hVel (s : ℝ) (hs : s ∈ Ioo a b) :
      HasDerivAt u (P s) s ∧ ∀ y, P s y = covLap (higgsAct S) (B s) (u s) y + G s y := by
    have hs' := Ioo_subset_Icc_self hs
    refine ⟨(hEq s hs').1.hasDerivAt (Icc_mem_nhds hs.1 hs.2), fun x => ?_⟩
    rw [(hEq s hs').2]
    apply congrArg (fun y : V => y + G s x)
    have hBs : ContDiff ℝ 1 (B s ∘ torusProj) :=
      (contDiff_torusLift_slice (f := B) hBg hs').of_le (by simp)
    simpa only [torusDivergenceHeatOperator, D, c, sub_add_cancel, add_assoc,
      Finset.sum_add_distrib, hAct]
      using (covLap_eq_sum_torusPartial_add act hBs (hu₂ s hs') x).symm
  have hUc := continuousOn_torusValuePath_of_lift hu.continuousOn
  refine ⟨G, u, P, hgS, fun s hs x => hgClose (s, x) hs, hu, hUa, hVel, ?_⟩
  intro t ht x
  have hSub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have h := eq_integral_isCovHeatKernel_add_duhamel_of_hasDerivAt S (higgsAct S)
    S.inner_rhoStar_left ha ht.1 (ht.2.trans hb) hB hp (f := G) hg.continuousOn u (hUc.mono hSub)
    (fun s hs => hu₂ s (hSub (Ioo_subset_Icc_self hs))) (fun s hs => ?_) x
  · simpa only [hUa, ContinuousMap.zero_apply, map_zero, integral_zero, zero_add] using h
  · have hps := hVel s ⟨hs.1, hs.2.trans_le ht.2⟩
    exact ⟨P s, hps⟩

end CurvedApproximation


section SmoothKernelApproximation

variable [CompleteSpace E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem cutoff_smoothInitialJet_approx (f : torusC1Submodule E) {ε : ℝ} (hε : 0 < ε) :
    ∃ f' : torusC1Submodule E, ‖f' - f‖ ≤ ε ∧
      ContDiff ℝ (⊤ : ℕ∞) (f'.1.1 ∘ torusProj) := by
  have hlim : Tendsto (fun s => flatHeatC1 s f) (𝓝[>] (0 : ℝ)) (𝓝 f) := by
    simpa only [flatHeatC1_zero] using
      (((continuousOn_flatHeatC1 f) 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self).tendsto
  have hnear := (Metric.tendsto_nhds.mp hlim ε hε).and self_mem_nhdsWithin
  obtain ⟨r, hr, hp⟩ := hnear.exists
  refine ⟨flatHeatC1 r f, ?_, ?_⟩
  · apply le_of_lt
    exact (dist_eq_norm (_ : torusC1Submodule E) f) ▸ hr
  · rw [flatHeatC1_value]
    exact contDiff_flatHeatOperator_apply hp f.1.1

/-- Internal. Smooth initial jets and smooth forced responses approximate a continuous
covariant mild path on the closed positive slab, uniformly in its values. -/
theorem cutoff_exists_classical_kernel_approx {T a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {A : ℝ → (Torus2 → E) → Torus2 → E}
    {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hK : IsFundamentalSolOn A T K)
    {M : ℝ} (hM : 0 ≤ M)
    (hGauss : ∀ {s t}, 0 < s → s < t → t ≤ T → ∀ y x,
      ‖K s y t x‖ ≤ M * torusHeatKernel (t - s) (x - y))
    {W F : ℝ → Torus2 → E}
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (j₀ : torusC1Submodule E) (h₀ : ⇑j₀.1.1 = W a)
    (hMild : ∀ t ∈ Ioc a b, ∀ x, W t x = (∫ y, K a y t x (W a y)) +
        ∫ z : ℝ × Torus2 in Ioo a t ×ˢ univ, K z.1 z.2 t x (F z.1 z.2))
    (hAdd : ∀ t ∈ Ioo a b, ∀ (u v : Torus2 → E),
      ContDiff ℝ 2 (u ∘ torusProj) → ContDiff ℝ 2 (v ∘ torusProj) →
        ∀ x, A t (u + v) x = A t u x + A t v x)
    (hApprox : ∀ δ > (0 : ℝ), ∃ (G u : ℝ → Torus2 → E),
      ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => G z.1 (torusProj z.2)) ∧
      (∀ t ∈ Icc a b, ∀ x, ‖G t x - F t x‖ ≤ δ) ∧
      IsClassicalSolOn (fun t f x => A t f x + G t x) (Icc a b) u ∧ u a = 0 ∧
      ∀ t ∈ Ioc a b, ∀ x, u t x =
        ∫ z : ℝ × Torus2 in Ioo a t ×ˢ univ, K z.1 z.2 t x (G z.1 z.2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (G u : ℝ → Torus2 → E) (j' : torusC1Submodule E),
      ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => G z.1 (torusProj z.2)) ∧
      (∀ t ∈ Icc a b, ∀ x, ‖G t x - F t x‖ ≤ ε) ∧
      IsClassicalSolOn (fun t f x => A t f x + G t x) (Icc a b) u ∧
      ⇑j'.1.1 = u a ∧ ‖j' - j₀‖ ≤ ε ∧
      ∀ t ∈ Icc a b, ∀ x, ‖u t x - W t x‖ ≤ ε := by
  let C := 1 + M * (1 + (b - a))
  have hC : 1 ≤ C := le_add_of_nonneg_right
    (mul_nonneg hM (add_nonneg zero_le_one (sub_nonneg.mpr hab.le)))
  let δ := ε / C
  have hδ : 0 < δ := div_pos hε (zero_lt_one.trans_le hC)
  have hδε : δ ≤ ε := div_le_self hε.le hC
  obtain ⟨j', hj', hj's⟩ := cutoff_smoothInitialJet_approx j₀ hδ
  obtain ⟨v, hv, hv₀, hvRep⟩ := hK.2 a ⟨ha, hab.trans_le hb⟩ _ hj's
  obtain ⟨G, w, hGs, hclose, hw, hw₀, hwRep⟩ := hApprox δ hδ
  let u := v + w
  have hvb := hv.1.mono (prod_mono_left (Icc_subset_Icc_right hb))
  have hu : IsClassicalSolOn (fun t f x => A t f x + G t x) (Icc a b) u := by
    refine ⟨hvb.add hw.1, ?_⟩
    rw [interior_Icc]
    intro t ht x
    have ht' : t ∈ interior (Icc a T) := by rw [interior_Icc]; exact ⟨ht.1, ht.2.trans_le hb⟩
    have h := (hv.2 t ht' x).add (hw.2 t (by rwa [interior_Icc]) x)
    have hs := Ioo_subset_Icc_self ht
    have hOp := hAdd t ht (v t) (w t)
      ((contDiff_torusLift_slice (f := v) hvb hs).of_le (by simp))
      ((contDiff_torusLift_slice (f := w) hw.1 hs).of_le (by simp)) x
    change HasDerivAt _ (A t (v t + w t) x + G t x) t
    rw [hOp, add_assoc]
    exact h
  have hjv : ⇑j'.1.1 = u a := by
    change ⇑j'.1.1 = v a + w a
    simp only [hv₀, hw₀, add_zero]
  have hInitial (x : Torus2) : ‖j'.1.1 x - W a x‖ ≤ δ := by
    rw [← h₀]
    exact (((j' - j₀).1.1.norm_coe_le_norm x).trans (norm_fst_le (j' - j₀).1)).trans hj'
  refine ⟨G, u, j', hGs, fun t ht x => (hclose t ht x).trans hδε, hu, hjv,
    hj'.trans hδε, fun t ht x => ?_⟩
  rcases ht.1.eq_or_lt with he | hta
  · subst t
    rw [← hjv]
    exact (hInitial x).trans hδε
  have htT := ht.2.trans hb
  have hRowA : Continuous (fun y => K a y t x) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    apply continuous_of_continuous_comp_torusProj
    apply continuousOn_univ.mp
    have hMap : Continuous (fun y : Fin 2 → ℝ => (a, y, t, ξ)) :=
      continuous_const.prodMk (continuous_id.prodMk continuous_const)
    exact hK.1.continuousOn.comp hMap.continuousOn (fun _ _ => ⟨ha, hta, htT⟩)
  have hSub : Ioo a t ×ˢ (univ : Set Torus2) ⊆ Icc a b ×ˢ univ :=
    prod_mono_left fun _ hs => ⟨hs.1.le, hs.2.le.trans ht.2⟩
  have hGc : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ univ) :=
    continuousOn_torus_slab_of_lift (f := Function.uncurry G) hGs.contDiffOn.continuousOn
  have hCompact : IsCompact (Icc a b ×ˢ (univ : Set Torus2)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨U, hU⟩ := hCompact.exists_bound_of_continuousOn hF
  obtain ⟨V, hV⟩ := hCompact.exists_bound_of_continuousOn hGc
  have hBd {s : ℝ} (hs : s ∈ Ioo a t) (y z : Torus2) :=
    hGauss (ha.trans hs.1) hs.2 htT y z
  obtain ⟨hFI, _, _⟩ := cutoff_positiveDuhamel_bound ha.le hta htT hK.1.continuousOn
    (hF.mono hSub) hM (fun _ hs => hBd hs)
    (fun s hs y => hU (s, y) (hSub ⟨hs, mem_univ _⟩)) x
  obtain ⟨hGI, _, _⟩ := cutoff_positiveDuhamel_bound ha.le hta htT hK.1.continuousOn
    (hGc.mono hSub) hM (fun _ hs => hBd hs)
    (fun s hs y => hV (s, y) (hSub ⟨hs, mem_univ _⟩)) x
  obtain ⟨_, _, hDiff⟩ := cutoff_positiveDuhamel_bound (K := K) ha.le hta htT
    hK.1.continuousOn (F := G - F) ((hGc.sub hF).mono hSub) hM
    (fun _ hs => hBd hs) (fun s hs y => hclose s
      ⟨hs.1.le, hs.2.le.trans ht.2⟩ y) x
  have hDiff' : ‖(∫ z : ℝ × Torus2 in Ioo a t ×ˢ univ, K z.1 z.2 t x (G z.1 z.2)) -
      (∫ z : ℝ × Torus2 in Ioo a t ×ˢ univ, K z.1 z.2 t x (F z.1 z.2))‖ ≤
        M * δ * (t - a) := by
    rw [← integral_sub hGI hFI]
    simpa only [Pi.sub_apply, map_sub] using hDiff
  have hWi : Integrable (fun y => K a y t x (W a y)) := by
    rw [← h₀]
    exact (hRowA.clm_apply j₀.1.1.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hvi : Integrable (fun y => K a y t x (j'.1.1 y)) :=
    (hRowA.clm_apply j'.1.1.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hHom : ‖(∫ y, K a y t x (j'.1.1 y)) - (∫ y, K a y t x (W a y))‖ ≤ M * δ := by
    rw [← integral_sub hvi hWi]
    simp_rw [← map_sub]
    exact (norm_integral_le_integral_norm _).trans
      (cutoff_kernel_row_integral_norm_le (sub_pos.mpr hta) hM x
        (fun y => hGauss ha hta htT y x) hInitial)
  change ‖v t x + w t x - W t x‖ ≤ ε
  rw [hvRep t ⟨hta, htT⟩ x, hwRep t ⟨hta, ht.2⟩ x, hMild t ⟨hta, ht.2⟩ x,
    add_sub_add_comm]
  have hMul : M * δ * (1 + (b - a)) ≤ C * δ := by
    dsimp only [C]
    nlinarith [hδ.le]
  calc
    _ ≤ M * δ + M * δ * (t - a) := (norm_add_le _ _).trans (add_le_add hHom hDiff')
    _ ≤ M * δ * (1 + (b - a)) := by
      rw [mul_add, mul_one]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a)
        (mul_nonneg hM hδ.le))
    _ ≤ C * δ := hMul
    _ = ε := by rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt (zero_lt_one.trans_le hC))]

end SmoothKernelApproximation


section PairedKernel

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem cutoff_pair_eta (z : Y) : yInl z.fst + yInr z.snd = z := by
  change WithLp.toLp 2 (z.fst, 0) + WithLp.toLp 2 (0, z.snd) = z
  rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
  rfl

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem cutoff_endSum_eq (Q : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (P : V →L[ℝ] V) (z : Y) : yEndSum Q P z = yInl (Q z.fst) + yInr (P z.snd) :=
  (cutoff_pair_eta (yEndSum Q P z)).symm

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem cutoff_contDiff_endSum :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun q : (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) × (V →L[ℝ] V) => yEndSum q.1 q.2) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (OneFormVal 𝔤) V
  let D := ContinuousLinearMap.prodMapL ℝ (OneFormVal 𝔤) (OneFormVal 𝔤) V V
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun ab => e.symm.toContinuousLinearMap.comp ((D ab).comp e.toContinuousLinearMap))
  exact contDiff_const.clm_comp (D.contDiff.clm_comp contDiff_const)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem cutoff_contDiffOn_endSum {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set X} {f : X → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤} {g : X → V →L[ℝ] V}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f s) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g s) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => yEndSum (f z) (g z)) s :=
  (cutoff_contDiff_endSum (𝔤 := 𝔤) (V := V)).comp_contDiffOn
    (f := fun z => (f z, g z)) (hf.prodMk hg)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem cutoff_norm_endSum_le (Q : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (P : V →L[ℝ] V) : ‖yEndSum Q P‖ ≤ max ‖Q‖ ‖P‖ := by
  let M := max ‖Q‖ ‖P‖
  have hM : 0 ≤ M := (norm_nonneg Q).trans (le_max_left _ _)
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro z
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg z))).mp
  change ‖WithLp.toLp 2 (Q z.fst, P z.snd)‖ ^ 2 ≤ (M * ‖z‖) ^ 2
  rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2 z,
    mul_add, ← mul_pow, ← mul_pow]
  refine add_le_add ?_ ?_ <;> apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  · exact (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem cutoff_norm_pair_le (u : OneFormVal 𝔤) (v : V) :
    ‖(yInl u + yInr v : Y)‖ ≤ ‖u‖ + ‖v‖ := by
  have h := cutoff_pair_eta (WithLp.toLp 2 (u, v) : Y)
  simp only [WithLp.toLp_fst, WithLp.toLp_snd] at h
  rw [h]
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
  nlinarith [mul_nonneg (norm_nonneg u) (norm_nonneg v)]

private theorem cutoff_integral_pair {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
    {u : ι → OneFormVal 𝔤} {v : ι → V} (hu : Integrable u μ) (hv : Integrable v μ) :
    (∫ z, (yInl (u z) + yInr (v z) : Y) ∂μ) =
      yInl (∫ z, u z ∂μ) + yInr (∫ z, v z ∂μ) := by
  let h : OneFormVal 𝔤 →L[ℝ] Y := yInl
  let k : V →L[ℝ] Y := yInr
  let connComplete : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ _
  let higgsComplete : CompleteSpace V := FiniteDimensional.complete ℝ _
  change (∫ z, (h (u z) + k (v z)) ∂μ) = h (∫ z, u z ∂μ) + k (∫ z, v z ∂μ)
  rw [integral_add (h.integrable_comp hu) (k.integrable_comp hv),
    h.integral_comp_comm hu, k.integral_comp_comm hv]

private noncomputable def cutoff_pairOperator (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (t : ℝ) (u : Torus2 → Y) (x : Torus2) : Y :=
  yInl (covLapCurv S S.bracket (B t) (fun y => (u y).fst) x) +
    yInr (covLap (higgsAct S) (B t) (fun y => (u y).snd) x)

private theorem cutoff_pairOperator_add (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {t : ℝ}
    (hB : ContDiff ℝ 1 (B t ∘ torusProj)) {u v : Torus2 → Y}
    (hu : ContDiff ℝ 2 (u ∘ torusProj)) (hv : ContDiff ℝ 2 (v ∘ torusProj)) (x : Torus2) :
    cutoff_pairOperator S B t (u + v) x =
      cutoff_pairOperator S B t u x + cutoff_pairOperator S B t v x := by
  let fst := WithLp.fstL 2 ℝ (OneFormVal 𝔤) V
  let snd := WithLp.sndL 2 ℝ (OneFormVal 𝔤) V
  have huA : ContDiff ℝ 2 ((fun y => (u y).fst) ∘ torusProj) := fst.contDiff.comp hu
  have hvA : ContDiff ℝ 2 ((fun y => (v y).fst) ∘ torusProj) := fst.contDiff.comp hv
  have huH : ContDiff ℝ 2 ((fun y => (u y).snd) ∘ torusProj) := snd.contDiff.comp hu
  have hvH : ContDiff ℝ 2 ((fun y => (v y).snd) ∘ torusProj) := snd.contDiff.comp hv
  let uA (y : Torus2) := (u y).fst
  let vA (y : Torus2) := (v y).fst
  let uH (y : Torus2) := (u y).snd
  let vH (y : Torus2) := (v y).snd
  have hsumA : ContDiff ℝ 2 ((uA + vA) ∘ torusProj) := huA.add hvA
  have hsumH : ContDiff ℝ 2 ((uH + vH) ∘ torusProj) := huH.add hvH
  have hA := covLapCurv_sub_of_spatialContDiff S S.bracket hB hsumA hvA x
  have hH := congrFun (covLap_sub_of_contDiff (higgsAct S) hB hsumH hvH) x
  change covLapCurv S S.bracket (B t) ((uA + vA) - vA) x = _ at hA
  rw [add_sub_cancel_right] at hA hH
  have hA' := sub_eq_iff_eq_add.mp hA.symm
  have hH' := sub_eq_iff_eq_add.mp hH.symm
  unfold cutoff_pairOperator
  change yInl (covLapCurv S S.bracket (B t) (uA + vA) x) +
    yInr (covLap (higgsAct S) (B t) (uH + vH) x) = _
  rw [hA', hH']
  simp only [map_add]
  abel

private theorem cutoff_pair_classical (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {I : Set ℝ}
    {u F : ℝ → Torus2 → OneFormVal 𝔤} {v G : ℝ → Torus2 → V}
    (hu : IsClassicalSolOn (fun t f x => covLapCurv S S.bracket (B t) f x + F t x) I u)
    (hv : IsClassicalSolOn (fun t f x => covLap (higgsAct S) (B t) f x + G t x) I v) :
    IsClassicalSolOn (fun t f x => cutoff_pairOperator S B t f x + (yInl (F t x) + yInr (G t x)))
      I (fun t x => yInl (u t x) + yInr (v t x)) := by
  let e : OneFormVal 𝔤 →L[ℝ] Y := yInl
  let k : V →L[ℝ] Y := yInr
  refine ⟨(e.contDiff.comp_contDiffOn hu.1).add (k.contDiff.comp_contDiffOn hv.1), ?_⟩
  intro t ht x
  have hA := e.hasFDerivAt.comp_hasDerivAt t (hu.2 t ht x)
  have hH := k.hasFDerivAt.comp_hasDerivAt t (hv.2 t ht x)
  refine (hA.add hH).congr_deriv ?_
  simp only [cutoff_pairOperator]
  have hfst : (fun y => (yInl (u t y) + yInr (v t y) : Y).fst) = u t := by
    funext y
    rw [WithLp.add_fst]
    change u t y + 0 = u t y
    exact add_zero _
  have hsnd : (fun y => (yInl (u t y) + yInr (v t y) : Y).snd) = v t := by
    funext y
    rw [WithLp.add_snd]
    change 0 + v t y = v t y
    exact zero_add _
  rw [hfst, hsnd]
  change e (covLapCurv S S.bracket (B t) (u t) x + F t x) +
    k (covLap (higgsAct S) (B t) (v t) x + G t x) =
    (e (covLapCurv S S.bracket (B t) (u t) x) +
      k (covLap (higgsAct S) (B t) (v t) x)) + (e (F t x) + k (G t x))
  rw [map_add, map_add]
  abel

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem cutoff_pairKernel_smooth {T : ℝ}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hq : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) =>
      q z.1 (torusProj z.2.1) z.2.2.1 (torusProj z.2.2.2))
      {z | 0 < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 ≤ T})
    (hp : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) =>
      p z.1 (torusProj z.2.1) z.2.2.1 (torusProj z.2.2.2))
      {z | 0 < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 ≤ T}) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) =>
      yKernel q p z.1 (torusProj z.2.1) z.2.2.1 (torusProj z.2.2.2))
      {z | 0 < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 ≤ T} := by
  let zq (z : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ)) :=
    q z.1 (torusProj z.2.1) z.2.2.1 (torusProj z.2.2.2)
  let zp (z : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ)) :=
    p z.1 (torusProj z.2.1) z.2.2.1 (torusProj z.2.2.2)
  let Ω : Set (ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ)) :=
    {z | 0 < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 ≤ T}
  change ContDiffOn ℝ (⊤ : ℕ∞) zq Ω at hq
  change ContDiffOn ℝ (⊤ : ℕ∞) zp Ω at hp
  change ContDiffOn ℝ (⊤ : ℕ∞) (fun z => yEndSum (zq z) (zp z)) Ω
  exact (cutoff_contDiff_endSum (𝔤 := 𝔤) (V := V)).comp_contDiffOn
    (f := fun z => (zq z, zp z)) (hq.prodMk hp)

private theorem cutoff_pairFundamental (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (hp : IsCovHeatKernel (higgsAct S) T B p) :
    IsFundamentalSolOn (cutoff_pairOperator S B) T (yKernel q p) := by
  let fst := WithLp.fstL 2 ℝ (OneFormVal 𝔤) V
  let snd := WithLp.sndL 2 ℝ (OneFormVal 𝔤) V
  refine ⟨cutoff_pairKernel_smooth hq.1 hp.1, ?_⟩
  intro s hs f hf
  have hfs : ContDiff ℝ (⊤ : ℕ∞) ((fun y => (f y).fst) ∘ torusProj) := fst.contDiff.comp hf
  have hss : ContDiff ℝ (⊤ : ℕ∞) ((fun y => (f y).snd) ∘ torusProj) := snd.contDiff.comp hf
  obtain ⟨u, hu, hu₀, huRep⟩ := hq.2 s hs _ hfs
  obtain ⟨v, hv, hv₀, hvRep⟩ := hp.2 s hs _ hss
  have hu' :
      IsClassicalSolOn (fun t g x => covLapCurv S S.bracket (B t) g x + (0 : OneFormVal 𝔤))
        (Icc s T) u := by simpa only [add_zero] using hu
  have hv' :
      IsClassicalSolOn (fun t g x => covLap (higgsAct S) (B t) g x + (0 : V)) (Icc s T) v := by
    simpa only [add_zero] using hv
  refine ⟨fun t x => yInl (u t x) + yInr (v t x), ?_, ?_, ?_⟩
  · simpa only [map_zero, add_zero] using cutoff_pair_classical S hu' hv'
  · funext x
    change yInl (u s x) + yInr (v s x) = f x
    rw [hu₀, hv₀]
    exact cutoff_pair_eta (f x)
  intro t ht x
  have hm : MapsTo (fun y : Torus2 => (s, y)) univ (Ioo 0 t ×ˢ univ) :=
    fun _ _ => ⟨⟨hs.1, ht.1⟩, mem_univ _⟩
  have hqRow : Continuous (fun y => q s y t x) :=
    (cutoff_kernel_row_continuousOn (K := q) le_rfl ht.2 hq.1.continuousOn x).comp_continuous
      (continuous_const.prodMk continuous_id) (fun y => hm (mem_univ y))
  have hpRow : Continuous (fun y => p s y t x) :=
    (cutoff_kernel_row_continuousOn (K := p) le_rfl ht.2 hp.1.continuousOn x).comp_continuous
      (continuous_const.prodMk continuous_id) (fun y => hm (mem_univ y))
  have hfc := continuous_of_continuous_comp_torusProj hf.continuous
  have hqC : Continuous (fun y => q s y t x (f y).fst) :=
    hqRow.clm_apply (fst.continuous.comp hfc)
  have hpC : Continuous (fun y => p s y t x (f y).snd) :=
    hpRow.clm_apply (snd.continuous.comp hfc)
  have hqi := hqC.integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _)
  have hpi := hpC.integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _)
  change yInl (u t x) + yInr (v t x) = _
  rw [huRep t ht x, hvRep t ht x, ← cutoff_integral_pair hqi hpi]
  apply integral_congr_ae
  exact .of_forall fun y => (cutoff_endSum_eq (q s y t x) (p s y t x) (f y)).symm

private theorem cutoff_pairKernel_integral {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
    {q : ι → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤} {p : ι → V →L[ℝ] V} {f : ι → Y}
    (hq : Integrable (fun z => q z (f z).fst) μ)
    (hp : Integrable (fun z => p z (f z).snd) μ) :
    (∫ z, yEndSum (q z) (p z) (f z) ∂μ) =
      yInl (∫ z, q z (f z).fst ∂μ) + yInr (∫ z, p z (f z).snd ∂μ) := by
  rw [← cutoff_integral_pair hq hp]
  exact integral_congr_ae (.of_forall fun z => cutoff_endSum_eq _ _ _)

private theorem cutoff_pair_row_integrable {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a t T : ℝ} (ha : 0 < a) (hat : a < t) (ht : t ≤ T)
    {K : ℝ → Torus2 → ℝ → Torus2 → X →L[ℝ] X}
    (hK : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) =>
      K z.1 (torusProj z.2.1) z.2.2.1 (torusProj z.2.2.2))
      {z | 0 < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 ≤ T})
    {u : Torus2 → X} (hu : Continuous u) (x : Torus2) : Integrable (fun y => K a y t x (u y)) := by
  have hc : Continuous (fun y => K a y t x) :=
    (cutoff_kernel_row_continuousOn (K := K) le_rfl ht hK x).comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => ⟨⟨ha, hat⟩, mem_univ _⟩)
  exact (hc.clm_apply hu).integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem cutoff_pair_positive_integrals {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {a t b T : ℝ} (ha : 0 < a) (hat : a < t) (ht : t ≤ b) (hb : b ≤ T)
    {K : ℝ → Torus2 → ℝ → Torus2 → X →L[ℝ] X}
    (hK : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) =>
      K z.1 (torusProj z.2.1) z.2.2.1 (torusProj z.2.2.2))
      {z | 0 < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 ≤ T})
    {M : ℝ} (hM : 0 ≤ M)
    (hGauss : ∀ {s r}, 0 < s → s < r → r ≤ T → ∀ y x,
      ‖K s y r x‖ ≤ M * torusHeatKernel (r - s) (x - y))
    {F : ℝ → Torus2 → X} (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (x : Torus2) :
    IntegrableOn (fun z : ℝ × Torus2 => K z.1 z.2 t x (F z.1 z.2)) (Ioo a t ×ˢ univ) ∧
      (∫ s in a..t, ∫ y, K s y t x (F s y)) =
        ∫ z : ℝ × Torus2 in Ioo a t ×ˢ univ, K z.1 z.2 t x (F z.1 z.2) := by
  have hsub : Ioo a t ×ˢ (univ : Set Torus2) ⊆ Icc a b ×ˢ univ :=
    prod_mono_left fun _ hs => ⟨hs.1.le, hs.2.le.trans ht⟩
  have hc : IsCompact (Icc a b ×ˢ (univ : Set Torus2)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨N, hN⟩ := hc.exists_bound_of_continuousOn hF
  obtain ⟨hI, hEq, _⟩ := cutoff_positiveDuhamel_bound ha.le hat (ht.trans hb) hK
    (hF.mono hsub) hM (fun s hs y z => hGauss (ha.trans hs.1) hs.2 (ht.trans hb) y z)
    (fun s hs y => hN (s, y) (hsub ⟨hs, mem_univ _⟩)) x
  exact ⟨hI, hEq.symm⟩

private theorem cutoff_pairGauss (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsInitialClassFlow S κ T A₀ B) (hκ : κ < 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (hp : IsCovHeatKernel (higgsAct S) T B p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {s t}, 0 < s → s < t → t ≤ T → ∀ y x,
      ‖q s y t x‖ ≤ M * torusHeatKernel (t - s) (x - y) ∧
      ‖p s y t x‖ ≤ M * torusHeatKernel (t - s) (x - y) := by
  obtain ⟨M, hM⟩ := hB.exists_norm_isCovHeatKernelCurv_le_uniform hκ hq
  refine ⟨max 1 (M : ℝ), zero_le_one.trans (le_max_left _ _), ?_⟩
  intro s t hs hst ht y x
  have hPos : 0 ≤ torusHeatKernel (t - s) (x - y) := (torusHeatKernel_pos (sub_pos.mpr hst) _).le
  refine ⟨(hM s t hs hst ht y x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hPos), ?_⟩
  have h := norm_isCovHeatKernel_le_torusHeatKernel_of_skew (higgsAct S) S.inner_rhoStar_left
    hp hs hst ht (fun r hr =>
      (contDiff_torusLift_slice hB.1.2.1.1 ⟨hs.trans hr.1, hr.2.le.trans ht⟩).of_le (by simp)) y x
  exact h.trans (by simpa only [one_mul] using
    (mul_le_mul_of_nonneg_right (le_max_left 1 (M : ℝ)) hPos))

private theorem cutoff_exists_smooth_pair_response (S : YMHSetting n 𝔤 V)
    {T a b : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (hp : IsCovHeatKernel (higgsAct S) T B p)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {M : ℝ} (hM : 0 ≤ M)
    (hGq : ∀ {s t}, 0 < s → s < t → t ≤ T → ∀ y x,
      ‖q s y t x‖ ≤ M * torusHeatKernel (t - s) (x - y))
    (hGp : ∀ {s t}, 0 < s → s < t → t ≤ T → ∀ y x,
      ‖p s y t x‖ ≤ M * torusHeatKernel (t - s) (x - y))
    {F : ℝ → Torus2 → Y} (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (G u : ℝ → Torus2 → Y),
      ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => G z.1 (torusProj z.2)) ∧
      (∀ t ∈ Icc a b, ∀ x, ‖G t x - F t x‖ ≤ δ) ∧
      IsClassicalSolOn (fun t f x => cutoff_pairOperator S B t f x + G t x) (Icc a b) u ∧ u a = 0 ∧
      ∀ t ∈ Ioc a b, ∀ x, u t x =
        ∫ z : ℝ × Torus2 in Ioo a t ×ˢ univ, yKernel q p z.1 z.2 t x (G z.1 z.2) := by
  let cA : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ _
  let cH : CompleteSpace V := FiniteDimensional.complete ℝ _
  let fst := WithLp.fstL 2 ℝ (OneFormVal 𝔤) V
  let snd := WithLp.sndL 2 ℝ (OneFormVal 𝔤) V
  let e : OneFormVal 𝔤 →L[ℝ] Y := yInl
  let k : V →L[ℝ] Y := yInr
  have hFA : ContinuousOn (Function.uncurry fun s y => (F s y).fst) (Icc a b ×ˢ univ) :=
    fst.continuous.comp_continuousOn hF
  have hFH : ContinuousOn (Function.uncurry fun s y => (F s y).snd) (Icc a b ×ˢ univ) :=
    snd.continuous.comp_continuousOn hF
  have hδ' : 0 < δ / 2 := half_pos hδ
  obtain ⟨GA, uA, PA, hGAs, hGA, huA, huA₀, hAder, hArep⟩ :=
    cutoff_exists_smooth_curved_response_approx S ha hab hb hB hq hFA hδ'
  obtain ⟨GH, uH, PH, hGHs, hGH, huH, huH₀, hHder, hHrep⟩ :=
    cutoff_exists_smooth_higgs_response_approx S ha hab hb hB hp hFH hδ'
  have hclassA : IsClassicalSolOn (fun t f x => covLapCurv S S.bracket (B t) f x + GA t x)
      (Icc a b) (fun t x => uA t x) := by
    refine ⟨huA, ?_⟩
    rw [interior_Icc]
    intro t ht x
    obtain ⟨hd, he⟩ := hAder t ht
    exact ((ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt t hd).congr_deriv (he x)
  have hclassH : IsClassicalSolOn (fun t f x => covLap (higgsAct S) (B t) f x + GH t x)
      (Icc a b) (fun t x => uH t x) := by
    refine ⟨huH, ?_⟩
    rw [interior_Icc]
    intro t ht x
    obtain ⟨hd, he⟩ := hHder t ht
    exact ((ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt t hd).congr_deriv (he x)
  refine ⟨fun t x => e (GA t x) + k (GH t x), fun t x => e (uA t x) + k (uH t x),
    (e.contDiff.comp hGAs).add (k.contDiff.comp hGHs), ?_, cutoff_pair_classical S hclassA hclassH,
    ?_, ?_⟩
  · intro t ht x
    have he : e (GA t x) + k (GH t x) - F t x =
        e (GA t x - (F t x).fst) + k (GH t x - (F t x).snd) := by
      have hη : e (F t x).fst + k (F t x).snd = F t x := cutoff_pair_eta (F t x)
      rw [map_sub, map_sub, sub_add_sub_comm, hη]
    rw [he]
    exact (cutoff_norm_pair_le _ _).trans ((add_le_add (hGA t ht x) (hGH t ht x)).trans_eq
      (add_halves δ))
  · funext x
    simp only [huA₀, huH₀, ContinuousMap.zero_apply, map_zero, add_zero, Pi.zero_apply]
  intro t ht x
  have hGAc : ContinuousOn (Function.uncurry GA) (Icc a b ×ˢ univ) :=
    continuousOn_torus_slab_of_lift (f := Function.uncurry GA) hGAs.contDiffOn.continuousOn
  have hGHc : ContinuousOn (Function.uncurry GH) (Icc a b ×ˢ univ) :=
    continuousOn_torus_slab_of_lift (f := Function.uncurry GH) hGHs.contDiffOn.continuousOn
  obtain ⟨hIA, hEA⟩ := cutoff_pair_positive_integrals ha ht.1 ht.2 hb
    hq.1.continuousOn hM hGq hGAc x
  obtain ⟨hIH, hEH⟩ := cutoff_pair_positive_integrals ha ht.1 ht.2 hb
    hp.1.continuousOn hM hGp hGHc x
  change e (uA t x) + k (uH t x) = _
  rw [hArep t ht x, hHrep t ht x, hEA, hEH]
  change yInl _ + yInr _ = _
  rw [← cutoff_integral_pair hIA hIH]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change _ = yEndSum (q z.1 z.2 t x) (p z.1 z.2 t x) (e (GA z.1 z.2) + k (GH z.1 z.2))
  have hf : (e (GA z.1 z.2) + k (GH z.1 z.2)).fst = GA z.1 z.2 := by
    rw [WithLp.add_fst]
    change _ + (0 : OneFormVal 𝔤) = _
    exact add_zero _
  have hs : (e (GA z.1 z.2) + k (GH z.1 z.2)).snd = GH z.1 z.2 := by
    rw [WithLp.add_snd]
    change (0 : V) + _ = _
    exact zero_add _
  rw [cutoff_endSum_eq, hf, hs]

private theorem cutoff_exists_classical_pair_approx (S : YMHSetting n 𝔤 V)
    {κ T a b : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsInitialClassFlow S κ T A₀ B) (hκ : κ < 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (hp : IsCovHeatKernel (higgsAct S) T B p)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {W F : ℝ → Torus2 → Y}
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (j₀ : torusC1Submodule Y) (h₀ : ⇑j₀.1.1 = W a)
    (hMild : ∀ t ∈ Ioc a b, ∀ x,
      (W t x).fst = (∫ y, q a y t x (W a y).fst) +
        (∫ z : ℝ × Torus2 in Ioo a t ×ˢ univ, q z.1 z.2 t x (F z.1 z.2).fst) ∧
      (W t x).snd = (∫ y, p a y t x (W a y).snd) +
        (∫ z : ℝ × Torus2 in Ioo a t ×ˢ univ, p z.1 z.2 t x (F z.1 z.2).snd))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (G u : ℝ → Torus2 → Y) (j' : torusC1Submodule Y),
      ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => G z.1 (torusProj z.2)) ∧
      (∀ t ∈ Icc a b, ∀ x, ‖G t x - F t x‖ ≤ ε) ∧
      IsClassicalSolOn (fun t f x => cutoff_pairOperator S B t f x + G t x) (Icc a b) u ∧
      ⇑j'.1.1 = u a ∧ ‖j' - j₀‖ ≤ ε ∧
      ∀ t ∈ Icc a b, ∀ x, ‖u t x - W t x‖ ≤ ε := by
  let cA : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ _
  let cH : CompleteSpace V := FiniteDimensional.complete ℝ _
  let cY : CompleteSpace Y := FiniteDimensional.complete ℝ _
  let fst := WithLp.fstL 2 ℝ (OneFormVal 𝔤) V
  let snd := WithLp.sndL 2 ℝ (OneFormVal 𝔤) V
  let e : OneFormVal 𝔤 →L[ℝ] Y := yInl
  let k : V →L[ℝ] Y := yInr
  obtain ⟨M, hM, hG⟩ := cutoff_pairGauss S hB hκ hq hp
  have hGq {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (y x : Torus2) :=
    (hG hs hst ht y x).1
  have hGp {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (y x : Torus2) :=
    (hG hs hst ht y x).2
  have hFA : ContinuousOn (Function.uncurry fun s y => (F s y).fst) (Icc a b ×ˢ univ) :=
    fst.continuous.comp_continuousOn hF
  have hFH : ContinuousOn (Function.uncurry fun s y => (F s y).snd) (Icc a b ×ˢ univ) :=
    snd.continuous.comp_continuousOn hF
  refine cutoff_exists_classical_kernel_approx ha hab hb (cutoff_pairFundamental S hq hp)
    hM (fun hs hst ht y x => (cutoff_norm_endSum_le _ _).trans
      (max_le (hGq hs hst ht y x) (hGp hs hst ht y x))) hF j₀ h₀ ?_ ?_ ?_ hε
  · intro t ht x
    have hm := hMild t ht x
    have hWa : Continuous (W a) := h₀ ▸ j₀.1.1.continuous
    have hqi := cutoff_pair_row_integrable ha ht.1 (ht.2.trans hb) hq.1.continuousOn
      (fst.continuous.comp hWa) x
    have hpi := cutoff_pair_row_integrable ha ht.1 (ht.2.trans hb) hp.1.continuousOn
      (snd.continuous.comp hWa) x
    obtain ⟨hFiA, _⟩ := cutoff_pair_positive_integrals ha ht.1 ht.2 hb
      hq.1.continuousOn hM hGq hFA x
    obtain ⟨hFiH, _⟩ := cutoff_pair_positive_integrals ha ht.1 ht.2 hb
      hp.1.continuousOn hM hGp hFH x
    change W t x = (∫ y, yEndSum (q a y t x) (p a y t x) (W a y)) +
      ∫ z : ℝ × Torus2 in Ioo a t ×ˢ univ,
        yEndSum (q z.1 z.2 t x) (p z.1 z.2 t x) (F z.1 z.2)
    rw [cutoff_pairKernel_integral hqi hpi, cutoff_pairKernel_integral hFiA hFiH]
    calc
      W t x = e (W t x).fst + k (W t x).snd := (cutoff_pair_eta _).symm
      _ = _ := by rw [hm.1, hm.2, map_add, map_add]; abel
  · intro t ht u v hu hv x
    exact cutoff_pairOperator_add S
      ((contDiff_torusLift_slice hB.1.2.1.1 ⟨ha.trans ht.1, ht.2.le.trans hb⟩).of_le (by simp))
      hu hv x
  exact fun δ hδ => cutoff_exists_smooth_pair_response S hB.1.2.1 hq hp ha hab hb
    hM hGq hGp hF hδ

private noncomputable def cutoff_pairDrift (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (j : Fin 2) (t : ℝ) (x : Torus2) : Y →L[ℝ] Y :=
  yEndSum (covLapCurvFirstOrder S.bracket.toContinuousBilinearMap (B t) j x)
    (covLapFirstOrder S.ρStar.toContinuousLinearMap (B t) j x)

private noncomputable def cutoff_pairPotential (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (t : ℝ) (x : Torus2) : Y →L[ℝ] Y :=
  yEndSum (covLapCurvZerothOrder S S.bracket.toContinuousBilinearMap (B t) x)
    (covLapZerothOrder S.ρStar.toContinuousLinearMap (B t) x)

private theorem cutoff_pairOperator_flat (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {t : ℝ}
    (hB : ContDiff ℝ 1 (B t ∘ torusProj)) {f : Torus2 → Y}
    (hf : ContDiff ℝ 2 (f ∘ torusProj)) (x : Torus2) :
    cutoff_pairOperator S B t f x = flatLap f x +
      ((∑ j, cutoff_pairDrift S B j t x (torusPartial j f x)) +
        cutoff_pairPotential S B t x (f x)) := by
  let fst := WithLp.fstL 2 ℝ (OneFormVal 𝔤) V
  let snd := WithLp.sndL 2 ℝ (OneFormVal 𝔤) V
  let br := S.bracket.toContinuousBilinearMap
  let act := S.ρStar.toContinuousLinearMap
  have hBr : (ContinuousLinearMap.coeLM ℝ).comp br.toLinearMap = S.bracket := by
    ext u v
    rfl
  have hAct : (ContinuousLinearMap.coeLM ℝ).comp act.toLinearMap = higgsAct S := by
    ext v w
    exact congrArg (fun A : V →L[ℝ] V => A w)
      (congrFun (LinearMap.coe_toContinuousLinearMap' S.ρStar) v)
  have hfst : ContDiff ℝ 2 ((fun y => (f y).fst) ∘ torusProj) := fst.contDiff.comp hf
  have hsnd : ContDiff ℝ 2 ((fun y => (f y).snd) ∘ torusProj) := snd.contDiff.comp hf
  have h₁ (j : Fin 2) : ContDiff ℝ 1 (torusPartial j f ∘ torusProj) := by
    have h2 : ContDiff ℝ (1 + 1) (f ∘ torusProj) := by simpa only [one_add_one_eq_two] using hf
    have h := (ContinuousLinearMap.apply ℝ Y (Pi.single j 1)).contDiff.comp
      (h2.fderiv_right (m := 1) le_rfl)
    rw [show torusPartial j f ∘ torusProj =
        (ContinuousLinearMap.apply ℝ Y (Pi.single j 1)) ∘ fderiv ℝ (f ∘ torusProj) from
      funext fun y => torusPartial_torusProj (hf.differentiable (by simp) y) j]
    exact h
  have hAf (j : Fin 2) :
      torusPartial j (fun y => (f y).fst) = fun y => (torusPartial j f y).fst :=
    funext fun y => torusPartial_clm_comp fst (hf.of_le (by simp)) j y
  have hHf (j : Fin 2) :
      torusPartial j (fun y => (f y).snd) = fun y => (torusPartial j f y).snd :=
    funext fun y => torusPartial_clm_comp snd (hf.of_le (by simp)) j y
  have hAS (j : Fin 2) : torusPartial j (fun y => (torusPartial j f y).fst) x =
      (torusPartial j (torusPartial j f) x).fst := torusPartial_clm_comp fst (h₁ j) j x
  have hHS (j : Fin 2) : torusPartial j (fun y => (torusPartial j f y).snd) x =
      (torusPartial j (torusPartial j f) x).snd := torusPartial_clm_comp snd (h₁ j) j x
  have hA := covLapCurv_eq_sum_torusPartial_add S br hB hfst x
  have hH := covLap_eq_sum_torusPartial_add act hB hsnd x
  simp_rw [hBr, hAf, hAS, Finset.sum_add_distrib] at hA
  simp_rw [hAct, hHf, hHS, Finset.sum_add_distrib] at hH
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change (cutoff_pairOperator S B t f x).fst = (_ : Y).fst
    have hproj (z : Y) : z.fst = fst z := (WithLp.fstL_apply 2 ℝ _ _ z).symm
    simp only [hproj, cutoff_pairOperator, flatLap, cutoff_pairDrift, cutoff_pairPotential,
      cutoff_endSum_eq, map_add, map_sum]
    have hl (u : OneFormVal 𝔤) : (yInl u : Y).fst = u := rfl
    have hr (v : V) : (yInr v : Y).fst = 0 := rfl
    simp only [fst, WithLp.fstL_apply, hl, hr, add_zero, ← add_assoc]
    exact hA
  · change (cutoff_pairOperator S B t f x).snd = (_ : Y).snd
    have hproj (z : Y) : z.snd = snd z := (WithLp.sndL_apply 2 ℝ _ _ z).symm
    simp only [hproj, cutoff_pairOperator, flatLap, cutoff_pairDrift, cutoff_pairPotential,
      cutoff_endSum_eq, map_add, map_sum]
    have hl (u : OneFormVal 𝔤) : (yInl u : Y).snd = 0 := rfl
    have hr (v : V) : (yInr v : Y).snd = v := rfl
    simp only [snd, WithLp.sndL_apply, hl, hr, zero_add, ← add_assoc]
    exact hH

private theorem cutoff_pairDrift_smooth (S : YMHSetting n 𝔤 V)
    {I : Set ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (I ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => cutoff_pairDrift S B j z.1 (torusProj z.2)) (I ×ˢ univ) := by
  have hA := contDiffOn_covLapCurvFirstOrder_lift S.bracket.toContinuousBilinearMap hB j
  have hH := contDiffOn_covLapFirstOrder_lift S.ρStar.toContinuousLinearMap hB j
  exact cutoff_contDiffOn_endSum hA hH

private theorem cutoff_pairPotential_smooth (S : YMHSetting n 𝔤 V)
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => cutoff_pairPotential S B z.1 (torusProj z.2))
      (Icc a b ×ˢ univ) := by
  have hB' : ContDiffOn ℝ ((⊤ : ℕ∞) + (1 : ℕ∞ω))
      (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc a b ×ˢ univ) := by
    simpa using hB
  have hA := contDiffOn_covLapCurvZerothOrder_lift S S.bracket.toContinuousBilinearMap hab hB'
  have hH := contDiffOn_covLapZerothOrder_lift S.ρStar.toContinuousLinearMap hab hB'
  exact cutoff_contDiffOn_endSum hA hH

private theorem cutoff_pairParameters_smooth (S : YMHSetting n 𝔤 V)
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔤} {L : ℝ → Torus2 → Y}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc a b ×ˢ univ))
    (hL : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => L z.1 (torusProj z.2))
      (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      (fun j => cutoff_pairDrift S B j z.1 (torusProj z.2),
        cutoff_pairPotential S B z.1 (torusProj z.2), B z.1 (torusProj z.2),
        L z.1 (torusProj z.2), torusSpatialDerivative (L z.1) (torusProj z.2)))
      (Icc a b ×ˢ univ) := by
  have hD := contDiffOn_pi.mpr fun j => cutoff_pairDrift_smooth S hB j
  have hZ := cutoff_pairPotential_smooth S hab hB
  refine hD.prodMk (hZ.prodMk (hB.prodMk (hL.prodMk ?_)))
  unfold torusSpatialDerivative
  refine ContDiffOn.sum fun j _ => ?_
  have hs := contDiffOn_torusPartial_lift (f := L) hab (m := (⊤ : ℕ∞))
    (by simpa using hL) j
  let nAdd : NormedAddCommGroup ((Fin 2 → ℝ) →L[ℝ] Y) :=
    ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
  let nSpace : NormedSpace ℝ ((Fin 2 → ℝ) →L[ℝ] Y) :=
    ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)
  let M : Y →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] Y) :=
    ContinuousLinearMap.smulRightL ℝ (Fin 2 → ℝ) Y (ContinuousLinearMap.proj j)
  have hM : ContDiff ℝ (⊤ : ℕ∞) (fun v : Y => M v) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Y) (F := (Fin 2 → ℝ) →L[ℝ] Y) M
  exact hM.comp_contDiffOn hs

private theorem cutoff_pairPotential_continuous (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B) :
    ContinuousOn (Function.uncurry (cutoff_pairPotential S B)) (Ioc 0 T ×ˢ univ) := by
  apply continuousOn_torus_slab_of_lift
  intro z hz
  have hd := half_pos hz.1.1
  have hdt := half_lt_self hz.1.1
  have hsub : Icc (z.1 / 2) T ⊆ Ioc 0 T := fun _ h => ⟨hd.trans_le h.1, h.2⟩
  have h := (cutoff_pairPotential_smooth S (hdt.trans_le hz.1.2)
    (hB.1.mono (prod_mono_left hsub))).continuousOn z ⟨⟨hdt.le, hz.1.2⟩, mem_univ _⟩
  apply h.mono_of_mem_nhdsWithin
  have hlo : ∀ᶠ q : ℝ × (Fin 2 → ℝ) in 𝓝 z, z.1 / 2 < q.1 :=
    continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hdt)
  filter_upwards [hlo.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hq'
  exact ⟨⟨hq.le, hq'.1.2⟩, mem_univ _⟩

private theorem cutoff_pair_residual_classical (S : YMHSetting n 𝔤 V)
    {κ T η : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {H₀ : TestDual V}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsInitialClassFlow S κ T A₀ B) (hκ : κ < 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (hp : IsCovHeatKernel (higgsAct S) T B p)
    {v : ℝ → Torus2 → V} (hv : IsCovHeatPropagation (higgsAct S) η T B H₀ v)
    {CA : 𝔤 →ₗ[ℝ] 𝔤} {CΦ : V →ₗ[ℝ] V} {L U : ℝ → Torus2 → Y}
    (hL : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => L z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hMild : CutoffMildIdentity S T B CA CΦ q p v L U)
    (J : C(Ioc (0 : ℝ) T, torusC1Submodule Y))
    (hJ : ∀ (t : Ioc (0 : ℝ) T) x, (J t).1.1 x = U t x)
    {M : ℝ} (hM : ∀ t ∈ Ioc 0 T, ∀ x,
      ‖cutoffNonlinearity S B CA CΦ U t x‖ ≤ M * t ^ (-(3 / 4 : ℝ))) :
    IsClassicalSolOn (fun t f x => cutoff_pairOperator S B t f x +
      cutoffNonlinearity S B CA CΦ U t x) (Ioc 0 T) (U - L) := by
  let W := U - L
  let F := cutoffNonlinearity S B CA CΦ U
  let D := cutoff_pairDrift S B
  let Z := cutoff_pairPotential S B
  have hBc : ContinuousOn (Function.uncurry B) (Ioc 0 T ×ˢ univ) :=
    continuousOn_torus_slab_of_lift hB.1.2.1.1.continuousOn
  have hFc : ContinuousOn (Function.uncurry F) (Ioc 0 T ×ˢ univ) :=
    cutoffNonlinearity_continuousOn_of_firstJet S hBc CA CΦ J hJ
  obtain ⟨JL, hJL⟩ := exists_torusFirstJetPath_of_contDiffOn_Ioc (f := L) (hL.of_le (by simp))
  let JW := J - JL
  have hJW (t : Ioc (0 : ℝ) T) : (JW t).1.1 = W t := by
    funext x
    change (J t).1.1 x - (JL t).1.1 x = U t x - L t x
    rw [hJ, hJL]
  have hWc : ContinuousOn (Function.uncurry W) (Ioc 0 T ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let i (p : (Ioc 0 T ×ˢ (univ : Set Torus2))) : Ioc (0 : ℝ) T := ⟨p.1.1, p.2.1⟩
    have hi : Continuous i := (continuous_fst.comp continuous_subtype_val).subtype_mk _
    exact (((continuous_fst.comp continuous_subtype_val).comp (JW.continuous.comp hi)).eval
      (continuous_snd.comp continuous_subtype_val)).congr (fun p => congrFun (hJW (i p)) p.1.2)
  obtain ⟨Ψ₀, hΨ₀, hPoly⟩ := cutoffNonlinearity_has_smooth_jet_formula S CA CΦ
  let bg (s : ℝ) (x : Torus2) :=
    (fun j => D j s x, Z s x, B s x, L s x, torusSpatialDerivative (L s) x)
  let Ψ (z : ((Fin 2 → Y →L[ℝ] Y) × (Y →L[ℝ] Y) × OneFormVal 𝔤 ×
      (Y × ((Fin 2 → ℝ) →L[ℝ] Y))) × (Y × ((Fin 2 → ℝ) →L[ℝ] Y))) : Y :=
    ((∑ j, z.1.1 j (z.2.2 (Pi.single j 1))) + z.1.2.1 z.2.1) +
      Ψ₀ (z.1.2.2.1, z.2.1 + z.1.2.2.2.1, z.2.2 + z.1.2.2.2.2)
  have hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ := by
    unfold Ψ
    refine (ContDiff.add (ContDiff.add (ContDiff.sum fun j _ => ?_) ?_) (hΨ₀.comp ?_))
    all_goals fun_prop
  let yFinite : FiniteDimensional ℝ Y := inferInstance
  let endFinite : FiniteDimensional ℝ (Y →L[ℝ] Y) := ContinuousLinearMap.finiteDimensional
  let jetFinite : FiniteDimensional ℝ ((Fin 2 → ℝ) →L[ℝ] Y) :=
    ContinuousLinearMap.finiteDimensional
  refine cutoff_isClassicalSolOn_of_positive_approx D Z (fun j => ?_) ?_ hFc
    (fun t ht f hf x => cutoff_pairOperator_flat S
      ((contDiff_torusLift_slice hB.1.2.1.1 ht).of_le (by simp)) hf x)
    JW hJW hΨ (bg := bg) (fun {a b} ha hab hb => ?_) (fun t x => ?_)
    (fun {a b} ha hab hb ε hε => ?_)
  · exact continuousOn_torus_slab_of_lift (cutoff_pairDrift_smooth S hB.1.2.1.1 j).continuousOn
  · exact cutoff_pairPotential_continuous S hB.1.2.1
  · have hSub : Icc a b ⊆ Ioc 0 T := fun _ h => ⟨ha.trans_le h.1, h.2.trans hb⟩
    exact cutoff_pairParameters_smooth S hab (hB.1.2.1.1.mono (prod_mono_left hSub))
      (hL.mono (prod_mono_left hSub))
  · have hadd : JW t + JL t = J t := sub_add_cancel _ _
    have hval := congrArg (fun j : torusC1Submodule Y => j.1.1 x) hadd
    have hder := congrArg (fun j : torusC1Submodule Y => j.1.2 x) hadd
    have hLder : (JL t).1.2 x = torusSpatialDerivative (L t) x := by
      have he : (JL t).1.1 = L t := funext (hJL t)
      rw [← he, torusC1Submodule_snd_eq_torusSpatialDerivative]
    change (JW t).1.1 x + (JL t).1.1 x = (J t).1.1 x at hval
    rw [hJL t x] at hval
    change (JW t).1.2 x + (JL t).1.2 x = (J t).1.2 x at hder
    rw [hLder] at hder
    unfold Ψ bg
    simp only [← torusPartial_eq_torusC1Submodule_snd, hval, hder, hPoly B U t (J t) (hJ t)]
  · have hSub : Icc a b ⊆ Ioc 0 T := fun _ h => ⟨ha.trans_le h.1, h.2.trans hb⟩
    obtain ⟨g, u, j', hg, hgc, hu, hj', hjc, huc⟩ := cutoff_exists_classical_pair_approx S
      hB hκ hq hp ha hab hb (hFc.mono (prod_mono_left hSub)) (JW ⟨a, ha, hab.le.trans hb⟩)
      (hJW ⟨a, ha, hab.le.trans hb⟩)
      (fun t ht x => cutoffMildIdentity_positiveSlab S hB hκ hq hp hv hMild hWc hFc hM
        ha ht.1 (ht.2.trans hb) x) hε
    exact ⟨u, g, j', hu, continuousOn_torus_slab_of_lift hg.contDiffOn.continuousOn,
      hj', hjc, hgc, huc⟩

/-- Internal (L1692–1716; finding F-§8-rec). The mild identity of the cutoff solution, with a
continuous first jet and a `t^(-3/4)` envelope, gives the classical SYMH-ε solution on `(0, T]`
with the strong initial traces and the two bounds. -/
theorem isSYMHEpsSol_of_cutoffMildIdentity (S : YMHSetting n 𝔤 V) :
  ∀ {ϰ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {H₀ : TestDual V}
    {B C ξ : ℝ → Torus2 → OneFormVal 𝔤} {H v ζ : ℝ → Torus2 → V}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    {CA : 𝔤 →ₗ[ℝ] 𝔤} {CΦ : V →ₗ[ℝ] V}
    (L U R : ℝ → Torus2 → Y),
    let κ := kappaOf ϰ
    0 < ϰ → ϰ < 1 / 64 → 0 < T → T ≤ 1 / 128 →
    IsInitialClassFlow S κ T A₀ B → IsCovHeatKernelCurv S S.bracket T B q →
    IsCovHeatKernel (higgsAct S) T B p →
    IsCovHeatPropagation (higgsAct S) (roughDataWeightOf ϰ) T B H₀ v →
    IsClassicalSolOn (fun t l x => covLapCurv S S.bracket (B t) l x + ξ t x)
      (Ioc 0 T) (fun t x => (L t x).fst) →
    IsClassicalSolOn (fun t l x => covLap (higgsAct S) (B t) l x + ζ t x)
      (Ioc 0 T) (fun t x => (L t x).snd) →
    (∃ δ > 0, ∀ t ∈ Ioc 0 T, t < δ → L t = 0) →
    IsDeterministicSystemSol S T B C H H₀ →
    deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ →
    deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ →
    (∃ h : ℝ → TestDual V, IsContNegHolderOn (-κ) (Icc 0 T) h ∧
      h 0 = H₀ ∧ ∀ t ∈ Ioc 0 T, IsRepresentedBy (h t) (H t)) →
    ContinuousOn (Function.uncurry R) (Icc 0 T ×ˢ (univ : Set Torus2)) →
    (∀ x, R 0 x = 0) →
    (∀ t ∈ Ioc 0 T, ∀ x, U t x = L t x + (yInl (C t x) + yInr (H t x)) + R t x) →
    CutoffMildIdentity S T B CA CΦ q p v L U →
    (∃ J : C(Ioc (0 : ℝ) T, torusC1Submodule Y),
      ∀ (t : Ioc (0 : ℝ) T) x, (J t).1.1 x = U t x) →
    (∃ M : ℝ, ∀ t ∈ Ioc 0 T, ∀ x,
      ‖cutoffNonlinearity S B CA CΦ U t x‖ ≤ M * t ^ (-(3 / 4 : ℝ))) →
    IsSYMHEpsSol S κ T A₀ H₀ B CA CΦ ξ ζ
      (fun t x => B t x + (U t x).fst) (fun t x => (U t x).snd) := by
  intro ϰ T A₀ H₀ B C ξ H v ζ q p CA CΦ L U R κ hϰ hϰ₁ hT hT₁ hB hq hp hv
    hLA hLH hL₀ hD _ hH hH₀ hR hR₀ hU hMild ⟨J, hJ⟩ ⟨M, hM⟩
  have hκ : 0 < κ := pow_pos hϰ _
  have hκ₁ : κ < 1 := pow_lt_one₀ hϰ.le (hϰ₁.trans (by norm_num)) (by decide : 64 ≠ 0)
  let e : OneFormVal 𝔤 →L[ℝ] Y := yInl
  let k : V →L[ℝ] Y := yInr
  let fst := WithLp.fstL 2 ℝ (OneFormVal 𝔤) V
  let snd := WithLp.sndL 2 ℝ (OneFormVal 𝔤) V
  have hL : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => L z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ) :=
    ((e.contDiff.comp_contDiffOn hLA.1).add (k.contDiff.comp_contDiffOn hLH.1)).congr
      (fun z _ => (cutoff_pair_eta (L z.1 (torusProj z.2))).symm)
  have hW := cutoff_pair_residual_classical S hB hκ₁ hq hp hv hL hMild J hJ hM
  have hUs := (hW.1.add hL).congr
    (fun z _ => (sub_add_cancel (U z.1 (torusProj z.2)) (L z.1 (torusProj z.2))).symm)
  obtain ⟨ha, hh, hnormH, hnormA⟩ := cutoff_traces_and_bounds S hκ hT (hT₁.trans (by norm_num))
    hB.1 hD hH hH₀ (continuousOn_torus_slab_of_lift hLA.1.continuousOn)
    (continuousOn_torus_slab_of_lift hLH.1.continuousOn) hL₀ hR hR₀ hU
  refine ⟨hT, hB.1.2.1.1.add (fst.contDiff.comp_contDiffOn hUs),
    snd.contDiff.comp_contDiffOn hUs,
    cutoffClassical_velocities_of_residual S hB.1.2.1 hLA hLH hUs ?_, ha, hh, hnormH, ?_⟩
  · intro t ht x
    have hd := hW.2 t (by rwa [interior_Ioc]) x
    have h₁ := fst.hasFDerivAt.comp_hasDerivAt t hd
    have h₂ := snd.hasFDerivAt.comp_hasDerivAt t hd
    have hlf (a : OneFormVal 𝔤) : (yInl a : Y).fst = a := rfl
    have hrf (b : V) : (yInr b : Y).fst = 0 := rfl
    have hls (a : OneFormVal 𝔤) : (yInl a : Y).snd = 0 := rfl
    have hrs (b : V) : (yInr b : Y).snd = b := rfl
    exact ⟨by simpa only [fst, Function.comp_def, WithLp.fstL_apply, cutoff_pairOperator,
      WithLp.add_fst, hlf, hrf, add_zero, Pi.sub_apply] using h₁,
      by simpa only [snd, Function.comp_def, WithLp.sndL_apply, cutoff_pairOperator,
        WithLp.add_snd, hls, hrs, zero_add, Pi.sub_apply] using h₂⟩
  · simpa only [add_sub_cancel_left] using hnormA

end PairedKernel

end YangMillsGlobal.Proofs

end
