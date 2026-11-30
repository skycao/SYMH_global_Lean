/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.CovariantDuhamelIBP

import YangMillsGlobal.Heat.CovariantSchauder
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.LocalAtTarget

/-! # Zero-order time-integrated covariant heat bounds -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace YangMillsGlobal.Proofs

private theorem continuousOn_fundamentalSol_sourceRow
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {L : ℝ → (Torus2 → W) → Torus2 → W} {T t : ℝ} (ht : t ≤ T)
    {p : ℝ → Torus2 → ℝ → Torus2 → W →L[ℝ] W}
    (hp : IsFundamentalSolOn L T p) (x : Torus2) :
    ContinuousOn (fun z : ℝ × Torus2 => p z.1 z.2 t x) (Ioo 0 t ×ˢ univ) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let P : ℝ × (Fin 2 → ℝ) → ℝ × Torus2 := Prod.map id torusProj
  have hP : IsOpenQuotientMap P := IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
  let D : Set (ℝ × Torus2) := Ioo 0 t ×ˢ univ
  rw [continuousOn_iff_continuous_domRestrict]
  apply (hP.restrictPreimage D).continuous_comp_iff.mp
  let R (z : ℝ × (Fin 2 → ℝ)) := (z.1, z.2, t, ξ)
  have hR : Continuous R := continuous_fst.prodMk
    (continuous_snd.prodMk (continuous_const.prodMk continuous_const))
  exact hp.1.continuousOn.comp_continuous (hR.comp continuous_subtype_val)
    (fun z => ⟨z.property.1.1, z.property.1.2, ht⟩)

private theorem aestronglyMeasurable_integral_fundamentalSol_sourceRow
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {L : ℝ → (Torus2 → W) → Torus2 → W} {T t : ℝ} (ht : t ≤ T)
    {p : ℝ → Torus2 → ℝ → Torus2 → W →L[ℝ] W}
    (hp : IsFundamentalSolOn L T p)
    {G : ℝ → Torus2 → W} (hG : ContinuousOn (fun z : ℝ × Torus2 => G z.1 z.2)
      (Ioo 0 t ×ˢ univ)) (x : Torus2) :
    AEStronglyMeasurable (fun s => ∫ y, p s y t x (G s y)) (volume.restrict (Ioc 0 t)) := by
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))]
  refine AEStronglyMeasurable.integral_prod_right' (ν := (volume : Measure Torus2))
    (f := fun z : ℝ × Torus2 => p z.1 z.2 t x (G z.1 z.2)) ?_
  rw [Measure.restrict_prod_eq_prod_univ]
  exact ((continuousOn_fundamentalSol_sourceRow ht hp x).clm_apply hG).aestronglyMeasurable
    (measurableSet_Ioo.prod MeasurableSet.univ)

private theorem intervalIntegrable_and_norm_intervalIntegral_le_of_le_on_Ioo
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {t : ℝ} (ht : 0 ≤ t) {f : ℝ → W} {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 t)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioc 0 t)))
    (hbound : ∀ s ∈ Ioo 0 t, ‖f s‖ ≤ g s) :
    IntervalIntegrable f volume 0 t ∧ ‖∫ s in (0 : ℝ)..t, f s‖ ≤ ∫ s in (0 : ℝ)..t, g s := by
  have hAE : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc 0 t → ‖f s‖ ≤ g s := by
    filter_upwards [Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)) (a := 0) (b := t)] with s hs hst
    exact hbound s ((Iff.of_eq hs).mpr hst)
  refine ⟨hg.mono_fun' (by simpa only [uIoc_of_le ht] using hf) ?_, ?_⟩
  · change ∀ᵐ s ∂volume.restrict (uIoc 0 t), ‖f s‖ ≤ g s
    rw [uIoc_of_le ht, ae_restrict_iff' measurableSet_Ioc]
    exact hAE
  · exact intervalIntegral.norm_integral_le_of_norm_le ht hAE hg

variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The scalar Duhamel integral of continuous positive-time forcing obeys the
zero-order `L¹ₜL∞ₓ` estimate (L6038, L6070). -/
theorem intervalIntegrable_and_norm_intervalIntegral_scalarDuhamel_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act T B p) (ht₀ : 0 ≤ t) (ht : t ≤ T)
    {G : ℝ → Torus2 → E} (hG : ContinuousOn (fun z : ℝ × Torus2 => G z.1 z.2)
      (Ioo 0 t ×ˢ univ))
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 t)
    (hbound : ∀ s ∈ Ioo 0 t, ∀ y, ‖G s y‖ ≤ g s) (x : Torus2) :
    IntervalIntegrable (fun s => ∫ y, p s y t x (G s y)) volume 0 t ∧
      ‖∫ s in (0 : ℝ)..t, ∫ y, p s y t x (G s y)‖ ≤ ∫ s in (0 : ℝ)..t, g s := by
  refine intervalIntegrable_and_norm_intervalIntegral_le_of_le_on_Ioo ht₀ hg
    (aestronglyMeasurable_integral_fundamentalSol_sourceRow ht hp hG x) fun s hs => ?_
  have hGs : Continuous (G s) := hG.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨hs, mem_univ _⟩)
  have hg₀ : 0 ≤ g s := (norm_nonneg _).trans (hbound s hs 0)
  exact (integrable_and_norm_integral_covHeatKernel_apply_le
    S act hskew hB hp hs.1 hs.2 ht ⟨G s, hGs⟩ x).2.trans
      ((ContinuousMap.norm_le _ hg₀).mpr (hbound s hs))

/-- The curvature-coupled Duhamel integral has the analogous zero-order
bound with the accumulated potential loss over the ambient time interval. -/
theorem intervalIntegrable_and_norm_intervalIntegral_curvatureDuhamel_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (ht₀ : 0 ≤ t) (ht : t ≤ T)
    (hΦ : IntervalIntegrable
      (fun r => ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) volume 0 T)
    {G : ℝ → Torus2 → OneFormVal E}
    (hG : ContinuousOn (fun z : ℝ × Torus2 => G z.1 z.2) (Ioo 0 t ×ˢ univ))
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 t)
    (hbound : ∀ s ∈ Ioo 0 t, ∀ y, ‖G s y‖ ≤ g s) (x : Torus2) :
    IntervalIntegrable (fun s => ∫ y, q s y t x (G s y)) volume 0 t ∧
      ‖∫ s in (0 : ℝ)..t, ∫ y, q s y t x (G s y)‖ ≤
        Real.exp (∫ r in (0 : ℝ)..T, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) *
          ∫ s in (0 : ℝ)..t, g s := by
  let Φ (r : ℝ) : ℝ := ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖
  let C := Real.exp (∫ r in (0 : ℝ)..T, Φ r)
  have hpt (s : ℝ) (hs : s ∈ Ioo 0 t) : ‖∫ y, q s y t x (G s y)‖ ≤ C * g s := by
    have hGs : Continuous (G s) := hG.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨hs, mem_univ _⟩)
    have hΦ₀ (r : ℝ) : 0 ≤ Φ r := Real.iSup_nonneg (fun _ => ContinuousLinearMap.opNorm_nonneg _)
    have hmono : Real.exp (∫ r in s..t, Φ r) ≤ C :=
      Real.exp_le_exp.mpr (intervalIntegral.integral_mono_interval hs.1.le hs.2.le ht
        (Eventually.of_forall hΦ₀) hΦ)
    have hg₀ : 0 ≤ g s := (norm_nonneg _).trans (hbound s hs 0)
    exact (integrable_and_norm_integral_isCovHeatKernelCurv_apply_le
      S act hskew hB hq hs.1 hs.2 ht hGs (hbound s hs) x).2.trans
        (mul_le_mul_of_nonneg_right hmono hg₀)
  have h := intervalIntegrable_and_norm_intervalIntegral_le_of_le_on_Ioo ht₀ (hg.const_mul C)
    (aestronglyMeasurable_integral_fundamentalSol_sourceRow ht hq hG x) hpt
  simpa only [intervalIntegral.integral_const_mul] using h

end YangMillsGlobal.Proofs

end
