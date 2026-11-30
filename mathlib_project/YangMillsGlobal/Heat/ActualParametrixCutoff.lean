/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.LocalizedRayTransport

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Maps.Basic
import YangMillsGlobal.Heat.Monotonicity
import YangMillsGlobal.Heat.TorusHeatKernelAnnulus
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.YMFlow.FlatHeat.TorusTranslation
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Support of the derivatives of the actual parametrix cutoff -/

public section

open Filter Set
open scoped Topology

namespace YangMillsGlobal

private theorem cutoffDerivatives_eq_zero_of_eventuallyEq_const
    {f : Torus2 → ℝ} {x : Torus2} {a : ℝ} (h : f =ᶠ[𝓝 x] fun _ => a) :
    (∀ j : Fin 2, torusPartial j f x = 0) ∧ flatLap f x = 0 := by
  have hFirst (j : Fin 2) : torusPartial j f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h.eventually_nhds] with z hz
    rw [torusPartial_congr_of_eventuallyEq hz j]
    simp [torusPartial]
  refine ⟨fun j => (hFirst j).eq_of_nhds, ?_⟩
  rw [flatLap]
  apply Finset.sum_eq_zero
  intro j _
  rw [torusPartial_congr_of_eventuallyEq (hFirst j) j]
  simp [torusPartial]

/-- A nonzero first derivative or Laplacian of the actual torus cutoff lies
on the separated annulus from TeX L5257–5265. -/
theorem mem_Icc_of_ne_zero_centredCellLiftCutoff_derivatives
    (y : Fin 2 → ℝ) {χ : (Fin 2 → ℝ) → ℝ} {c : ℝ}
    (hNear : ∀ δ, ‖δ‖ < c → χ δ = 1)
    (hSupp : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (x : Torus2) :
    let cutoff : Torus2 → ℝ := fun z => χ (centredCellLift y z - y)
    ((∃ j : Fin 2, torusPartial j cutoff x ≠ 0) ∨ flatLap cutoff x ≠ 0) →
      ‖x - torusProj y‖ ∈ Icc c (1 / 10) := by
  intro cutoff hnonzero
  have hdist : Continuous fun z : Torus2 => ‖z - torusProj y‖ :=
    (continuous_id.sub continuous_const).norm
  have hn (a : ℝ) (h : cutoff =ᶠ[𝓝 x] fun _ => a) : False := by
    obtain ⟨hGrad, hLap⟩ := cutoffDerivatives_eq_zero_of_eventuallyEq_const h
    rcases hnonzero with ⟨j, hj⟩ | hl
    · exact hj (hGrad j)
    · exact hl hLap
  refine ⟨le_of_not_gt (fun hx => hn 1 ?_), le_of_not_gt (fun hx => hn 0 ?_)⟩
  · filter_upwards [(hdist.tendsto x).eventually (gt_mem_nhds hx)] with z hz
    exact hNear _ (by rwa [norm_centredCellLift_sub])
  · filter_upwards [(hdist.tendsto x).eventually (lt_mem_nhds hx)] with z hz
    change χ (centredCellLift y z - y) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hle := mem_closedBall_zero_iff.mp (hSupp hmem)
    rw [norm_centredCellLift_sub] at hle
    exact (not_lt_of_ge hle) hz

/-- A nonzero derivative of the torus cutoff lies over the support of the
original cutoff in the interior of the centered period cell. -/
theorem centredCellLift_sub_mem_tsupport_of_ne_zero_cutoffDerivatives
    (y : Fin 2 → ℝ) {χ : (Fin 2 → ℝ) → ℝ}
    (hSupp : tsupport χ ⊆ Metric.closedBall 0 (1 / 10)) (x : Torus2) :
    let cutoff : Torus2 → ℝ := fun z => χ (centredCellLift y z - y)
    let δ := centredCellLift y x - y
    ((∃ j : Fin 2, torusPartial j cutoff x ≠ 0) ∨ flatLap cutoff x ≠ 0) →
      δ ∈ tsupport χ ∧ (∀ j, |δ j| < Real.pi) ∧ torusProj (y + δ) = x := by
  intro cutoff δ hne
  have hNear (z : Fin 2 → ℝ) (hz : ‖z‖ < 0) : χ z = 1 :=
    ((not_lt_of_ge (norm_nonneg z)) hz).elim
  have hClose : ‖δ‖ ≤ 1 / 10 := (norm_centredCellLift_sub y x).trans_le
    (mem_Icc_of_ne_zero_centredCellLiftCutoff_derivatives y hNear hSupp x hne).2
  have hCell (j : Fin 2) : |δ j| < Real.pi := calc
    _ = ‖δ j‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖δ‖ := norm_le_pi_norm δ j
    _ ≤ 1 / 10 := hClose
    _ < Real.pi := by linarith [Real.pi_gt_three]
  have hProj : torusProj (y + δ) = x := by
    dsimp only [δ]
    rw [add_sub_cancel, torusProj_centredCellLift]
  refine ⟨?_, hCell, hProj⟩
  by_contra hOut
  have hz := notMem_tsupport_iff_eventuallyEq.1 hOut
  have hsub : Tendsto (fun z : Fin 2 → ℝ => z - y) (𝓝 (y + δ)) (𝓝 δ) := by
    simpa only [add_sub_cancel_left] using (continuous_sub_right y).tendsto (y + δ)
  have hmap : Filter.map torusProj (𝓝 (y + δ)) = 𝓝 x := by
    rw [← hProj]
    exact torusProj_isOpenQuotientMap.isOpenMap.map_nhds_eq
      torusProj_isOpenQuotientMap.continuous.continuousAt
  have hZero : cutoff =ᶠ[𝓝 x] fun _ => 0 := by
    rw [← hmap]
    apply Filter.eventually_map.2
    filter_upwards [eventually_centredCellLift_torusProj hCell, hsub.eventually hz] with z hz hz₀
    simpa only [cutoff, hz, Pi.zero_apply] using hz₀
  obtain ⟨hGrad, hLap⟩ := cutoffDerivatives_eq_zero_of_eventuallyEq_const hZero
  rcases hne with ⟨j, hj⟩ | hl
  · exact hj (hGrad j)
  · exact hl hLap

/-- Each scalar coefficient containing a cutoff derivative in the actual
residual has the short-time power gain, with its size proportional to that
derivative of the cutoff (TeX L5257–5265). -/
theorem exists_abs_parametrix_cutoffDerivative_coefficients_le
    (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, 0 < t → t ≤ 1 →
      ∀ (y : Fin 2 → ℝ) {χ : (Fin 2 → ℝ) → ℝ},
        (∀ δ, ‖δ‖ < c → χ δ = 1) →
        tsupport χ ⊆ Metric.closedBall 0 (1 / 10) → ∀ x : Torus2,
        let cutoff : Torus2 → ℝ := fun z => χ (centredCellLift y z - y)
        let H : Torus2 → ℝ := fun z => torusHeatKernel t (z - torusProj y)
        let M := C * t ^ k * Real.exp (-‖x - torusProj y‖ ^ 2 / (16 * t))
        (∀ j : Fin 2, |torusPartial j H x * torusPartial j cutoff x| ≤
          M * |torusPartial j cutoff x|) ∧
        (∀ j : Fin 2, |H x * torusPartial j cutoff x| ≤ M * |torusPartial j cutoff x|) ∧
        |H x * flatLap cutoff x| ≤ M * |flatLap cutoff x| := by
  obtain ⟨C, hC, hK⟩ := exists_torusHeatKernel_le_pow_mul_gaussian_of_separated k hc
  obtain ⟨D, _, hD⟩ := exists_abs_torusPartial_torusHeatKernel_le_pow_mul_gaussian_of_separated k hc
  refine ⟨max C D, hC.trans_le (le_max_left _ _), ?_⟩
  intro t ht ht₁ y χ hNear hSupp x cutoff H M
  let δ := centredCellLift y x - y
  have hproj : torusProj δ = x - torusProj y := by
    calc
      _ = torusProj (centredCellLift y x) - torusProj y := by
        funext i
        simp [torusProj, δ]
      _ = _ := by rw [torusProj_centredCellLift]
  have hband := mem_Icc_of_ne_zero_centredCellLiftCutoff_derivatives y hNear hSupp x
  have hH (hsep : c ≤ ‖x - torusProj y‖) : |H x| ≤ M := by
    rw [abs_of_nonneg (torusHeatKernel_pos ht _).le]
    exact (hK ht ht₁ _ hsep).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (Real.exp_nonneg _))
  refine ⟨fun j => ?_, fun j => ?_, ?_⟩
  · by_cases hj : torusPartial j cutoff x = 0
    · simp [hj]
    obtain ⟨hsep, hclose⟩ := hband (Or.inl ⟨j, hj⟩)
    have hz : |δ j| ≤ 1 / 10 := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm δ j).trans ((norm_centredCellLift_sub y x).trans_le hclose)
    have h := hD ht ht₁ δ j hz (by rwa [hproj])
    rw [hproj] at h
    have hTranslate :
        torusPartial j H x = torusPartial j (torusHeatKernel t) (x - torusProj y) := by
      simpa only [H, sub_eq_add_neg] using
        torusPartial_translate (torusHeatKernel t) (-torusProj y) x j
    rw [abs_mul, hTranslate]
    exact mul_le_mul_of_nonneg_right (h.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        (Real.exp_nonneg _))) (abs_nonneg _)
  · by_cases hj : torusPartial j cutoff x = 0
    · simp [hj]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hH (hband (Or.inl ⟨j, hj⟩)).1) (abs_nonneg _)
  · by_cases hl : flatLap cutoff x = 0
    · simp [hl]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hH (hband (Or.inr hl)).1) (abs_nonneg _)

/-- Translating a planar function by its centre translates its Fréchet derivative. -/
private theorem hasFDerivAt_comp_sub_centre {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin 2 → ℝ) → F} {y x : Fin 2 → ℝ} (hf : DifferentiableAt ℝ f (x - y)) :
    HasFDerivAt (fun z => f (z - y)) (fderiv ℝ f (x - y)) x := by
  have hs : HasFDerivAt (fun z : Fin 2 → ℝ => z - y)
      (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) x :=
    (hasFDerivAt_id x).sub_const y
  have h := hf.hasFDerivAt.comp x hs
  simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using h

/-- The first derivatives and the coordinate Laplacian of the actual torus cutoff
are bounded uniformly in the centre and the point (TeX L5257–5265). -/
theorem exists_centredCellLiftCutoff_derivatives_le
    {χ : (Fin 2 → ℝ) → ℝ} (hχs : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hSupp : tsupport χ ⊆ Metric.closedBall 0 (1 / 10)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (y : Fin 2 → ℝ) (x : Torus2),
      let cutoff : Torus2 → ℝ := fun z => χ (centredCellLift y z - y)
      (∑ j : Fin 2, |torusPartial j cutoff x|) + |flatLap cutoff x| ≤ D := by
  have hχ2 : ContDiff ℝ 2 χ := hχs.of_le (by simp)
  have hχd : Differentiable ℝ χ := hχ2.differentiable (by norm_num)
  have hg₁ (j : Fin 2) : ContDiff ℝ 1 (fun w => fderiv ℝ χ w (Pi.single j 1)) :=
    (hχ2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hg₂ (j : Fin 2) : Continuous (fun w =>
      fderiv ℝ (fun v => fderiv ℝ χ v (Pi.single j 1)) w (Pi.single j 1)) :=
    ((hg₁ j).continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk (continuous_const (y := (Pi.single j 1 : Fin 2 → ℝ))))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin 2 → ℝ) (1 / 10)).exists_bound_of_continuousOn
    (((continuous_finsetSum Finset.univ fun j _ => (hg₁ j).continuous.abs).add
      (continuous_finsetSum Finset.univ fun j _ => hg₂ j).abs).continuousOn)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro y x cutoff
  by_cases hne : (∃ j : Fin 2, torusPartial j cutoff x ≠ 0) ∨ flatLap cutoff x ≠ 0
  swap
  · push Not at hne
    have h0 : (∑ j : Fin 2, |torusPartial j cutoff x|) + |flatLap cutoff x| = 0 := by
      simp [hne.1, hne.2]
    rw [h0]
    exact le_max_right _ _
  obtain ⟨δ, hδχ, hδ, hProj⟩ : ∃ δ : Fin 2 → ℝ, δ ∈ tsupport χ ∧
      (∀ i, |δ i| < Real.pi) ∧ torusProj (y + δ) = x :=
    ⟨_, centredCellLift_sub_mem_tsupport_of_ne_zero_cutoffDerivatives y hSupp x hne⟩
  subst x
  have hc : ContDiff ℝ 2 (cutoff ∘ torusProj) :=
    (contDiff_centredCellLiftCutoff_torusProj y hχs hSupp).of_le (by simp)
  have hcd : Differentiable ℝ (cutoff ∘ torusProj) := hc.differentiable (by norm_num)
  have hEq : cutoff ∘ torusProj =ᶠ[𝓝 (y + δ)] fun z => χ (z - y) := by
    filter_upwards [eventually_centredCellLift_torusProj (y := y) hδ] with z hz
    change χ (centredCellLift y (torusProj z) - y) = χ (z - y)
    rw [hz]
  have hD (z : Fin 2 → ℝ) (hz : cutoff ∘ torusProj =ᶠ[𝓝 z] fun w => χ (w - y)) :
      fderiv ℝ (cutoff ∘ torusProj) z = fderiv ℝ χ (z - y) := by
    rw [hz.fderiv_eq]
    exact (hasFDerivAt_comp_sub_centre (hχd (z - y))).fderiv
  have hFirst (j : Fin 2) :
      torusPartial j cutoff (torusProj (y + δ)) = fderiv ℝ χ δ (Pi.single j 1) := by
    rw [torusPartial_torusProj (hcd (y + δ)) j, hD _ hEq, add_sub_cancel_left]
  have hSecond (j : Fin 2) :
      torusPartial j (torusPartial j cutoff) (torusProj (y + δ)) =
        fderiv ℝ (fun v => fderiv ℝ χ v (Pi.single j 1)) δ (Pi.single j 1) := by
    have hEq₁ : torusPartial j cutoff ∘ torusProj =ᶠ[𝓝 (y + δ)]
        fun z => fderiv ℝ χ (z - y) (Pi.single j 1) := by
      rw [torusPartial_lift_eq hcd j]
      filter_upwards [hEq.eventuallyEq_nhds] with z hz
      rw [hD z hz]
    have hg : DifferentiableAt ℝ (fun w => fderiv ℝ χ w (Pi.single j 1)) (y + δ - y) :=
      (hg₁ j).differentiable (by simp) _
    rw [torusPartial_torusProj (differentiable_torusPartial_lift hc j (y + δ)) j,
      hEq₁.fderiv_eq, (hasFDerivAt_comp_sub_centre hg).fderiv, add_sub_cancel_left]
  calc (∑ j : Fin 2, |torusPartial j cutoff (torusProj (y + δ))|) +
        |flatLap cutoff (torusProj (y + δ))|
      = (∑ j : Fin 2, |fderiv ℝ χ δ (Pi.single j 1)|) +
        |∑ j : Fin 2, fderiv ℝ (fun v => fderiv ℝ χ v (Pi.single j 1)) δ (Pi.single j 1)| := by
        simp only [flatLap, hFirst, hSecond]
    _ ≤ ‖(∑ j : Fin 2, |fderiv ℝ χ δ (Pi.single j 1)|) +
        |∑ j : Fin 2, fderiv ℝ (fun v => fderiv ℝ χ v (Pi.single j 1)) δ (Pi.single j 1)|‖ :=
        Real.le_norm_self _
    _ ≤ C := hC δ (hSupp hδχ)
    _ ≤ max C 0 := le_max_left _ _

end YangMillsGlobal

end
