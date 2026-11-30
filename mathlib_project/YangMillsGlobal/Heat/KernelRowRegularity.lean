/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import YangMillsGlobal.Frozen.Heat.IsFundamentalSolOn
public import YangMillsGlobal.YMFlow.TorusCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import YangMillsGlobal.Heat.KernelRowBounds

/-! # Regularity of heat-kernel rows on separated time rectangles -/

public section

namespace YangMillsGlobal.Proofs

open MeasureTheory Set
open scoped ContDiff NNReal

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- A fundamental solution is Lipschitz in all its lifted variables on a
compact convex rectangle of strictly positive source times and positive gaps. -/
theorem exists_lipschitzOnWith_fundamentalSol_lift
    {L : ℝ → (Torus2 → W) → Torus2 → W} {T a b c d : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → W →L[ℝ] W}
    (hp : IsFundamentalSolOn L T p) (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hd : d ≤ T)
    {X Y : Set (Fin 2 → ℝ)} (hX : IsCompact X) (hY : IsCompact Y)
    (hXcv : Convex ℝ X) (hYcv : Convex ℝ Y) :
    ∃ M : ℝ≥0, LipschitzOnWith M
      (fun q : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) =>
        p q.1 (torusProj q.2.1) q.2.2.1 (torusProj q.2.2.2))
      (Icc a b ×ˢ X ×ˢ Icc c d ×ˢ Y) := by
  let Z := (Fin 2 → ℝ)
  let D : Set (ℝ × Z × ℝ × Z) := Icc a b ×ˢ univ ×ˢ Icc c d ×ˢ univ
  let S : Set (ℝ × Z × ℝ × Z) := Icc a b ×ˢ X ×ˢ Icc c d ×ˢ Y
  let f (q : ℝ × Z × ℝ × Z) := p q.1 (torusProj q.2.1) q.2.2.1 (torusProj q.2.2.2)
  have hS : S ⊆ D := fun _ hq => ⟨hq.1, mem_univ _, hq.2.2.1, mem_univ _⟩
  have hconv : Convex ℝ S :=
    (convex_Icc a b).prod (hXcv.prod ((convex_Icc c d).prod hYcv))
  have hcompact : IsCompact S :=
    isCompact_Icc.prod (hX.prod (isCompact_Icc.prod hY))
  have huniq : UniqueDiffOn ℝ D :=
    (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_univ.prod
      ((uniqueDiffOn_Icc hcd).prod uniqueDiffOn_univ))
  have hf : ContDiffOn ℝ 1 f D := by
    refine (hp.1.of_le (by simp)).mono ?_
    intro q hq
    exact ⟨ha.trans_le hq.1.1, hq.1.2.trans_lt (hbc.trans_le hq.2.2.1.1),
      hq.2.2.1.2.trans hd⟩
  have hfder : ContDiffOn ℝ 0 (fderivWithin ℝ f D) D :=
    hf.fderivWithin huniq (by norm_num)
  have hboundc : ContinuousOn (fun q => ‖fderivWithin ℝ f D q‖) S :=
    hfder.continuousOn.norm.mono hS
  obtain ⟨M, hM⟩ := hcompact.bddAbove_image hboundc
  let N : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  have hD : ∀ q ∈ S, HasFDerivWithinAt f (fderivWithin ℝ f D q) S q := by
    intro q hq
    exact ((hf.differentiableOn (by simp) q (hS hq)).hasFDerivWithinAt).mono hS
  have hBd : ∀ q ∈ S, ‖fderivWithin ℝ f D q‖₊ ≤ N := by
    intro q hq
    change ‖fderivWithin ℝ f D q‖ ≤ max M 0
    exact (hM ⟨q, hq, rfl⟩).trans (le_max_left _ _)
  exact ⟨N, hconv.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le hD hBd⟩

private theorem exists_torusProj_lift_in_box (y : Torus2) :
    ∃ η : Fin 2 → ℝ, η ∈ Icc 0 (fun _ : Fin 2 => 2 * Real.pi) ∧ torusProj η = y := by
  let ξ (j : Fin 2) := AddCircle.equivIoc (2 * Real.pi) 0 (y j)
  let η (j : Fin 2) : ℝ := ξ j
  refine ⟨η, ⟨fun j => (ξ j).property.1.le, fun j => ?_⟩, ?_⟩
  · simpa only [η, zero_add] using (ξ j).property.2
  · funext j
    exact AddCircle.coe_equivIoc

private theorem exists_torus_lifts_with_norm_sub_eq_dist (x x' : Torus2) :
    ∃ ξ ξ' : Fin 2 → ℝ,
      ξ ∈ Icc (fun _ => -Real.pi) (fun _ => 3 * Real.pi) ∧
      ξ' ∈ Icc (fun _ => -Real.pi) (fun _ => 3 * Real.pi) ∧
      torusProj ξ = x ∧ torusProj ξ' = x' ∧ ‖ξ - ξ'‖ = dist x x' := by
  obtain ⟨ξ, hξ, hp⟩ := exists_torusProj_lift_in_box x
  let δ (j : Fin 2) := AddCircle.equivIoc (2 * Real.pi) (-Real.pi) ((x' - x) j)
  let η (j : Fin 2) : ℝ := δ j
  have hη (j : Fin 2) : |η j| ≤ Real.pi := by
    apply abs_le.mpr
    exact ⟨(δ j).property.1.le, by
      have h := (δ j).property.2
      change η j ≤ -Real.pi + 2 * Real.pi at h
      linarith⟩
  have hηProj : torusProj η = x' - x := by
    funext i
    exact AddCircle.coe_equivIoc
  have hi (i : Fin 2) : ‖η i‖ = ‖(x' - x) i‖ := by
    have hperiod : 0 < 2 * Real.pi := by positivity
    have habs : |η i| ≤ |2 * Real.pi| / 2 := by
      rw [abs_of_pos hperiod, show 2 * Real.pi / 2 = Real.pi by ring]
      exact hη i
    have h := (AddCircle.norm_coe_eq_abs_iff (p := 2 * Real.pi) (x := η i) hperiod.ne').mpr habs
    change ‖torusProj η i‖ = |η i| at h
    rw [hηProj, ← Real.norm_eq_abs] at h
    exact h.symm
  have heq : ‖η‖ = ‖x' - x‖ := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro i
      rw [hi i]
      exact norm_le_pi_norm _ i
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro i
      rw [← hi i]
      exact norm_le_pi_norm _ i
  refine ⟨ξ, ξ + η, ?_, ?_, hp, ?_, ?_⟩
  · refine ⟨fun i => ?_, fun i => ?_⟩
    · have h₁ : 0 ≤ ξ i := hξ.1 i
      linarith [Real.pi_pos]
    · have h₂ : ξ i ≤ 2 * Real.pi := hξ.2 i
      linarith [Real.pi_pos]
  · refine ⟨fun i => ?_, fun i => ?_⟩
    · change -Real.pi ≤ ξ i + η i
      exact le_trans (abs_le.mp (hη i)).1 (by linarith [show 0 ≤ ξ i from hξ.1 i])
    · change ξ i + η i ≤ 3 * Real.pi
      linarith only [show ξ i ≤ 2 * Real.pi from hξ.2 i, (abs_le.mp (hη i)).2]
  · funext i
    change ((ξ i + η i : ℝ) : AddCircle (2 * Real.pi)) = x' i
    rw [AddCircle.coe_add]
    change torusProj ξ i + torusProj η i = x' i
    rw [hp, hηProj]
    change x i + (x' i - x i) = _
    abel
  · rw [show ξ - (ξ + η) = -η by abel, norm_neg, heq, dist_eq_norm, norm_sub_rev]

/-- Row increments share one bound for every source position. The terminal
position is represented in a fixed compact convex set of lifts. -/
theorem exists_norm_sub_fundamentalSol_row_le
    {L : ℝ → (Torus2 → W) → Torus2 → W} {T a b c d : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → W →L[ℝ] W}
    (hp : IsFundamentalSolOn L T p) (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hd : d ≤ T)
    {Y : Set (Fin 2 → ℝ)} (hY : IsCompact Y) (hYcv : Convex ℝ Y) :
    ∃ M : ℝ≥0, ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, ∀ t ∈ Icc c d, ∀ t' ∈ Icc c d,
      ∀ ξ ∈ Y, ∀ ξ' ∈ Y, ∀ y : Torus2,
      ‖p s y t (torusProj ξ) - p s' y t' (torusProj ξ')‖ ≤
        (M : ℝ) * (|s - s'| + |t - t'| + ‖ξ - ξ'‖) := by
  let X := Icc (0 : Fin 2 → ℝ) (fun _ : Fin 2 => 2 * Real.pi)
  obtain ⟨M, hM⟩ := exists_lipschitzOnWith_fundamentalSol_lift hp ha hab hbc hcd hd
    (show IsCompact X from isCompact_Icc) hY (show Convex ℝ X from convex_Icc _ _) hYcv
  refine ⟨M, fun s hs s' hs' t ht t' ht' ξ hξ ξ' hξ' y => ?_⟩
  obtain ⟨η, hη, rfl⟩ := exists_torusProj_lift_in_box y
  have h₁ : (s, η, t, ξ) ∈ Icc a b ×ˢ X ×ˢ Icc c d ×ˢ Y := ⟨hs, hη, ht, hξ⟩
  have h₂ : (s', η, t', ξ') ∈ Icc a b ×ˢ X ×ˢ Icc c d ×ˢ Y := ⟨hs', hη, ht', hξ'⟩
  have hh := lipschitzOnWith_iff_norm_sub_le.mp hM h₁ h₂
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ M.property
  change max ‖s - s'‖ (max ‖η - η‖ (max ‖t - t'‖ ‖ξ - ξ'‖)) ≤ _
  rw [sub_self, norm_zero, Real.norm_eq_abs, Real.norm_eq_abs]
  refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
  all_goals linarith only [abs_nonneg (s - s'), abs_nonneg (t - t'), norm_nonneg (ξ - ξ')]

/-- The squared spatial L² norm of a row increment is quadratic in the time
and terminal-lift increments, uniformly on separated time rectangles. -/
theorem exists_integral_norm_sq_sub_fundamentalSol_row_le
    {L : ℝ → (Torus2 → W) → Torus2 → W} {T a b c d : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → W →L[ℝ] W}
    (hp : IsFundamentalSolOn L T p) (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hd : d ≤ T)
    {Y : Set (Fin 2 → ℝ)} (hY : IsCompact Y) (hYcv : Convex ℝ Y) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, ∀ t ∈ Icc c d, ∀ t' ∈ Icc c d, ∀ ξ ∈ Y, ∀ ξ' ∈ Y,
      (∫ y, ‖p s y t (torusProj ξ) - p s' y t' (torusProj ξ')‖ ^ 2) ≤
        C * (|s - s'| + |t - t'| + ‖ξ - ξ'‖) ^ 2 := by
  obtain ⟨M, hM⟩ := exists_norm_sub_fundamentalSol_row_le hp ha hab hbc hcd hd hY hYcv
  refine ⟨volume.real (univ : Set Torus2) * (M : ℝ) ^ 2, by positivity, ?_⟩
  intro s hs s' hs' t ht t' ht' ξ hξ ξ' hξ'
  let δ := |s - s'| + |t - t'| + ‖ξ - ξ'‖
  let F (y : Torus2) := p s y t (torusProj ξ) - p s' y t' (torusProj ξ')
  have h₁ := memLp_fundamentalSol_row hp (ha.trans_le hs.1)
    (hs.2.trans_lt (hbc.trans_le ht.1)) (ht.2.trans hd) (torusProj ξ)
  have h₂ := memLp_fundamentalSol_row hp (ha.trans_le hs'.1)
    (hs'.2.trans_lt (hbc.trans_le ht'.1)) (ht'.2.trans hd) (torusProj ξ')
  have hF : MemLp F 2 (volume : Measure Torus2) := h₁.sub h₂
  have hI : Integrable (fun y => ‖F y‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  change (∫ y, ‖F y‖ ^ 2) ≤ volume.real (univ : Set Torus2) * (M : ℝ) ^ 2 * δ ^ 2
  calc
    _ ≤ ∫ _ : Torus2, ((M : ℝ) * δ) ^ 2 :=
      integral_mono hI (integrable_const _) (fun y =>
        pow_le_pow_left₀ (norm_nonneg _) (hM s hs s' hs' t ht t' ht' ξ hξ ξ' hξ' y) 2)
    _ = _ := by rw [integral_const, smul_eq_mul, mul_pow, mul_assoc]

/-- With terminal position fixed, the squared L² row increment bound is
uniform over every point of the torus. -/
theorem exists_integral_norm_sq_sub_fundamentalSol_row_time_le
    {L : ℝ → (Torus2 → W) → Torus2 → W} {T a b c d : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → W →L[ℝ] W}
    (hp : IsFundamentalSolOn L T p) (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hd : d ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, ∀ t ∈ Icc c d, ∀ t' ∈ Icc c d, ∀ x : Torus2,
      (∫ y, ‖p s y t x - p s' y t' x‖ ^ 2) ≤ C * (|s - s'| + |t - t'|) ^ 2 := by
  let Y := Icc (0 : Fin 2 → ℝ) (fun _ : Fin 2 => 2 * Real.pi)
  obtain ⟨C, hCn, hC⟩ := exists_integral_norm_sq_sub_fundamentalSol_row_le hp ha hab hbc hcd hd
    (show IsCompact Y from isCompact_Icc) (show Convex ℝ Y from convex_Icc _ _)
  refine ⟨C, hCn, fun s hs s' hs' t ht t' ht' x => ?_⟩
  obtain ⟨ξ, hξ, rfl⟩ := exists_torusProj_lift_in_box x
  simpa only [sub_self, norm_zero, add_zero] using hC s hs s' hs' t ht t' ht' ξ hξ ξ hξ

/-- Row increments in both times and terminal position, measured using the
intrinsic quotient distance of the two-torus. -/
theorem exists_integral_norm_sq_sub_fundamentalSol_row_dist_le
    {L : ℝ → (Torus2 → W) → Torus2 → W} {T a b c d : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → W →L[ℝ] W}
    (hp : IsFundamentalSolOn L T p) (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hd : d ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, ∀ t ∈ Icc c d, ∀ t' ∈ Icc c d,
      ∀ x x' : Torus2, (∫ y, ‖p s y t x - p s' y t' x'‖ ^ 2) ≤
        C * (|s - s'| + |t - t'| + dist x x') ^ 2 := by
  let Y := Icc (fun _ : Fin 2 => -Real.pi) (fun _ : Fin 2 => 3 * Real.pi)
  obtain ⟨C, hCn, hC⟩ := exists_integral_norm_sq_sub_fundamentalSol_row_le hp ha hab hbc hcd hd
    (show IsCompact Y from isCompact_Icc) (show Convex ℝ Y from convex_Icc _ _)
  refine ⟨C, hCn, fun s hs s' hs' t ht t' ht' x x' => ?_⟩
  obtain ⟨ξ, ξ', hξ, hξ', hx, hx', hdist⟩ := exists_torus_lifts_with_norm_sub_eq_dist x x'
  simpa only [hx, hx', hdist] using hC s hs s' hs' t ht t' ht' ξ hξ ξ' hξ'

end YangMillsGlobal.Proofs
