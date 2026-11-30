/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.Curvature2d
public import YangMillsGlobal.YMFlow.TorusCalculus
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.YMFlow.Bracket

/-! # Spatial and time derivatives of smooth connections -/

public section

open Set
open scoped ContDiff

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Spatial slices preserve the differentiability order of a joint lift,
including at a closed time face. -/
theorem contDiff_torus_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Torus2 → E} {I : Set ℝ} {m : ℕ∞ω}
    (hf : ContDiffOn ℝ m (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2))
      (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ m (f t ∘ torusProj) :=
  hf.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht, mem_univ _⟩)

/-- Differentiating spatially costs one order on a closed time slab. -/
theorem contDiffOn_torusPartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Torus2 → E} {a b : ℝ} (hab : a < b) {m : ℕ∞ω}
    (hf : ContDiffOn ℝ (m + 1)
      (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2)) (Icc a b ×ˢ univ))
    (j : Fin 2) :
    ContDiffOn ℝ m
      (fun z : ℝ × (Fin 2 → ℝ) => torusPartial j (f z.1) (torusProj z.2))
      (Icc a b ×ˢ univ) := by
  let D := Icc a b ×ˢ (univ : Set (Fin 2 → ℝ))
  let w : ℝ × (Fin 2 → ℝ) := (0, Pi.single j 1)
  have hu : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hdf : ContDiffOn ℝ m
      (fderivWithin ℝ (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2)) D) D :=
    hf.fderivWithin hu le_rfl
  apply ((ContinuousLinearMap.apply ℝ E w).contDiff.comp_contDiffOn hdf).congr
  rintro ⟨t, y⟩ hty
  have ht : t ∈ Icc a b := hty.1
  have hs := (contDiff_torus_slice hf ht).differentiable (by simp) y
  have hd := (hf.differentiableOn (by simp) (t, y) hty).hasFDerivWithinAt
  have hsp := hd.comp_hasFDerivAt y (hasFDerivAt_prodMk_right (𝕜 := ℝ) t y)
    (Filter.Eventually.of_forall (fun z => show (t, z) ∈ D from ⟨ht, mem_univ z⟩))
  change HasFDerivAt (f t ∘ torusProj) _ y at hsp
  rw [torusPartial_torusProj hs, hsp.fderiv]
  rfl

/-- Joint curvature smoothness follows from the actual connection smoothness. -/
theorem contDiffOn_curvature (S : YMHSetting n 𝔤 V) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {m : ℕ∞ω}
    (hB : ContDiffOn ℝ (m + 1)
      (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ m
      (fun z : ℝ × (Fin 2 → ℝ) => curvature S (B z.1) (torusProj z.2) 0 1)
      (Icc a b ×ˢ univ) := by
  let p (j : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  have hcomp (j : Fin 2) : ContDiffOn ℝ (m + 1)
      (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2) j) (Icc a b ×ˢ univ) :=
    (p j).contDiff.comp_contDiffOn hB
  exact ((contDiffOn_torusPartial (f := fun s y => B s y 1) hab (hcomp 1) 0).sub
    (contDiffOn_torusPartial (f := fun s y => B s y 0) hab (hcomp 0) 1)).add
    ((S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn
      ((hcomp 0).of_le (by simp))).clm_apply ((hcomp 1).of_le (by simp)))

private theorem contDiff_torusPartial_of_succ {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Torus2 → E} {m : ℕ∞ω}
    (hu : ContDiff ℝ (m + 1) (u ∘ torusProj)) (j : Fin 2) :
    ContDiff ℝ m (torusPartial j u ∘ torusProj) := by
  have heq : torusPartial j u ∘ torusProj =
      fun y => fderiv ℝ (u ∘ torusProj) y (Pi.single j 1) :=
    funext fun y => torusPartial_torusProj (hu.differentiable (by simp) y) j
  rw [heq]
  have hfd : ContDiff ℝ m (fderiv ℝ (u ∘ torusProj)) :=
    contDiff_iff_contDiffAt.mpr fun _ => hu.contDiffAt.fderiv_right_succ
  exact (ContinuousLinearMap.apply ℝ E (Pi.single j 1)).contDiff.comp hfd

/-- The commutator of two covariant derivatives is the curvature action. -/
theorem covD_commutator (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} {u : Torus2 → 𝔤}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj))
    (i j : Fin 2) (x : Torus2) :
    covD S.bracket A i (covD S.bracket A j u) x -
      covD S.bracket A j (covD S.bracket A i u) x = S.bracket (curvature S A x i j) (u x) :=
  covD_commutator_eq_bracket_curvature S A
    (fun k => ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) k).contDiff.comp hA)
      |>.differentiable (by simp)) u hu i j x

private theorem hasDerivAt_time_slice {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × (Fin 2 → ℝ) → E} {t : ℝ} {y : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (t, y)) :
    HasDerivAt (fun s => f (s, y)) (fderiv ℝ f (t, y) (1, 0)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))

/-- Joint smoothness interchanges time differentiation and spatial partials
at an interior time. -/
theorem hasDerivAt_torusPartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} {u : ℝ → Torus2 → E} {t : ℝ} (ht : t ∈ interior I)
    (hu : ContDiffOn ℝ 2
      (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2)) (I ×ˢ univ))
    {v : Torus2 → E} (hv : ∀ x, HasDerivAt (fun s => u s x) (v x) t)
    (x : Torus2) (j : Fin 2) :
    HasDerivAt (fun s => torusPartial j (u s) x) (torusPartial j v x) t := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let f : ℝ × (Fin 2 → ℝ) → E := fun z => u z.1 (torusProj z.2)
  let e : ℝ × (Fin 2 → ℝ) := (1, 0)
  let w : ℝ × (Fin 2 → ℝ) := (0, Pi.single j 1)
  have hf (s : ℝ) (hs : s ∈ interior I) (z : Fin 2 → ℝ) : ContDiffAt ℝ 2 f (s, z) := by
    apply (hu.mono (prod_mono interior_subset (Subset.rfl))).contDiffAt
    exact (isOpen_interior.prod isOpen_univ).mem_nhds ⟨hs, mem_univ z⟩
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) (t, y) :=
    ((hf t ht y).fderiv_right_succ (n := 1)).differentiableAt (by simp)
  have htime : HasDerivAt (fun s => fderiv ℝ f (s, y) w)
      (fderiv ℝ (fderiv ℝ f) (t, y) e w) t :=
    (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_time_slice hdf)
  have hspace : HasFDerivAt (fun z => fderiv ℝ f (t, z) e)
      (((ContinuousLinearMap.apply ℝ E e).comp (fderiv ℝ (fderiv ℝ f) (t, y))).comp
        (ContinuousLinearMap.inr ℝ ℝ (Fin 2 → ℝ))) y :=
    (ContinuousLinearMap.apply ℝ E e).hasFDerivAt.comp y
      (hdf.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) t y))
  have heq (z : Fin 2 → ℝ) : (v ∘ torusProj) z = fderiv ℝ f (t, z) e :=
    (hv (torusProj z)).unique
      (hasDerivAt_time_slice ((hf t ht z).differentiableAt (by simp)))
  have hdx : torusPartial j v (torusProj y) = fderiv ℝ (fderiv ℝ f) (t, y) w e := by
    have hdiff : DifferentiableAt ℝ (v ∘ torusProj) y := by
      rw [funext heq]
      exact hspace.differentiableAt
    rw [torusPartial_torusProj hdiff, funext heq, hspace.fderiv]
    rfl
  rw [hdx, (hf t ht y).isSymmSndFDerivAt (by simp) |>.eq w e]
  apply htime.congr_of_eventuallyEq
  filter_upwards [isOpen_interior.mem_nhds ht] with s hs
  have hdiff : DifferentiableAt ℝ f (s, y) := (hf s hs y).differentiableAt (by simp)
  have hslice := hdiff.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) s y)
  change HasFDerivAt (u s ∘ torusProj) _ y at hslice
  rw [torusPartial_torusProj hslice.differentiableAt, hslice.fderiv]
  rfl

theorem contDiff_curvature (S : YMHSetting n 𝔤 V) {A : Torus2 → OneFormVal 𝔤}
    {m : ℕ∞ω} (hA : ContDiff ℝ (m + 1) (A ∘ torusProj)) (i j : Fin 2) :
    ContDiff ℝ m ((fun x => curvature S A x i j) ∘ torusProj) := by
  have hcomp (k : Fin 2) : ContDiff ℝ (m + 1) ((fun x => A x k) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) k).contDiff.comp hA
  exact ((contDiff_torusPartial_of_succ (hcomp j) i).sub
    (contDiff_torusPartial_of_succ (hcomp i) j)).add
    ((S.bracket.toContinuousBilinearMap.contDiff.comp
      ((hcomp i).of_le (by simp))).clm_apply ((hcomp j).of_le (by simp)))

omit [FiniteDimensional ℝ 𝔤] in
theorem exists_smooth_initial_c1_bound {A : Torus2 → OneFormVal 𝔤}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj)) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ x, ‖A x‖ ≤ K) ∧ ∀ x j, ‖torusPartial j A x‖ ≤ K := by
  have hc := continuous_of_continuous_comp_torusProj hA.continuous
  have hp (j : Fin 2) := continuous_torusPartial (hA.of_le (by simp)) j
  obtain ⟨N, hN⟩ := isCompact_univ.bddAbove_image
    ((hc.norm.add (hp 0).norm).add (hp 1).norm).continuousOn
  refine ⟨max N 0, le_max_right N 0, ?_, ?_⟩
  · intro x
    have hh := (hN ⟨x, mem_univ x, rfl⟩).trans (le_max_left N 0)
    change ‖A x‖ + ‖torusPartial 0 A x‖ + ‖torusPartial 1 A x‖ ≤ max N 0 at hh
    linarith only [hh, norm_nonneg (torusPartial 0 A x), norm_nonneg (torusPartial 1 A x)]
  · intro x j
    have hh := (hN ⟨x, mem_univ x, rfl⟩).trans (le_max_left N 0)
    change ‖A x‖ + ‖torusPartial 0 A x‖ + ‖torusPartial 1 A x‖ ≤ max N 0 at hh
    fin_cases j
    · change ‖torusPartial (0 : Fin 2) A x‖ ≤ max N 0
      linarith [norm_nonneg (A x), norm_nonneg (torusPartial 1 A x)]
    · change ‖torusPartial (1 : Fin 2) A x‖ ≤ max N 0
      linarith [norm_nonneg (A x), norm_nonneg (torusPartial 0 A x)]

end YangMillsGlobal

end
