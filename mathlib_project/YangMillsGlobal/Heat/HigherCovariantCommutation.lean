/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.CurvatureGradientLocalization

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.Prelim.GeometricIdentities

/-! # Covariant product rules and the forced heat commutator -/

public section

namespace YangMillsGlobal

open Set
open scoped ContDiff

variable {𝔨 E V : Type*} {n : ℕ}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The contraction of a curvature row with a representation-valued row,
with the coefficient used in the covariant heat operator. -/
@[expose] def curvatureContraction (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (F : Fin 2 → 𝔨)
    (u : Fin 2 → E) : E :=
  (2 : ℝ) • ∑ l : Fin 2, act (F l) (u l)

namespace Proofs

private noncomputable abbrev commutationLift {W : Type*} (u : ℝ → Torus2 → W)
    (p : ℝ × (Fin 2 → ℝ)) : W := u p.1 (torusProj p.2)

omit [FiniteDimensional ℝ 𝔨] [FiniteDimensional ℝ E] in
theorem covD_add_of_differentiable (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨)
    {u v : Torus2 → E} (hu : Differentiable ℝ (u ∘ torusProj))
    (hv : Differentiable ℝ (v ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    covD act A j (fun z => u z + v z) x = covD act A j u x + covD act A j v x := by
  change covD act A j (u + v) x = _
  unfold covD
  rw [torusPartial_add_lift hu hv, Pi.add_apply, map_add]
  abel

omit [FiniteDimensional ℝ 𝔨] [FiniteDimensional ℝ E] in
private theorem covD_smul_of_differentiable (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔨) {u : Torus2 → E}
    (hu : Differentiable ℝ (u ∘ torusProj)) (c : ℝ) (j : Fin 2) (x : Torus2) :
    covD act A j (fun z => c • u z) x = c • covD act A j u x := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have h := (hu ξ).hasFDerivAt.const_smul c
  change HasFDerivAt ((fun z => c • u z) ∘ torusProj) _ ξ at h
  unfold covD
  rw [torusPartial_torusProj h.differentiableAt, h.fderiv,
    torusPartial_torusProj (hu ξ), map_smul, smul_add]
  rfl

/-- The differential of a curvature contraction is the sum of its two
covariant Leibniz terms. The coefficient may already be differentiated. -/
theorem covD_curvatureContraction
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (A : Torus2 → OneFormVal 𝔨) {F : Fin 2 → Torus2 → 𝔨} {u : Fin 2 → Torus2 → E}
    (hF : ∀ l, Differentiable ℝ (F l ∘ torusProj))
    (hu : ∀ l, Differentiable ℝ (u l ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    covD act A j (fun z => curvatureContraction act (fun l => F l z) (fun l => u l z)) x =
      curvatureContraction act (fun l => F l x) (fun l => covD act A j (u l) x) +
      curvatureContraction act (fun l => covD S.bracket A j (F l) x) (fun l => u l x) := by
  let v (l : Fin 2) (z : Torus2) := act (F l z) (u l z)
  have hv (l : Fin 2) : Differentiable ℝ (v l ∘ torusProj) :=
    (act.toContinuousBilinearMap.differentiable.comp (hF l)).clm_apply (hu l)
  have hsum : Differentiable ℝ ((fun z => v 0 z + v 1 z) ∘ torusProj) :=
    (hv 0).add (hv 1)
  simp only [curvatureContraction, Fin.sum_univ_two]
  change covD act A j (fun z => (2 : ℝ) • (v 0 z + v 1 z)) x = _
  rw [covD_smul_of_differentiable act A hsum,
    covD_add_of_differentiable act A (hv 0) (hv 1)]
  dsimp only [v]
  rw [covD_act_apply S act hact A (hF 0) (hu 0),
    covD_act_apply S act hact A (hF 1) (hu 1)]
  simp only [smul_add]
  abel

theorem contDiff_curvatureContraction
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {m : ℕ∞ω}
    {F : Fin 2 → Torus2 → 𝔨} {u : Fin 2 → Torus2 → E}
    (hF : ∀ l, ContDiff ℝ m (F l ∘ torusProj))
    (hu : ∀ l, ContDiff ℝ m (u l ∘ torusProj)) :
    ContDiff ℝ m ((fun z => curvatureContraction act (fun l => F l z) (fun l => u l z)) ∘
      torusProj) := by
  have h (l : Fin 2) : ContDiff ℝ m ((fun z => act (F l z) (u l z)) ∘ torusProj) :=
    (act.toContinuousBilinearMap.contDiff.comp (hF l)).clm_apply (hu l)
  simpa only [curvatureContraction, Fin.sum_univ_two, Function.comp_def] using
    ((h 0).add (h 1)).const_smul (2 : ℝ)

theorem contDiffOn_covD_torusLift (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {a b : ℝ}
    (hab : a < b) {m : ℕ∞ω} {B : ℝ → Torus2 → OneFormVal 𝔨} {u : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ m (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hu : ContDiffOn ℝ (m + 1) (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ m (fun p : ℝ × (Fin 2 → ℝ) => covD act (B p.1) j (u p.1) (torusProj p.2))
      (Icc a b ×ˢ univ) := by
  have hBj := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔨) j).contDiff.comp_contDiffOn hB
  exact (contDiffOn_torusPartial_lift hab hu j).add
    ((act.toContinuousBilinearMap.contDiff.comp_contDiffOn hBj).clm_apply (hu.of_le (by simp)))

theorem contDiffOn_curvature_torusLift
    (S : YMHSetting n 𝔨 V) {a b : ℝ} (hab : a < b) {m : ℕ∞ω}
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (m + 1) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (i j : Fin 2) :
    ContDiffOn ℝ m (fun p : ℝ × (Fin 2 → ℝ) => curvature S (B p.1) (torusProj p.2) i j)
      (Icc a b ×ˢ univ) := by
  have hBi (i : Fin 2) :
      ContDiffOn ℝ (m + 1) (commutationLift (fun r y => B r y i)) (Icc a b ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔨) i).contDiff.comp_contDiffOn hB
  have hp (i j : Fin 2) :=
    contDiffOn_torusPartial_lift (f := fun r y => B r y j) hab (hBi j) i
  exact ((hp i j).sub (hp j i)).add
    ((S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn
      ((hBi i).of_le (by simp))).clm_apply ((hBi j).of_le (by simp)))

/-- Pointwise forced heat commutation on a forward Yang–Mills connection.
The divergence terms cancel, including for a chosen coordinate of a tensor. -/
theorem hasDerivAt_covD_forced_heat_of_isYMFlowOn
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {a b t T : ℝ} (ha : 0 < a) (hb : b ≤ T) (ht : t ∈ Ioo a b)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → E}
    (hu : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2)) (Icc a b ×ˢ univ))
    (hut : ContDiff ℝ 3 (u t ∘ torusProj))
    {F : Torus2 → E} (hF : Differentiable ℝ (F ∘ torusProj))
    (hdu : ∀ x, HasDerivAt (fun r => u r x) (covLap act (B t) (u t) x + F x) t)
    (j : Fin 2) (x : Torus2) :
    HasDerivAt (fun r => covD act (B r) j (u r) x)
      (covLap act (B t) (covD act (B t) j (u t)) x + covD act (B t) j F x +
        curvatureContraction act (fun l => curvature S (B t) x j l)
          (fun l => covD act (B t) l (u t) x)) t := by
  have ht' : t ∈ interior (Icc a b) := by rwa [interior_Icc]
  have hbt : t ∈ interior (Ioc (0 : ℝ) T) := by
    rw [interior_Ioc]
    exact ⟨ha.trans ht.1, ht.2.trans_le hb⟩
  have hBslice : ContDiff ℝ 2 (B t ∘ torusProj) :=
    contDiff_torusLift_slice (hB.1.of_le (by simp)) ⟨ha.trans ht.1, ht.2.le.trans hb⟩
  have hAt (i : Fin 2) : ContDiff ℝ 2 ((fun y => B t y i) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔨) i).contDiff.comp hBslice
  have hLap : ContDiff ℝ 1 (covLap act (B t) (u t) ∘ torusProj) :=
    contDiff_covLap_comp_torusProj act (m := 1) hBslice hut
  have h := hasDerivAt_covD_heat_commutator S act hact ht' hu hdu hAt hut j x (hB.2 t hbt x)
  rw [covD_add_of_differentiable act (B t) (hLap.differentiable (by simp)) hF,
    add_sub_cancel_left] at h
  simpa only [curvatureContraction, PiLp.neg_apply, map_neg, LinearMap.neg_apply,
    add_assoc, neg_add_cancel, add_zero] using h

end Proofs
end YangMillsGlobal
