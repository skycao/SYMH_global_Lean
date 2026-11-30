/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.Heat.CovLapCurv
public import YangMillsGlobal.YMFlow.TorusCalculus

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! # Positive-time parabolic evolution on the torus

The covariant Laplacian has a flat leading part and smooth drift and
potential on a smooth slab. The drift admits a divergence form for the
convolution in the mild equation.
-/

public section

open Set
open scoped BigOperators ContDiff

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem torusPartial_clm_apply_of_contDiff
    {b : Torus2 → E →L[ℝ] E} {u : Torus2 → E}
    (hb : ContDiff ℝ 1 (b ∘ torusProj)) (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => b y (u y)) x =
      (torusPartial j b x) (u x) + b x (torusPartial j u x) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hbd := hb.differentiable (by simp) y
  have hud := hu.differentiable (by simp) y
  have h := hbd.hasFDerivAt.clm_apply hud.hasFDerivAt
  change HasFDerivAt ((fun z => b z (u z)) ∘ torusProj) _ y at h
  rw [torusPartial_torusProj h.differentiableAt, h.fderiv,
    torusPartial_torusProj hbd, torusPartial_torusProj hud]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, Function.comp_apply]
  abel

/-- Rewrite the first-order terms of a parabolic operator in divergence form. -/
theorem sum_clm_torusPartial_eq_sum_divergence
    {b : Fin 2 → Torus2 → E →L[ℝ] E} {u : Torus2 → E}
    (hb : ∀ j, ContDiff ℝ 1 (b j ∘ torusProj))
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (x : Torus2) :
    (∑ j, b j x (torusPartial j u x)) =
      ∑ j, (torusPartial j (fun y => b j y (u y)) x - (torusPartial j (b j) x) (u x)) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [torusPartial_clm_apply_of_contDiff (hb j) hu j x, add_sub_cancel_left]

/-- A time slice of a smooth lift is spatially smooth, including at the endpoints. -/
theorem contDiff_torusLift_slice {f : ℝ → Torus2 → E} {I : Set ℝ} {m : ℕ∞ω}
    (hf : ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) => f q.1 (torusProj q.2))
      (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ m (f t ∘ torusProj) :=
  hf.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht, mem_univ _⟩)

/-- A continuous lift descends to the product of the time set and the torus. -/
theorem continuous_torusLift_slab {F : Type*} [TopologicalSpace F]
    {f : ℝ → Torus2 → F} {I : Set ℝ}
    (hf : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => f q.1 (torusProj q.2)) (I ×ˢ univ)) :
    Continuous (fun q : I × Torus2 => f q.1 q.2) := by
  apply (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
  exact hf.comp_continuous (continuous_subtype_val.prodMap continuous_id)
    (fun q => ⟨q.1.property, mem_univ _⟩)

omit [NormedSpace ℝ E] in
/-- A continuous lifted field is uniformly bounded on a compact time slab. -/
theorem exists_bound_torusLift_slab {f : ℝ → Torus2 → E} {a b : ℝ}
    (hf : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => f q.1 (torusProj q.2))
      (Icc a b ×ˢ univ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ∀ x, ‖f t x‖ ≤ M := by
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_torusLift_slab hf).continuousOn
  exact ⟨max M 0, le_max_right _ _, fun t ht x =>
    (hM (⟨t, ht⟩, x) (mem_univ _)).trans (le_max_left _ _)⟩

private theorem contDiff_torusPartial_comp_torusProj
    {f : Torus2 → E} {m : ℕ∞ω} (hf : ContDiff ℝ (m + 1) (f ∘ torusProj)) (j : Fin 2) :
    ContDiff ℝ m (torusPartial j f ∘ torusProj) := by
  have h := (ContinuousLinearMap.apply ℝ E (Pi.single j 1)).contDiff.comp
    (hf.fderiv_right (m := m) le_rfl)
  rw [show torusPartial j f ∘ torusProj =
      (ContinuousLinearMap.apply ℝ E (Pi.single j 1)) ∘ fderiv ℝ (f ∘ torusProj) from
    funext fun y => torusPartial_torusProj (hf.differentiable (by simp) y) j]
  exact h

/-- A spatial derivative of a lifted coefficient costs one order on the closed slab. -/
theorem contDiffOn_torusPartial_lift {f : ℝ → Torus2 → E} {a b : ℝ} (hab : a < b)
    {m : ℕ∞ω}
    (hf : ContDiffOn ℝ (m + 1) (fun q : ℝ × (Fin 2 → ℝ) => f q.1 (torusProj q.2))
      (Icc a b ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) => torusPartial j (f q.1) (torusProj q.2))
      (Icc a b ×ˢ univ) := by
  let lift (q : ℝ × (Fin 2 → ℝ)) := f q.1 (torusProj q.2)
  let D := Icc a b ×ˢ (univ : Set (Fin 2 → ℝ))
  let w : ℝ × (Fin 2 → ℝ) := (0, Pi.single j 1)
  have hu : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hdf : ContDiffOn ℝ m (fderivWithin ℝ lift D) D := hf.fderivWithin hu le_rfl
  apply ((ContinuousLinearMap.apply ℝ E w).contDiff.comp_contDiffOn hdf).congr
  rintro ⟨t, y⟩ hty
  have ht : t ∈ Icc a b := hty.1
  have hs := (contDiff_torusLift_slice hf ht).differentiable (by simp) y
  have hd := (hf.differentiableOn (by simp) (t, y) hty).hasFDerivWithinAt
  have hsp := hd.comp_hasFDerivAt y (hasFDerivAt_prodMk_right (𝕜 := ℝ) t y)
    (Filter.Eventually.of_forall (fun z => show (t, z) ∈ D from ⟨ht, mem_univ z⟩))
  change HasFDerivAt (f t ∘ torusProj) _ y at hsp
  rw [torusPartial_torusProj hs, hsp.fderiv]
  rfl

section CovariantCoefficients

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]

/-- Drift of the flat-coordinate expansion of the covariant Laplacian. -/
@[expose] noncomputable def covLapFirstOrder (act : 𝔤 →L[ℝ] E →L[ℝ] E)
    (A : Torus2 → OneFormVal 𝔤) (j : Fin 2) (x : Torus2) : E →L[ℝ] E :=
  (2 : ℝ) • act (A x j)

/-- Zeroth-order part of the flat-coordinate expansion of the covariant Laplacian. -/
@[expose] noncomputable def covLapZerothOrder (act : 𝔤 →L[ℝ] E →L[ℝ] E)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2) : E →L[ℝ] E :=
  ∑ j : Fin 2, (act (torusPartial j (fun y => A y j) x) +
    (act (A x j)).comp (act (A x j)))

private theorem torusPartial_apply_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {u : Torus2 → E} (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => L (u y)) x = L (torusPartial j u x) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hud := hu.differentiable (by simp) y
  have h := L.hasFDerivAt.comp y hud.hasFDerivAt
  change HasFDerivAt ((fun z => L (u z)) ∘ torusProj) _ y at h
  rw [torusPartial_torusProj h.differentiableAt, torusPartial_torusProj hud, h.fderiv]
  rfl

private theorem torusPartial_add_of_contDiff {u v : Torus2 → E}
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (hv : ContDiff ℝ 1 (v ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => u y + v y) x = torusPartial j u x + torusPartial j v x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hud := hu.differentiable (by simp) y
  have hvd := hv.differentiable (by simp) y
  have h := hud.hasFDerivAt.add hvd.hasFDerivAt
  change HasFDerivAt ((fun z => u z + v z) ∘ torusProj) _ y at h
  rw [torusPartial_torusProj h.differentiableAt, torusPartial_torusProj hud,
    torusPartial_torusProj hvd, h.fderiv]
  rfl

/-- Expand the frozen covariant Laplacian into flat second derivatives and lower-order terms. -/
theorem covLap_eq_sum_torusPartial_add (act : 𝔤 →L[ℝ] E →L[ℝ] E)
    {A : Torus2 → OneFormVal 𝔤} {u : Torus2 → E}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj)) (x : Torus2) :
    covLap ((ContinuousLinearMap.coeLM ℝ).comp act.toLinearMap) A u x =
      (∑ j, (torusPartial j (torusPartial j u) x +
        covLapFirstOrder act A j x (torusPartial j u x))) + covLapZerothOrder act A x (u x) := by
  have h1 : ContDiff ℝ 1 (u ∘ torusProj) := hu.of_le (by simp)
  have hAj (j : Fin 2) : ContDiff ℝ 1 ((fun y => A y j) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp hA
  simp only [covLap, covLapZerothOrder, sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  let C (y : Torus2) := act (A y j)
  have hC : ContDiff ℝ 1 (C ∘ torusProj) := act.contDiff.comp (hAj j)
  have hd : ContDiff ℝ 1 (torusPartial j u ∘ torusProj) :=
    contDiff_torusPartial_comp_torusProj (m := 1) (by simpa only [one_add_one_eq_two] using hu) j
  have hCu : ContDiff ℝ 1 ((fun y => C y (u y)) ∘ torusProj) := hC.clm_apply h1
  change torusPartial j (fun y => torusPartial j u y + C y (u y)) x +
      C x (torusPartial j u x + C x (u x)) = _
  rw [torusPartial_add_of_contDiff hd hCu, torusPartial_clm_apply_of_contDiff hC h1]
  have hC' : torusPartial j C x = act (torusPartial j (fun y => A y j) x) :=
    torusPartial_apply_clm act (hAj j) j x
  simp only [hC', covLapFirstOrder, C, map_add, add_apply, ContinuousLinearMap.comp_apply,
    two_smul]
  abel

/-- Divergence form of the same operator, with the derivative of the drift
absorbed into the potential. -/
theorem covLap_eq_sum_torusPartial_divergence (act : 𝔤 →L[ℝ] E →L[ℝ] E)
    {A : Torus2 → OneFormVal 𝔤} {u : Torus2 → E}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj)) (x : Torus2) :
    covLap ((ContinuousLinearMap.coeLM ℝ).comp act.toLinearMap) A u x =
      (∑ j : Fin 2, torusPartial j (torusPartial j u) x) +
        (∑ j, torusPartial j (fun y => covLapFirstOrder act A j y (u y)) x) +
          (covLapZerothOrder act A x - ∑ j, torusPartial j (covLapFirstOrder act A j) x) (u x) := by
  have hb (j : Fin 2) : ContDiff ℝ 1 (covLapFirstOrder act A j ∘ torusProj) := by
    have hj : ContDiff ℝ 1 ((fun y => A y j) ∘ torusProj) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp hA
    exact (act.contDiff.comp hj).const_smul _
  rw [covLap_eq_sum_torusPartial_add act hA hu, Finset.sum_add_distrib,
    sum_clm_torusPartial_eq_sum_divergence hb (hu.of_le (by simp)), Finset.sum_sub_distrib]
  simp only [sub_apply, sum_apply]
  abel

/-- The drift is as smooth on a slab as the lifted connection. -/
theorem contDiffOn_covLapFirstOrder_lift (act : 𝔤 →L[ℝ] E →L[ℝ] E)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {I : Set ℝ} {m : ℕ∞ω}
    (hB : ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (I ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) =>
      covLapFirstOrder act (B q.1) j (torusProj q.2)) (I ×ˢ univ) := by
  let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  exact ((act.comp proj).contDiff.comp_contDiffOn hB).const_smul _

/-- Smoothness of the potential includes both slab endpoints. -/
theorem contDiffOn_covLapZerothOrder_lift (act : 𝔤 →L[ℝ] E →L[ℝ] E)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {a b : ℝ} (hab : a < b) {m : ℕ∞ω}
    (hB : ContDiffOn ℝ (m + 1) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) =>
      covLapZerothOrder act (B q.1) (torusProj q.2)) (Icc a b ×ˢ univ) := by
  have hterm (j : Fin 2) : ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) =>
      act (torusPartial j (fun y => B q.1 y j) (torusProj q.2)) +
        (act (B q.1 (torusProj q.2) j)).comp (act (B q.1 (torusProj q.2) j)))
      (Icc a b ×ˢ univ) := by
    let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
    have hj : ContDiffOn ℝ (m + 1) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2) j)
        (Icc a b ×ˢ univ) := proj.contDiff.comp_contDiffOn hB
    have hact := act.contDiff.comp_contDiffOn (hj.of_le (by simp : m ≤ m + 1))
    exact (act.contDiff.comp_contDiffOn
      (contDiffOn_torusPartial_lift (f := fun t x => B t x j) hab hj j)).add
      (hact.clm_comp hact)
  simp only [covLapZerothOrder, Fin.sum_univ_two]
  exact (hterm 0).add (hterm 1)

end CovariantCoefficients

section CurvatureCoefficients

variable {n : ℕ} {𝔤 V W : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

private noncomputable def oneFormInsert (i : Fin 2) : W →L[ℝ] OneFormVal W :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => W)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℝ (fun _ : Fin 2 => W) i)

private noncomputable def oneFormMatrix
    (M : Fin 2 → Fin 2 → W →L[ℝ] W) : OneFormVal W →L[ℝ] OneFormVal W :=
  ∑ i, ∑ j, (oneFormInsert i).comp ((M i j).comp
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => W) j))

private theorem oneFormMatrix_apply (M : Fin 2 → Fin 2 → W →L[ℝ] W)
    (v : OneFormVal W) (i : Fin 2) :
    oneFormMatrix M v i = ∑ j, M i j (v j) := by
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => W) i
  change P (oneFormMatrix M v) = _
  have hP (k : Fin 2) (z : W) :
      P (oneFormInsert k z) = (Pi.single k z : Fin 2 → W) i := rfl
  simp only [oneFormMatrix, sum_apply, map_sum, ContinuousLinearMap.comp_apply, hP]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
    rfl
  · intro k _ hki
    exact Pi.single_eq_of_ne (Ne.symm hki) _
  · simp

private theorem contDiffOn_oneFormMatrix {M : ℝ × (Fin 2 → ℝ) → Fin 2 → Fin 2 → W →L[ℝ] W}
    {s : Set (ℝ × (Fin 2 → ℝ))} {m : ℕ∞ω}
    (hM : ∀ i j, ContDiffOn ℝ m (fun q => M q i j) s) :
    ContDiffOn ℝ m (fun q => oneFormMatrix (M q)) s := by
  unfold oneFormMatrix
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro j _
  exact contDiffOn_const.clm_comp ((hM i j).clm_comp contDiffOn_const)

private theorem sum_diagonal_oneForm_apply (L : W →L[ℝ] W)
    (v : OneFormVal W) (i : Fin 2) :
    (∑ j, (if i = j then L else 0) (v j)) = L (v i) := by
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl]
  · intro j _ hji
    rw [ite_eq_right (Ne.symm hji), zero_apply]
  · simp

/-- The drift of the curvature-coupled operator is componentwise covariant drift. -/
noncomputable def covLapCurvFirstOrder (act : 𝔤 →L[ℝ] W →L[ℝ] W)
    (A : Torus2 → OneFormVal 𝔤) (j : Fin 2) (x : Torus2) : OneFormVal W →L[ℝ] OneFormVal W :=
  oneFormMatrix fun i k => if i = k then covLapFirstOrder act A j x else 0

/-- The one-form potential adds twice the curvature action to the componentwise potential. -/
noncomputable def covLapCurvZerothOrder (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →L[ℝ] W →L[ℝ] W) (A : Torus2 → OneFormVal 𝔤) (x : Torus2) :
    OneFormVal W →L[ℝ] OneFormVal W :=
  oneFormMatrix fun i k =>
    (if i = k then covLapZerothOrder act A x else 0) + (2 : ℝ) • act (curvature S A x i k)

omit [FiniteDimensional ℝ 𝔤] in
/-- The curvature-coupled drift acts separately on each one-form component. -/
theorem covLapCurvFirstOrder_apply (act : 𝔤 →L[ℝ] W →L[ℝ] W)
    (A : Torus2 → OneFormVal 𝔤) (j : Fin 2) (x : Torus2) (v : OneFormVal W) (i : Fin 2) :
    covLapCurvFirstOrder act A j x v i = covLapFirstOrder act A j x (v i) := by
  rw [covLapCurvFirstOrder, oneFormMatrix_apply, sum_diagonal_oneForm_apply]

/-- The potential couples the components by twice the curvature action. -/
theorem covLapCurvZerothOrder_apply (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →L[ℝ] W →L[ℝ] W) (A : Torus2 → OneFormVal 𝔤) (x : Torus2)
    (v : OneFormVal W) (i : Fin 2) :
    covLapCurvZerothOrder S act A x v i =
      covLapZerothOrder act A x (v i) + ∑ j, (2 : ℝ) • act (curvature S A x i j) (v j) := by
  simp only [covLapCurvZerothOrder, oneFormMatrix_apply, add_apply, smul_apply,
    Finset.sum_add_distrib, sum_diagonal_oneForm_apply]

/-- The frozen curvature-coupled operator has flat leading part on the one-form space. -/
theorem covLapCurv_eq_sum_torusPartial_add (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →L[ℝ] W →L[ℝ] W) {A : Torus2 → OneFormVal 𝔤} {u : Torus2 → OneFormVal W}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj)) (x : Torus2) :
    covLapCurv S ((ContinuousLinearMap.coeLM ℝ).comp act.toLinearMap) A u x =
      (∑ j, (torusPartial j (torusPartial j u) x +
        covLapCurvFirstOrder act A j x (torusPartial j u x))) +
          covLapCurvZerothOrder S act A x (u x) := by
  apply PiLp.ext
  intro i
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => W) i
  let uᵢ : Torus2 → W := fun y => u y i
  have hᵢ : ContDiff ℝ 2 (uᵢ ∘ torusProj) := P.contDiff.comp hu
  have hp (j : Fin 2) (y : Torus2) : torusPartial j u y i = torusPartial j uᵢ y :=
    (torusPartial_apply_clm P (hu.of_le (by simp)) j y).symm
  have hp₂ (j : Fin 2) : torusPartial j (torusPartial j u) x i =
      torusPartial j (torusPartial j uᵢ) x := by
    have hd : ContDiff ℝ 1 (torusPartial j u ∘ torusProj) :=
      contDiff_torusPartial_comp_torusProj (m := 1) (by simpa only [one_add_one_eq_two] using hu) j
    calc
      _ = torusPartial j (fun y => torusPartial j u y i) x :=
        (torusPartial_apply_clm P hd j x).symm
      _ = _ := by rw [funext (hp j)]
  have hleft :
      P (covLapCurv S ((ContinuousLinearMap.coeLM ℝ).comp act.toLinearMap) A u x) =
        covLap ((ContinuousLinearMap.coeLM ℝ).comp act.toLinearMap) A uᵢ x +
          ∑ j, (2 : ℝ) • act (curvature S A x i j) (u x j) := by
    rw [covLapCurv, map_add, map_smul]
    change covLap ((ContinuousLinearMap.coeLM ℝ).comp act.toLinearMap) A uᵢ x +
      (2 : ℝ) • (∑ j, act (curvature S A x i j) (u x j)) = _
    rw [Finset.smul_sum]
  change P (covLapCurv S ((ContinuousLinearMap.coeLM ℝ).comp act.toLinearMap) A u x) =
    P ((∑ j, (torusPartial j (torusPartial j u) x +
      covLapCurvFirstOrder act A j x (torusPartial j u x))) +
        covLapCurvZerothOrder S act A x (u x))
  rw [hleft, covLap_eq_sum_torusPartial_add act hA hᵢ]
  simp only [map_add, map_sum]
  change _ = (∑ j, (torusPartial j (torusPartial j u) x i +
    covLapCurvFirstOrder act A j x (torusPartial j u x) i)) +
      covLapCurvZerothOrder S act A x (u x) i
  simp only [covLapCurvFirstOrder_apply, covLapCurvZerothOrder_apply, hp, hp₂, uᵢ, add_assoc]

omit [FiniteDimensional ℝ 𝔤] in
/-- The curvature-coupled drift inherits the connection's slab regularity. -/
theorem contDiffOn_covLapCurvFirstOrder_lift (act : 𝔤 →L[ℝ] W →L[ℝ] W)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {I : Set ℝ} {m : ℕ∞ω}
    (hB : ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (I ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) =>
      covLapCurvFirstOrder act (B q.1) j (torusProj q.2)) (I ×ˢ univ) := by
  unfold covLapCurvFirstOrder
  apply contDiffOn_oneFormMatrix
  intro i k
  by_cases hik : i = k
  · simpa only [ite_eq_left hik] using contDiffOn_covLapFirstOrder_lift act hB j
  · simpa only [ite_eq_right hik] using (contDiffOn_const :
      ContDiffOn ℝ m (fun _ : ℝ × (Fin 2 → ℝ) => (0 : W →L[ℝ] W)) (I ×ˢ univ))

/-- The one-form potential is smooth through the closed slab faces. -/
theorem contDiffOn_covLapCurvZerothOrder_lift (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →L[ℝ] W →L[ℝ] W) {B : ℝ → Torus2 → OneFormVal 𝔤}
    {a b : ℝ} (hab : a < b) {m : ℕ∞ω}
    (hB : ContDiffOn ℝ (m + 1) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) =>
      covLapCurvZerothOrder S act (B q.1) (torusProj q.2)) (Icc a b ×ˢ univ) := by
  have hcomponent (i : Fin 2) :
      ContDiffOn ℝ (m + 1) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2) i)
        (Icc a b ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp_contDiffOn hB
  have hcurv (i j : Fin 2) :
      ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) =>
        curvature S (B q.1) (torusProj q.2) i j) (Icc a b ×ˢ univ) := by
    have hi := contDiffOn_torusPartial_lift (f := fun t x => B t x j) hab (hcomponent j) i
    have hj := contDiffOn_torusPartial_lift (f := fun t x => B t x i) hab (hcomponent i) j
    have hbracket := (S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn
      ((hcomponent i).of_le (by simp : m ≤ m + 1))).clm_apply
        ((hcomponent j).of_le (by simp : m ≤ m + 1))
    exact (hi.sub hj).add hbracket
  unfold covLapCurvZerothOrder
  apply contDiffOn_oneFormMatrix
  intro i j
  have hterm : ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) =>
      (2 : ℝ) • act (curvature S (B q.1) (torusProj q.2) i j)) (Icc a b ×ˢ univ) := by
    simpa only [Function.comp_def] using
      (act.contDiff.comp_contDiffOn (hcurv i j)).const_smul (2 : ℝ)
  by_cases hij : i = j
  · simpa only [ite_eq_left hij] using (contDiffOn_covLapZerothOrder_lift act hab hB).add hterm
  · simpa only [ite_eq_right hij, zero_add] using hterm

end CurvatureCoefficients

end YangMillsGlobal
