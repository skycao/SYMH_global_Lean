/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.DeTurck.ParabolicRegularity
public import YangMillsGlobal.YMFlow.TorusCalculus

import YangMillsGlobal.YMFlow.FlatHeat.MildSolution
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Joint regularity of parameterized linear evolution

Smooth dependence in the Banach space of continuous time paths is upgraded to
joint smoothness on the closed spacetime slab. Spatial differentiation commutes
with the bounded time primitive, so each differentiated path has a time
velocity. The slab calculus supplies the endpoint derivatives.
-/

public section

universe u

namespace YangMillsGlobal.TemporalGauge

open Set
open scoped Topology

abbrev GaugePlane := Parabolic.Plane

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {T : ℝ}

omit [CompleteSpace E] in
/-- Spatial partial differentiation of a smooth path-valued field agrees with
spatial differentiation of its joint evaluation, including the time faces. -/
theorem contDiffOn_evalField_spacePartial (hT : 0 < T)
    {u : GaugePlane → C(Icc 0 T, E)} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Parabolic.evalField hT.le u) (Icc 0 T ×ˢ univ))
    (j : Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Parabolic.evalField hT.le (Parabolic.spacePartial j u))
      (Icc 0 T ×ˢ univ) := by
  let slab : Set (ℝ × GaugePlane) := Icc 0 T ×ˢ univ
  let F := Parabolic.evalField hT.le u
  let e : ℝ × GaugePlane := (0, Pi.single j 1)
  have hs : UniqueDiffOn ℝ slab := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (fderivWithin ℝ F slab) slab :=
    hf.fderivWithin hs (by simp)
  have hfield : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => fderivWithin ℝ F slab z e) slab := hfd.clm_apply contDiffOn_const
  apply hfield.congr
  intro z hz
  let L : C(Icc 0 T, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ (projIcc 0 T hT.le z.1)
  have hp : HasFDerivAt (fun y => F (z.1, y)) (L.comp (fderiv ℝ u z.2)) z.2 := by
    simpa only [Function.comp_def, F, Parabolic.evalField, L, ContinuousMap.evalCLM_apply] using
      L.hasFDerivAt.comp z.2 ((hu.differentiable (by simp)) z.2).hasFDerivAt
  have hj : HasFDerivWithinAt F (fderivWithin ℝ F slab z) slab z :=
    (hf.differentiableOn (by simp) z hz).hasFDerivWithinAt
  have hsec : HasFDerivAt (fun y : GaugePlane => (z.1, y))
      (ContinuousLinearMap.inr ℝ ℝ GaugePlane) z.2 := by
    simpa only [ContinuousLinearMap.inr, id_eq] using
      (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  have hx : HasFDerivAt (fun y => F (z.1, y))
      ((fderivWithin ℝ F slab z).comp (ContinuousLinearMap.inr ℝ ℝ GaugePlane)) z.2 := by
    simpa only [Function.comp_def] using hj.comp_hasFDerivAt z.2 hsec
      (Filter.Eventually.of_forall fun y : GaugePlane =>
        (show (z.1, y) ∈ slab from ⟨hz.1, mem_univ _⟩))
  have heq := congrArg (fun D : GaugePlane →L[ℝ] E => D (Pi.single j 1)) (hp.unique hx)
  exact heq

omit [CompleteSpace E] in
/-- A jointly smooth field remains jointly smooth after every path-valued
spatial derivative. -/
theorem regular_of_smooth_evalField (hT : 0 < T)
    {u : GaugePlane → C(Icc 0 T, E)} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Parabolic.evalField hT.le u) (Icc 0 T ×ˢ univ))
    (m : ℕ) : Parabolic.Regular hT.le m u := by
  change ∀ w, ContDiffOn ℝ m (Parabolic.evalField hT.le (Parabolic.spaceWord w u))
    (Icc 0 T ×ˢ univ)
  intro w
  have hword : ContDiffOn ℝ (⊤ : ℕ∞)
      (Parabolic.evalField hT.le (Parabolic.spaceWord w u)) (Icc 0 T ×ˢ univ) := by
    induction w with
    | nil => exact hf
    | cons j w ih =>
      exact contDiffOn_evalField_spacePartial hT (Parabolic.smooth_spaceWord hu w) ih j
  exact hword.of_le (by simp)

/-- A spacetime coefficient viewed as a time path at each spatial point. -/
@[expose] noncomputable def linearCoefficientPath (_hT : 0 ≤ T)
    (A : ℝ × GaugePlane → E →L[ℝ] E) (hA : ContinuousOn A (Icc 0 T ×ˢ univ))
    (x : GaugePlane) : C(Icc 0 T, E →L[ℝ] E) :=
  ⟨fun t => A (t.1, x), hA.comp_continuous (continuous_subtype_val.prodMk continuous_const)
    (fun t => ⟨t.2, mem_univ _⟩)⟩

theorem contDiff_linearCoefficientPath (hT : 0 < T)
    (A : ℝ × GaugePlane → E →L[ℝ] E)
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A (Icc 0 T ×ˢ univ)) :
    ContDiff ℝ (⊤ : ℕ∞) (linearCoefficientPath hT.le A hA.continuousOn) := by
  let L : ULift.{u} GaugePlane ≃L[ℝ] GaugePlane := ContinuousLinearEquiv.ulift
  let Aup : ULift.{u} GaugePlane × ℝ → E →L[ℝ] E := fun z => A (z.2, L z.1)
  have hAup : ContDiffOn ℝ (⊤ : ℕ∞) Aup (univ ×ˢ Icc 0 T) :=
    hA.comp (contDiff_snd.prodMk (L.contDiff.comp contDiff_fst)).contDiffOn
      (fun _ hz => ⟨hz.2, mem_univ _⟩)
  have hc := (contDiff_curryTimeCurve hT Aup hAup).comp L.symm.contDiff
  have heq : (fun x => curryTimeCurve Aup hAup.continuousOn (L.symm x)) =
      linearCoefficientPath hT.le A hA.continuousOn := by
    funext x
    apply ContinuousMap.ext
    intro t
    change A (t.1, L (L.symm x)) = A (t.1, x)
    rw [L.apply_symm_apply]
  simpa only [Function.comp_def, heq] using hc

/-- The path-valued solution with time first in its coefficient field. -/
@[expose] noncomputable def linearODEPathField (hT : 0 ≤ T)
    (A : ℝ × GaugePlane → E →L[ℝ] E) (hA : ContinuousOn A (Icc 0 T ×ˢ univ))
    (x₀ : GaugePlane → E) : GaugePlane → C(Icc 0 T, E) :=
  fun x => linearSolution hT (linearCoefficientPath hT A hA x) (x₀ x)

theorem contDiff_linearODEPathField (hT : 0 < T)
    (A : ℝ × GaugePlane → E →L[ℝ] E)
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A (Icc 0 T ×ˢ univ))
    (x₀ : GaugePlane → E) (hx₀ : ContDiff ℝ (⊤ : ℕ∞) x₀) :
    ContDiff ℝ (⊤ : ℕ∞) (linearODEPathField hT.le A hA.continuousOn x₀) := by
  have hpair := (contDiff_linearCoefficientPath hT A hA).prodMk hx₀
  change ContDiff ℝ (⊤ : ℕ∞) (fun x =>
    linearSolution hT.le (linearCoefficientPath hT.le A hA.continuousOn x) (x₀ x))
  simpa only [Function.comp_def] using
    (contDiff_linearSolution hT.le (E := E) (m := ((⊤ : ℕ∞) : WithTop ℕ∞))).comp hpair

theorem linearODEPathField_initial (hT : 0 ≤ T)
    (A : ℝ × GaugePlane → E →L[ℝ] E) (hA : ContinuousOn A (Icc 0 T ×ˢ univ))
    (x₀ : GaugePlane → E) (x : GaugePlane) :
    linearODEPathField hT A hA x₀ x ⟨0, le_rfl, hT⟩ = x₀ x :=
  linearSolution_initial hT (linearCoefficientPath hT A hA x) (x₀ x)

theorem hasDerivWithinAt_linearODEPathField (hT : 0 ≤ T)
    (A : ℝ × GaugePlane → E →L[ℝ] E) (hA : ContinuousOn A (Icc 0 T ×ˢ univ))
    (x₀ : GaugePlane → E) (x : GaugePlane) (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => Parabolic.evalField hT (linearODEPathField hT A hA x₀) (s, x))
      (A (t, x) (Parabolic.evalField hT (linearODEPathField hT A hA x₀) (t, x))) (Icc 0 T) t := by
  have hd := hasDerivWithinAt_linearSolution hT (linearCoefficientPath hT A hA x) (x₀ x) t ht
  change HasDerivWithinAt
    (fun s => linearSolution hT (linearCoefficientPath hT A hA x) (x₀ x) (projIcc 0 T hT s))
    (A (t, x) (linearSolution hT (linearCoefficientPath hT A hA x) (x₀ x) ⟨t, ht⟩))
    (Icc 0 T) t at hd
  simpa only [Parabolic.evalField, linearODEPathField, projIcc_of_mem hT ht] using hd

/-- Smoothness of the coefficient and initial field gives full joint smoothness
of the linear evolution on the closed spacetime slab. -/
theorem contDiffOn_linearODEPathField (hT : 0 < T)
    (A : ℝ × GaugePlane → E →L[ℝ] E)
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A (Icc 0 T ×ˢ univ))
    (x₀ : GaugePlane → E) (hx₀ : ContDiff ℝ (⊤ : ℕ∞) x₀) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (Parabolic.evalField hT.le (linearODEPathField hT.le A hA.continuousOn x₀))
      (Icc 0 T ×ˢ univ) := by
  let Ap := linearCoefficientPath hT.le A hA.continuousOn
  let u := linearODEPathField hT.le A hA.continuousOn x₀
  let v := fun x => curveApply (Ap x) (u x)
  have hAp : ContDiff ℝ (⊤ : ℕ∞) Ap := contDiff_linearCoefficientPath hT A hA
  have hu : ContDiff ℝ (⊤ : ℕ∞) u := contDiff_linearODEPathField hT A hA x₀ hx₀
  have hv : ContDiff ℝ (⊤ : ℕ∞) v := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun x => curveApply (Ap x) (u x))
    simpa only [Function.comp_def] using
      (((curveApply (a := 0) (b := T) (E := E)).contDiff.comp hAp).clm_apply hu)
  have hApJoint : ContDiffOn ℝ (⊤ : ℕ∞) (Parabolic.evalField hT.le Ap) (Icc 0 T ×ˢ univ) := by
    apply hA.congr
    intro z hz
    simp only [Parabolic.evalField, Ap, linearCoefficientPath, ContinuousMap.coe_mk,
      projIcc_of_mem hT.le hz.1]
  have hApReg (m : ℕ) : Parabolic.Regular hT.le m Ap :=
    regular_of_smooth_evalField hT hAp hApJoint m
  have hvelocity : Parabolic.HasVelocity hT.le u v := by
    apply Parabolic.hasVelocity_of_hasDerivAt hT.le hu
    intro x t ht
    have hd := (hasDerivWithinAt_linearODEPathField hT.le A hA.continuousOn x₀ x t
      (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    simpa only [u, v, Parabolic.evalField, Ap, linearCoefficientPath,
      ContinuousMap.coe_mk, curveApply_apply,
      projIcc_of_mem hT.le (Ioo_subset_Icc_self ht)] using hd
  have hreg : ∀ m : ℕ, Parabolic.Regular hT.le m u := by
    intro m
    induction m with
    | zero => exact Parabolic.regular_zero hT.le hu
    | succ m ih =>
      have hvr : Parabolic.Regular hT.le m v :=
        (hApReg m).bilinear ih hAp hu (ContinuousLinearMap.apply ℝ E).flip curveApply
          (fun _ _ _ => rfl)
      exact Parabolic.regular_succ_of_velocity hT hu hv hvelocity m ih hvr
  rw [contDiffOn_infty]
  exact fun m => (hreg m).contDiffOn

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem continuousOn_torusTimeSlice (f : ℝ → Torus2 → E)
    (hf : ContinuousOn (fun z : ℝ × GaugePlane => f z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ)) (x : Torus2) : ContinuousOn (fun t => f t x) (Icc 0 T) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  exact hf.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun t ht => ⟨ht, mem_univ y⟩)

/-- The actual coefficient curve at a torus point; no spatial representative is
chosen in its values. -/
@[expose] noncomputable def torusCoefficientPath (_hT : 0 ≤ T)
    (A : ℝ → Torus2 → E →L[ℝ] E)
    (hA : ContinuousOn (fun z : ℝ × GaugePlane => A z.1 (torusProj z.2)) (Icc 0 T ×ˢ univ))
    (x : Torus2) : C(Icc 0 T, E →L[ℝ] E) :=
  ⟨fun t => A t.1 x, (continuousOn_torusTimeSlice A hA x).domRestrict⟩

/-- Canonical pointwise linear evolution, defined directly on the torus. -/
@[expose] noncomputable def torusLinearSolution (hT : 0 ≤ T)
    (A : ℝ → Torus2 → E →L[ℝ] E)
    (hA : ContinuousOn (fun z : ℝ × GaugePlane => A z.1 (torusProj z.2)) (Icc 0 T ×ˢ univ))
    (x₀ : Torus2 → E) (t : ℝ) (x : Torus2) : E :=
  extendCurve hT (linearSolution hT (torusCoefficientPath hT A hA x) (x₀ x)) t

theorem torusLinearSolution_initial (hT : 0 ≤ T)
    (A : ℝ → Torus2 → E →L[ℝ] E)
    (hA : ContinuousOn (fun z : ℝ × GaugePlane => A z.1 (torusProj z.2)) (Icc 0 T ×ˢ univ))
    (x₀ : Torus2 → E) (x : Torus2) : torusLinearSolution hT A hA x₀ 0 x = x₀ x := by
  rw [torusLinearSolution, extendCurve_of_mem hT _ ⟨le_rfl, hT⟩]
  exact linearSolution_initial hT _ _

theorem hasDerivWithinAt_torusLinearSolution (hT : 0 ≤ T)
    (A : ℝ → Torus2 → E →L[ℝ] E)
    (hA : ContinuousOn (fun z : ℝ × GaugePlane => A z.1 (torusProj z.2)) (Icc 0 T ×ˢ univ))
    (x₀ : Torus2 → E) (x : Torus2) (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => torusLinearSolution hT A hA x₀ s x)
      (A t x (torusLinearSolution hT A hA x₀ t x)) (Icc 0 T) t := by
  have hd := hasDerivWithinAt_linearSolution hT (torusCoefficientPath hT A hA x) (x₀ x) t ht
  have hval : torusCoefficientPath hT A hA x ⟨t, ht⟩ = A t x := rfl
  simpa only [torusLinearSolution, extendCurve_of_mem hT _ ht, hval] using hd

theorem contDiffOn_torusLinearSolution (hT : 0 < T)
    (A : ℝ → Torus2 → E →L[ℝ] E)
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × GaugePlane => A z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ)) (x₀ : Torus2 → E) (hx₀ : ContDiff ℝ (⊤ : ℕ∞) (x₀ ∘ torusProj)) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × GaugePlane => torusLinearSolution hT.le A hA.continuousOn x₀ z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ) := by
  have heq : (fun z : ℝ × GaugePlane =>
      torusLinearSolution hT.le A hA.continuousOn x₀ z.1 (torusProj z.2)) =
      Parabolic.evalField hT.le (linearODEPathField hT.le
        (fun z : ℝ × GaugePlane => A z.1 (torusProj z.2)) hA.continuousOn (x₀ ∘ torusProj)) := by
    funext z
    rfl
  rw [heq]
  exact contDiffOn_linearODEPathField hT _ hA _ hx₀

/-- Homogenization of an affine linear equation using a final scalar coordinate. -/
@[expose] noncomputable def affineCoefficient (A : E →L[ℝ] E) (f : E) :
    (E × ℝ) →L[ℝ] (E × ℝ) :=
  (ContinuousLinearMap.inl ℝ E ℝ).comp
    (A.comp (ContinuousLinearMap.fst ℝ E ℝ) +
      (ContinuousLinearMap.toSpanSingleton ℝ f).comp (ContinuousLinearMap.snd ℝ E ℝ))

omit [CompleteSpace E] in
theorem continuousOn_affineCoefficient {X : Type*} [TopologicalSpace X] {s : Set X}
    {A : X → E →L[ℝ] E} {f : X → E} (hA : ContinuousOn A s) (hf : ContinuousOn f s) :
    ContinuousOn (fun z => affineCoefficient (A z) (f z)) s := by
  have hspan : ContinuousOn (fun z => ContinuousLinearMap.toSpanSingleton ℝ (f z)) s :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ E).continuous.comp_continuousOn hf
  exact continuousOn_const.clm_comp
    ((hA.clm_comp continuousOn_const).add (hspan.clm_comp continuousOn_const))

omit [CompleteSpace E] in
theorem contDiffOn_affineCoefficient {A : ℝ × GaugePlane → E →L[ℝ] E} {f : ℝ × GaugePlane → E}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A (Icc 0 T ×ˢ univ))
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Icc 0 T ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => affineCoefficient (A z) (f z)) (Icc 0 T ×ˢ univ) := by
  have hspan : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => ContinuousLinearMap.toSpanSingleton ℝ (f z)) (Icc 0 T ×ˢ univ) :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ E).contDiff.comp_contDiffOn hf
  exact contDiffOn_const.clm_comp
    ((hA.clm_comp contDiffOn_const).add (hspan.clm_comp contDiffOn_const))

/-- Canonical forced evolution on the torus. -/
@[expose] noncomputable def torusForcedSolution (hT : 0 ≤ T)
    (A : ℝ → Torus2 → E →L[ℝ] E)
    (hA : ContinuousOn (fun z : ℝ × GaugePlane => A z.1 (torusProj z.2)) (Icc 0 T ×ˢ univ))
    (f : ℝ → Torus2 → E)
    (hf : ContinuousOn (fun z : ℝ × GaugePlane => f z.1 (torusProj z.2)) (Icc 0 T ×ˢ univ))
    (x₀ : Torus2 → E) (t : ℝ) (x : Torus2) : E :=
  (torusLinearSolution hT (fun t x => affineCoefficient (A t x) (f t x))
    (continuousOn_affineCoefficient hA hf) (fun x => (x₀ x, 1)) t x).1

theorem torusForcedSolution_initial (hT : 0 ≤ T)
    (A : ℝ → Torus2 → E →L[ℝ] E)
    (hA : ContinuousOn (fun z : ℝ × GaugePlane => A z.1 (torusProj z.2)) (Icc 0 T ×ˢ univ))
    (f : ℝ → Torus2 → E)
    (hf : ContinuousOn (fun z : ℝ × GaugePlane => f z.1 (torusProj z.2)) (Icc 0 T ×ˢ univ))
    (x₀ : Torus2 → E) (x : Torus2) : torusForcedSolution hT A hA f hf x₀ 0 x = x₀ x :=
  congrArg Prod.fst (torusLinearSolution_initial hT _ (continuousOn_affineCoefficient hA hf)
    (fun x => (x₀ x, 1)) x)

theorem hasDerivWithinAt_torusForcedSolution (hT : 0 ≤ T)
    (A : ℝ → Torus2 → E →L[ℝ] E)
    (hA : ContinuousOn (fun z : ℝ × GaugePlane => A z.1 (torusProj z.2)) (Icc 0 T ×ˢ univ))
    (f : ℝ → Torus2 → E)
    (hf : ContinuousOn (fun z : ℝ × GaugePlane => f z.1 (torusProj z.2)) (Icc 0 T ×ˢ univ))
    (x₀ : Torus2 → E) (x : Torus2) (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => torusForcedSolution hT A hA f hf x₀ s x)
      (A t x (torusForcedSolution hT A hA f hf x₀ t x) + f t x) (Icc 0 T) t := by
  let z := torusLinearSolution hT (fun t x => affineCoefficient (A t x) (f t x))
    (continuousOn_affineCoefficient hA hf) (fun x => (x₀ x, 1))
  have hz (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivWithinAt (fun r => z r x)
      (affineCoefficient (A s x) (f s x) (z s x)) (Icc 0 T) s :=
    hasDerivWithinAt_torusLinearSolution hT _ _ _ x s hs
  have hsnd (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt (fun r => (z r x).2) 0 (Icc 0 T) s := by
    simpa [affineCoefficient, Function.comp_def] using
      (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hz s hs)
  have hsndEq : ∀ s ∈ Icc 0 T, (z s x).2 = 1 := by
    apply linearODE_Icc_unique (fun _ => (0 : ℝ →L[ℝ] ℝ)) continuousOn_const
      (fun s => (z s x).2) (fun _ => 1) (by simpa using hsnd)
      (by simpa using fun s (_ : s ∈ Icc 0 T) => hasDerivWithinAt_const s (Icc 0 T) (1 : ℝ))
    exact congrArg Prod.snd (torusLinearSolution_initial hT _ _ (fun x => (x₀ x, 1)) x)
  change HasDerivWithinAt (fun s => (z s x).1) (A t x (z t x).1 + f t x) (Icc 0 T) t
  simpa [affineCoefficient, Function.comp_def, hsndEq t ht] using
    (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)

theorem contDiffOn_torusForcedSolution (hT : 0 < T)
    (A : ℝ → Torus2 → E →L[ℝ] E)
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × GaugePlane => A z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ)) (f : ℝ → Torus2 → E)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × GaugePlane => f z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ)) (x₀ : Torus2 → E) (hx₀ : ContDiff ℝ (⊤ : ℕ∞) (x₀ ∘ torusProj)) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × GaugePlane =>
        torusForcedSolution hT.le A hA.continuousOn f hf.continuousOn x₀ z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ) := by
  have hblock := contDiffOn_torusLinearSolution hT
    (fun t x => affineCoefficient (A t x) (f t x)) (contDiffOn_affineCoefficient hA hf)
    (fun x => (x₀ x, 1)) (hx₀.prodMk contDiff_const)
  simpa only [torusForcedSolution, Function.comp_def, ContinuousLinearMap.coe_fst'] using
    (ContinuousLinearMap.fst ℝ E ℝ).contDiff.comp_contDiffOn hblock

end YangMillsGlobal.TemporalGauge

end
