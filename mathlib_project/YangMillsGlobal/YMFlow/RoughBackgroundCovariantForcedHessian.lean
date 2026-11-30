/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.RoughBackgroundCovariantHessianEnergy

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.TorusCalculus
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantLateHessian

/-! # The twice differentiated forced covariant heat equation -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace YangMillsGlobal

open Proofs

variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem contDiffOn_covariantGradientOneForm_torusLift_three
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → OneFormVal E}
    (hB : ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hu : ContDiffOn ℝ 4 (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (i j : Fin 2) :
    ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) =>
      covariantGradientOneForm act (B p.1) (u p.1) (torusProj p.2) i j) (Icc a b ×ˢ univ) := by
  have hUi := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i).contDiff.comp_contDiffOn hu
  exact contDiffOn_covD_torusLift act hab (m := 3) (u := fun r z => u r z i) hB
    (by norm_num; exact hUi) j

/-- A lifted C⁴ one-form on a closed slab has a lifted C² covariant Hessian
through both faces of the slab. -/
theorem contDiffOn_covariantHessianOneForm_torusLift_two
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → OneFormVal E}
    (hB : ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hu : ContDiffOn ℝ 4 (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) =>
      covariantHessianOneForm act (B p.1) (u p.1) (torusProj p.2)) (Icc a b ×ˢ univ) := by
  apply contDiffOn_piLp'
  intro i
  apply contDiffOn_piLp'
  intro j
  apply contDiffOn_piLp'
  intro k
  simp only [covariantHessianOneForm_apply]
  exact contDiffOn_covD_torusLift act hab (m := 2)
    (u := fun r z => covariantGradientOneForm act (B r) (u r) z i j)
    (hB.of_le (by norm_num))
    (by norm_num; exact contDiffOn_covariantGradientOneForm_torusLift_three act hab hB hu i j) k

/-- Componentwise second differentiation of the actual forced curved heat
equation. The final term differentiates the force in the same order as
the Hessian, preserving its divergence form in the second index of
differentiation. -/
theorem hasDerivAt_covariantHessianOneForm_forced
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hAct : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {a b t T : ℝ} (ha : 0 < a) (hb : b ≤ T) (ht : t ∈ Ioo a b)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → OneFormVal E} {G : Torus2 → OneFormVal E}
    (hu : ContDiffOn ℝ 4 (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hG : ContDiff ℝ 2 (G ∘ torusProj))
    (hEq : ∀ x, HasDerivAt (fun r => u r x) (covLapCurv S act (B t) (u t) x + G x) t)
    (x : Torus2) (i j k : Fin 2) :
    let D (r : ℝ) := covariantGradientOneForm act (B r) (u r)
    let H (r : ℝ) := covariantHessianOneForm act (B r) (u r)
    let F (q l : Fin 2) (y : Torus2) := curvature S (B t) y q l
    let DF (q l d : Fin 2) := covD S.bracket (B t) d (F q l)
    HasDerivAt (fun r => H r x i j k)
      (covLap act (B t) (fun y => H t y i j k) x +
        curvatureContraction act (fun l => F k l x) (fun l => H t x i j l) +
        curvatureContraction act (fun l => F j l x) (fun l => H t x i l k) +
        curvatureContraction act (fun l => F i l x) (fun l => H t x l j k) +
        curvatureContraction act (fun l => DF j l k x) (fun l => D t x i l) +
        curvatureContraction act (fun l => DF i l k x) (fun l => D t x l j) +
        curvatureContraction act (fun l => DF i l j x) (fun l => D t x l k) +
        curvatureContraction act (fun l => covD S.bracket (B t) k (DF i l j) x)
          (fun l => u t x l) +
        covD act (B t) k (covD act (B t) j (fun y => G y i)) x) t := by
  let D (r : ℝ) := covariantGradientOneForm act (B r) (u r)
  let Dij (i j : Fin 2) (r : ℝ) (y : Torus2) := D r y i j
  let F (q l : Fin 2) (r : ℝ) (y : Torus2) := curvature S (B r) y q l
  let DF (q l d : Fin 2) := covD S.bracket (B t) d (F q l t)
  let Z := covD act (B t) j (fun y => G y i)
  have hab := ht.1.trans ht.2
  have htI := Ioo_subset_Icc_self ht
  have hBs : ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) :=
    (hB.1.of_le (by simp)).mono
      (Set.prod_mono (fun _ h => ⟨ha.trans_le h.1, h.2.trans hb⟩) Subset.rfl)
  have hBi : ContDiff ℝ 1 (B t ∘ torusProj) :=
    contDiff_torusLift_slice (f := B) (hBs.of_le (by norm_num)) htI
  have hDs (q d : Fin 2) :
      ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => Dij q d p.1 (torusProj p.2))
        (Icc a b ×ˢ univ) :=
    contDiffOn_covariantGradientOneForm_torusLift_three act hab hBs hu q d
  have hD (q d : Fin 2) : ContDiff ℝ 1 (Dij q d t ∘ torusProj) :=
    contDiff_torusLift_slice (f := Dij q d) ((hDs q d).of_le (by norm_num)) htI
  have hF (q l : Fin 2) : ContDiff ℝ 2 (F q l t ∘ torusProj) :=
    contDiff_torusLift_slice (f := F q l)
      (contDiffOn_curvature_torusLift S hab (m := 2) (by norm_num; exact hBs) q l) htI
  have hDF (q l d : Fin 2) : ContDiff ℝ 1 (DF q l d ∘ torusProj) :=
    contDiff_covD_comp_torusProj S.bracket hBi (by norm_num; exact hF q l) d
  have hU (l : Fin 2) : ContDiff ℝ 1 ((fun y => u t y l) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) l).contDiff.comp
      (contDiff_torusLift_slice (f := u) (hu.of_le (by norm_num)) htI)
  have hZ : ContDiff ℝ 1 (Z ∘ torusProj) :=
    contDiff_covD_comp_torusProj act hBi (by
      norm_num
      exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i).contDiff.comp hG) j
  let P (y : Torus2) := curvatureContraction act (fun l => F j l t y) (fun l => D t y i l)
  let Q (y : Torus2) := curvatureContraction act (fun l => F i l t y) (fun l => D t y l j)
  let R (y : Torus2) := curvatureContraction act (fun l => DF i l j y) (fun l => u t y l)
  have hP : ContDiff ℝ 1 (P ∘ torusProj) :=
    contDiff_curvatureContraction act (fun l => (hF j l).of_le (by norm_num)) (hD i)
  have hQ : ContDiff ℝ 1 (Q ∘ torusProj) :=
    contDiff_curvatureContraction act (fun l => (hF i l).of_le (by norm_num)) (fun l => hD l j)
  have hR : ContDiff ℝ 1 (R ∘ torusProj) :=
    contDiff_curvatureContraction act (fun l => hDF i l j) hU
  have hEqD (y : Torus2) : HasDerivAt (fun r => Dij i j r y)
      (covLap act (B t) (Dij i j t) y + (P y + Q y + R y + Z y)) t := by
    have h := hasDerivAt_covariantGradientOneForm_forced S act hAct ha hb ht hB
      (hu.of_le (by norm_num)) (hG.of_le (by norm_num)) hEq y i j
    change HasDerivAt (fun r => Dij i j r y)
      (covLap act (B t) (Dij i j t) y + P y + Q y + R y + Z y) t at h
    exact h.congr_deriv (by abel)
  have hPQ : Differentiable ℝ ((fun y => P y + Q y) ∘ torusProj) :=
    (hP.add hQ).differentiable (by simp)
  have hPQR : Differentiable ℝ ((fun y => P y + Q y + R y) ∘ torusProj) :=
    ((hP.add hQ).add hR).differentiable (by simp)
  have hPQRZ : Differentiable ℝ ((fun y => P y + Q y + R y + Z y) ∘ torusProj) :=
    (((hP.add hQ).add hR).add hZ).differentiable (by simp)
  have h := hasDerivAt_covD_forced_heat_of_isYMFlowOn S act hAct ha hb ht hB (u := Dij i j)
    ((hDs i j).of_le (by norm_num)) (contDiff_torusLift_slice (f := Dij i j) (hDs i j) htI)
    hPQRZ hEqD k x
  rw [covD_add_of_differentiable act (B t) hPQR (hZ.differentiable (by simp)),
    covD_add_of_differentiable act (B t) hPQ (hR.differentiable (by simp)),
    covD_add_of_differentiable act (B t) (hP.differentiable (by simp))
      (hQ.differentiable (by simp))] at h
  dsimp only [P, Q, R] at h
  rw [covD_curvatureContraction S act hAct (B t)
      (fun l => (hF j l).differentiable (by norm_num))
      (fun l => (hD i l).differentiable (by simp)),
    covD_curvatureContraction S act hAct (B t)
      (fun l => (hF i l).differentiable (by norm_num))
      (fun l => (hD l j).differentiable (by simp)),
    covD_curvatureContraction S act hAct (B t)
      (fun l => (hDF i l j).differentiable (by simp))
      (fun l => (hU l).differentiable (by simp))] at h
  refine h.congr_deriv ?_
  simp only [covariantHessianOneForm_apply]
  change _ = covLap act (B t) (covD act (B t) k (Dij i j t)) x +
    curvatureContraction act (fun l => F k l t x) (fun l => covD act (B t) l (Dij i j t) x) +
    curvatureContraction act (fun l => F j l t x) (fun l => covD act (B t) k (Dij i l t) x) +
    curvatureContraction act (fun l => F i l t x) (fun l => covD act (B t) k (Dij l j t) x) +
    curvatureContraction act (fun l => DF j l k x) (fun l => D t x i l) +
    curvatureContraction act (fun l => DF i l k x) (fun l => D t x l j) +
    curvatureContraction act (fun l => DF i l j x) (fun l => D t x l k) +
    curvatureContraction act (fun l => covD S.bracket (B t) k (DF i l j) x)
      (fun l => u t x l) + covD act (B t) k Z x
  dsimp only [F, DF, D, Dij, covariantGradientOneForm, covariantGradient]
  abel

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The diagonal action on a Euclidean pair of fibers. -/
@[expose] def oneFormDiagonalAction (act : 𝔤 →ₗ[ℝ] F →ₗ[ℝ] F) :
    𝔤 →ₗ[ℝ] OneFormVal F →ₗ[ℝ] OneFormVal F :=
  LinearMap.mk₂ ℝ (fun X u => WithLp.toLp 2 (fun j => act X (u j)))
    (fun X Y u => by
      apply PiLp.ext
      intro j
      change act (X + Y) (u j) = act X (u j) + act Y (u j)
      simp)
    (fun c X u => by
      apply PiLp.ext
      intro j
      change act (c • X) (u j) = c • act X (u j)
      simp)
    (fun X u v => by
      apply PiLp.ext
      intro j
      change act X (u j + v j) = act X (u j) + act X (v j)
      simp)
    (fun c X u => by
      apply PiLp.ext
      intro j
      change act X (c • u j) = c • act X (u j)
      simp)

omit [FiniteDimensional ℝ 𝔤] in
private theorem oneFormDiagonalAction_skew (act : 𝔤 →ₗ[ℝ] F →ₗ[ℝ] F)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    (X : 𝔤) (v w : OneFormVal F) :
    inner ℝ (oneFormDiagonalAction act X v) w =
      -inner ℝ v (oneFormDiagonalAction act X w) := by
  simp only [PiLp.inner_apply]
  change (∑ j : Fin 2, inner ℝ (act X (v j)) (w j)) =
    -∑ j : Fin 2, inner ℝ (v j) (act X (w j))
  simp_rw [hSkew X (v _)]
  rw [Finset.sum_neg_distrib]

/-- The diagonal connection action on all eight Hessian components, with
the iterated Euclidean inner product. -/
@[expose] noncomputable def covariantHessianHeatAction (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) :
    𝔤 →ₗ[ℝ] OneFormVal (OneFormVal (OneFormVal E)) →ₗ[ℝ]
      OneFormVal (OneFormVal (OneFormVal E)) :=
  oneFormDiagonalAction (oneFormDiagonalAction (oneFormDiagonalAction act))

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
/-- A skew action on the fiber remains skew for the Hessian carrier. -/
theorem covariantHessianHeatAction_skew (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    (X : 𝔤) (v w : OneFormVal (OneFormVal (OneFormVal E))) :
    inner ℝ (covariantHessianHeatAction act X v) w =
      -inner ℝ v (covariantHessianHeatAction act X w) :=
  oneFormDiagonalAction_skew _ (oneFormDiagonalAction_skew _ (oneFormDiagonalAction_skew _ hSkew))
    X v w

private noncomputable abbrev hessianComponent (i j k : Fin 2) :
    OneFormVal (OneFormVal (OneFormVal E)) →L[ℝ] E :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) k).comp
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => OneFormVal E) j).comp
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => OneFormVal (OneFormVal E)) i))

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem covD_covariantHessianHeatAction_apply (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {A : Torus2 → OneFormVal 𝔤} {W : Torus2 → OneFormVal (OneFormVal (OneFormVal E))}
    (hW : ContDiff ℝ 1 (W ∘ torusProj)) (d i j k : Fin 2) (x : Torus2) :
    covD (covariantHessianHeatAction act) A d W x i j k =
      covD act A d (fun y => W y i j k) x := by
  let P : OneFormVal (OneFormVal (OneFormVal E)) →L[ℝ] E := hessianComponent i j k
  change P (torusPartial d W x) + act (A x d) (W x i j k) =
    torusPartial d (fun y => W y i j k) x + act (A x d) (W x i j k)
  congr 1
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have hWd := hW.differentiable (by simp) ξ
  have h := P.hasFDerivAt.comp ξ hWd.hasFDerivAt
  change HasFDerivAt ((fun y => W y i j k) ∘ torusProj) _ ξ at h
  rw [torusPartial_torusProj hWd, torusPartial_torusProj h.differentiableAt, h.fderiv]
  rfl

private theorem covLap_covariantHessianHeatAction_apply (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {A : Torus2 → OneFormVal 𝔤} {W : Torus2 → OneFormVal (OneFormVal (OneFormVal E))}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hW : ContDiff ℝ 2 (W ∘ torusProj))
    (i j k : Fin 2) (x : Torus2) :
    covLap (covariantHessianHeatAction act) A W x i j k =
      covLap act A (fun y => W y i j k) x := by
  let P : OneFormVal (OneFormVal (OneFormVal E)) →L[ℝ] E := hessianComponent i j k
  change P (∑ d, covD (covariantHessianHeatAction act) A d
    (covD (covariantHessianHeatAction act) A d W) x) = ∑ d, covD act A d
      (covD act A d (fun y => W y i j k)) x
  rw [map_sum]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  have hD : ContDiff ℝ 1 (covD (covariantHessianHeatAction act) A d W ∘ torusProj) :=
    contDiff_covD_comp_torusProj _ hA (by norm_num; exact hW) d
  change covD (covariantHessianHeatAction act) A d
    (covD (covariantHessianHeatAction act) A d W) x i j k = _
  rw [covD_covariantHessianHeatAction_apply act hD d i j k x,
    funext (covD_covariantHessianHeatAction_apply act (hW.of_le (by norm_num)) d i j k)]

/-- The three curvature actions on a covariant Hessian tensor. -/
@[expose] noncomputable def covariantHessianHeatReaction (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤) (x : Torus2)
    (W : OneFormVal (OneFormVal (OneFormVal E))) : OneFormVal (OneFormVal (OneFormVal E)) :=
  let F := curvature S A x
  WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => WithLp.toLp 2 (fun k =>
    curvatureContraction act (F k) (fun l => W i j l) +
    curvatureContraction act (F j) (fun l => W i l k) +
    curvatureContraction act (F i) (fun l => W l j k))))

/-- Pointwise coefficient of the Hessian reaction in the Euclidean energy
pairing, in terms of the independent curvature component. -/
theorem inner_covariantHessianHeatReaction_le (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤) (x : Torus2)
    (W : OneFormVal (OneFormVal (OneFormVal E))) :
    inner ℝ W (covariantHessianHeatReaction S act A x W) ≤
      96 * ‖act.toContinuousBilinearMap‖ * ‖curvature S A x 0 1‖ * ‖W‖ ^ 2 := by
  simp only [PiLp.inner_apply]
  exact sum_inner_covariantHessianReaction_le S act A x W

/-- The lower-order force generated by differentiating the curvature potential. -/
@[expose] noncomputable def covariantHessianCurvatureForce (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤)
    (u : Torus2 → OneFormVal E) (x : Torus2) : OneFormVal (OneFormVal (OneFormVal E)) :=
  let D := covariantGradientOneForm act A u
  let DF (q l d : Fin 2) := covD S.bracket A d (fun y => curvature S A y q l)
  WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => WithLp.toLp 2 (fun k =>
    curvatureContraction act (fun l => DF j l k x) (fun l => D x i l) +
    curvatureContraction act (fun l => DF i l k x) (fun l => D x l j) +
    curvatureContraction act (fun l => DF i l j x) (fun l => D x l k) +
    curvatureContraction act (fun l => covD S.bracket A k (DF i l j) x) (fun l => u x l))))

/-- The flux in direction `d` embeds the first covariant derivative of the
original force in the Hessian components with last derivative index `d`. -/
@[expose] noncomputable def covariantHessianForceFlux (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔤) (G : Torus2 → OneFormVal E) (d : Fin 2) (x : Torus2) :
    OneFormVal (OneFormVal (OneFormVal E)) :=
  WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => WithLp.toLp 2 (fun k =>
    if k = d then covD act A j (fun y => G y i) x else 0)))

private theorem contDiff_covariantHessianForceFlux (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {A : Torus2 → OneFormVal 𝔤} {G : Torus2 → OneFormVal E}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hG : ContDiff ℝ 2 (G ∘ torusProj)) (d : Fin 2) :
    ContDiff ℝ 1 (covariantHessianForceFlux act A G d ∘ torusProj) := by
  apply contDiff_piLp'
  intro i
  apply contDiff_piLp'
  intro j
  apply contDiff_piLp'
  intro k
  by_cases hk : k = d
  · simpa only [covariantHessianForceFlux, Function.comp_def, PiLp.toLp_apply, hk, ite_true]
      using contDiff_covD_comp_torusProj act hA (by
        norm_num
        exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i).contDiff.comp hG) j
  · simpa only [covariantHessianForceFlux, Function.comp_def, PiLp.toLp_apply, hk, ite_false]
      using (contDiff_const : ContDiff ℝ 1 (fun _ : Fin 2 → ℝ => (0 : E)))

/-- The Hessian flux is C¹ through both slab faces when the lifted original
force is C² there. -/
theorem contDiffOn_covariantHessianForceFlux_torusLift (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔤}
    {G : ℝ → Torus2 → OneFormVal E}
    (hB : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hG : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => G p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (d : Fin 2) :
    ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) =>
      covariantHessianForceFlux act (B p.1) (G p.1) d (torusProj p.2)) (Icc a b ×ˢ univ) := by
  apply contDiffOn_piLp'
  intro i
  apply contDiffOn_piLp'
  intro j
  apply contDiffOn_piLp'
  intro k
  by_cases hk : k = d
  · simpa only [covariantHessianForceFlux, PiLp.toLp_apply, hk, ite_true]
      using contDiffOn_covD_torusLift act hab (m := 1) (u := fun r y => G r y i) hB (by
        norm_num
        exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i).contDiff.comp_contDiffOn hG) j
  · simp only [covariantHessianForceFlux, PiLp.toLp_apply, hk, ite_false]
    exact contDiffOn_const

private theorem sum_covD_covariantHessianForceFlux_apply (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {A : Torus2 → OneFormVal 𝔤} {G : Torus2 → OneFormVal E}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hG : ContDiff ℝ 2 (G ∘ torusProj))
    (x : Torus2) (i j k : Fin 2) :
    (∑ d, covD (covariantHessianHeatAction act) A d (covariantHessianForceFlux act A G d) x)
      i j k = covD act A k (covD act A j (fun y => G y i)) x := by
  let P : OneFormVal (OneFormVal (OneFormVal E)) →L[ℝ] E := hessianComponent i j k
  change P (∑ d, covD (covariantHessianHeatAction act) A d
    (covariantHessianForceFlux act A G d) x) = _
  rw [map_sum]
  change (∑ d, covD (covariantHessianHeatAction act) A d
    (covariantHessianForceFlux act A G d) x i j k) = _
  rw [Finset.sum_eq_single k]
  · rw [covD_covariantHessianHeatAction_apply act (contDiff_covariantHessianForceFlux act hA hG k)]
    simp only [covariantHessianForceFlux, PiLp.toLp_apply, ite_true]
  · intro d _ hd
    rw [covD_covariantHessianHeatAction_apply act (contDiff_covariantHessianForceFlux act hA hG d)]
    have hz : (fun y => covariantHessianForceFlux act A G d y i j k) = fun _ => 0 := by
      funext y
      simp [covariantHessianForceFlux, Ne.symm hd]
    rw [hz]
    simp [covD, torusPartial]
  · simp

/-- The actual tensor-valued, twice differentiated equation. Its right
side is the diagonal covariant Laplacian, the three curvature actions,
the lower-order curvature force, and a divergence with flux given by
the first derivative of the original force. -/
theorem hasDerivAt_covariantHessianOneForm_forced_divergence
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hAct : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {a b t T : ℝ} (ha : 0 < a) (hb : b ≤ T) (ht : t ∈ Ioo a b)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → OneFormVal E} {G : Torus2 → OneFormVal E}
    (hu : ContDiffOn ℝ 4 (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hG : ContDiff ℝ 2 (G ∘ torusProj))
    (hEq : ∀ x, HasDerivAt (fun r => u r x) (covLapCurv S act (B t) (u t) x + G x) t)
    (x : Torus2) :
    let H (r : ℝ) := covariantHessianOneForm act (B r) (u r)
    HasDerivAt (fun r => H r x)
      (covLap (covariantHessianHeatAction act) (B t) (H t) x +
        (covariantHessianHeatReaction S act (B t) x (H t x) +
          covariantHessianCurvatureForce S act (B t) (u t) x +
          ∑ d, covD (covariantHessianHeatAction act) (B t) d
            (covariantHessianForceFlux act (B t) G d) x)) t := by
  let H (r : ℝ) := covariantHessianOneForm act (B r) (u r)
  have hB₃ : ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) :=
    (hB.1.of_le (by simp)).mono
      (Set.prod_mono (fun _ h => ⟨ha.trans_le h.1, h.2.trans hb⟩) Subset.rfl)
  have hH := contDiffOn_covariantHessianOneForm_torusLift_two act (ht.1.trans ht.2) hB₃ hu
  have hHs : ContDiff ℝ 2 (H t ∘ torusProj) :=
    contDiff_torusLift_slice (f := H) hH (Ioo_subset_Icc_self ht)
  have hBs : ContDiff ℝ 1 (B t ∘ torusProj) :=
    contDiff_torusLift_slice (f := B) (hB₃.of_le (by norm_num)) (Ioo_subset_Icc_self ht)
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have hOpen : Icc a b ×ˢ (univ : Set (Fin 2 → ℝ)) ∈ 𝓝 (t, ξ) :=
    prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) univ_mem
  have hHd := (hH.differentiableOn (by norm_num) (t, ξ)
    ⟨Ioo_subset_Icc_self ht, mem_univ _⟩).differentiableAt hOpen
  have he : HasDerivAt (fun r : ℝ => (r, ξ)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t ξ)
  have hd := hHd.hasFDerivAt.comp_hasDerivAt t he
  refine hd.congr_deriv ?_
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  apply PiLp.ext
  intro k
  let P : OneFormVal (OneFormVal (OneFormVal E)) →L[ℝ] E := hessianComponent i j k
  have hp := P.hasFDerivAt.comp_hasDerivAt t hd
  have h := hasDerivAt_covariantHessianOneForm_forced S act hAct ha hb ht hB hu hG hEq
    (torusProj ξ) i j k
  refine hp.unique (h.congr_deriv ?_)
  change _ = (covLap (covariantHessianHeatAction act) (B t) (H t) (torusProj ξ) +
    (covariantHessianHeatReaction S act (B t) (torusProj ξ) (H t (torusProj ξ)) +
      covariantHessianCurvatureForce S act (B t) (u t) (torusProj ξ) +
      ∑ d, covD (covariantHessianHeatAction act) (B t) d
        (covariantHessianForceFlux act (B t) G d) (torusProj ξ))) i j k
  simp only [PiLp.add_apply, covLap_covariantHessianHeatAction_apply act hBs hHs,
    sum_covD_covariantHessianForceFlux_apply act hBs hG, covariantHessianHeatReaction,
    covariantHessianCurvatureForce]
  dsimp only [H]
  abel

/-- Subtracting the genuine homogeneous restart from a smooth midpoint
slice gives zero Hessian datum. The restart continues through the terminal
time and is given at every later time by the same curved kernel. -/
theorem exists_curvedHeatRestart_zero_covariantHessian
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {a T : ℝ} (ha : a ∈ Ioo 0 T)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (g : Torus2 → OneFormVal E)
    (hg : ContDiff ℝ (⊤ : ℕ∞) (g ∘ torusProj)) :
    ∃ v : ℝ → Torus2 → OneFormVal E,
      IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a T) v ∧ v a = g ∧
      (∀ t ∈ Ioc a T, ∀ x, v t x = ∫ y, q a y t x (g y)) ∧
      ∀ x, covariantHessianOneForm act (B a) (fun y => g y - v a y) x = 0 := by
  obtain ⟨v, hv, hva, hvq⟩ := hq.2 a ha g hg
  refine ⟨v, hv, hva, hvq, fun x => ?_⟩
  rw [hva]
  have hz : (fun y => g y - g y) = fun _ => 0 := funext (fun _ => sub_self _)
  rw [hz]
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  apply PiLp.ext
  intro k
  simp [covariantHessianOneForm_apply, covariantGradientOneForm, covariantGradient, covD,
    torusPartial]

private theorem covLapCurv_sub_of_two (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {A : Torus2 → OneFormVal 𝔤} {u v : Torus2 → OneFormVal E}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj))
    (hv : ContDiff ℝ 2 (v ∘ torusProj)) (x : Torus2) :
    covLapCurv S act A (fun y => u y - v y) x =
      covLapCurv S act A u x - covLapCurv S act A v x := by
  apply PiLp.ext
  intro i
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
  have hUi : ContDiff ℝ 2 ((fun y => u y i) ∘ torusProj) := P.contDiff.comp hu
  have hVi : ContDiff ℝ 2 ((fun y => v y i) ∘ torusProj) := P.contDiff.comp hv
  have hi := congrFun (covLap_sub_of_contDiff act hA hUi hVi) x
  change covLap act A (fun y => u y i - v y i) x =
    covLap act A (fun y => u y i) x - covLap act A (fun y => v y i) x at hi
  simp only [covLapCurv, PiLp.add_apply, PiLp.sub_apply, ← curvatureHeatPotential_apply]
  change covLap act A (fun y => u y i - v y i) x +
    curvatureHeatPotential S act A x (u x - v x) i =
    (covLap act A (fun y => u y i) x + curvatureHeatPotential S act A x (u x) i) -
      (covLap act A (fun y => v y i) x + curvatureHeatPotential S act A x (v x) i)
  rw [hi, map_sub, PiLp.sub_apply]
  abel

/-- On a positive slab with a smooth initial slice, subtracting the
genuine homogeneous restart preserves the forcing and leaves zero
initial Hessian. The difference has the closed-slab regularity needed
to apply the twice differentiated evolution. -/
theorem exists_curvedHeatRestart_forced_sub
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q)
    {u G : ℝ → Torus2 → OneFormVal E}
    (hu : ContDiffOn ℝ 4 (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hu₀ : ContDiff ℝ (⊤ : ℕ∞) (u a ∘ torusProj))
    (hEq : ∀ t ∈ Ioo a b, ∀ x,
      HasDerivAt (fun r => u r x) (covLapCurv S act (B t) (u t) x + G t x) t) :
    ∃ v : ℝ → Torus2 → OneFormVal E,
      IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a T) v ∧
      (∀ t ∈ Ioc a T, ∀ x, v t x = ∫ y, q a y t x (u a y)) ∧
      let w (r : ℝ) (y : Torus2) := u r y - v r y
      ContDiffOn ℝ 4 (fun p : ℝ × (Fin 2 → ℝ) => w p.1 (torusProj p.2)) (Icc a b ×ˢ univ) ∧
      (∀ x, covariantHessianOneForm act (B a) (w a) x = 0) ∧
      ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun r => w r x)
        (covLapCurv S act (B t) (w t) x + G t x) t := by
  obtain ⟨v, hv, _, hvq, hH₀⟩ :=
    exists_curvedHeatRestart_zero_covariantHessian S act ⟨ha, hab.trans_le hb⟩ hq (u a) hu₀
  let w (r : ℝ) (y : Torus2) := u r y - v r y
  have hv₄ : ContDiffOn ℝ 4 (fun p : ℝ × (Fin 2 → ℝ) => v p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) :=
    (hv.1.of_le (by simp)).mono (Set.prod_mono (Icc_subset_Icc_right hb) Subset.rfl)
  have hw : ContDiffOn ℝ 4 (fun p : ℝ × (Fin 2 → ℝ) => w p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) := hu.sub hv₄
  have hB₃ : ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) :=
    (hB.1.of_le (by simp)).mono
      (Set.prod_mono (fun _ h => ⟨ha.trans_le h.1, h.2.trans hb⟩) Subset.rfl)
  refine ⟨v, hv, hvq, hw, hH₀, ?_⟩
  intro t ht y
  have htT : t ∈ interior (Icc a T) := by
    rw [interior_Icc]
    exact ⟨ht.1, ht.2.trans_le hb⟩
  have htI := Ioo_subset_Icc_self ht
  have hBs : ContDiff ℝ 1 (B t ∘ torusProj) :=
    contDiff_torusLift_slice (f := B) (hB₃.of_le (by norm_num)) htI
  have hus : ContDiff ℝ 2 (u t ∘ torusProj) :=
    contDiff_torusLift_slice (f := u) (hu.of_le (by norm_num)) htI
  have hvs : ContDiff ℝ 2 (v t ∘ torusProj) :=
    contDiff_torusLift_slice (f := v) (hv₄.of_le (by norm_num)) htI
  apply ((hEq t ht y).sub (hv.2 t htT y)).congr_deriv
  change covLapCurv S act (B t) (u t) y + G t y - covLapCurv S act (B t) (v t) y =
    covLapCurv S act (B t) (fun z => u t z - v t z) y + G t y
  rw [covLapCurv_sub_of_two S act hBs hus hvs]
  abel

end YangMillsGlobal
