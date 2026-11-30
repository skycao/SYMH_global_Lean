/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.Heat.CovLapOneForm
public import YangMillsGlobal.Frozen.Heat.IsClassicalSolOn
public import YangMillsGlobal.Heat.ForcedCurvatureEnergy
public import YangMillsGlobal.Heat.HigherCovariantCommutation
public import YangMillsGlobal.YMFlow.RoughBackgroundCovariantForcedHessian

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Topology.ContinuousMap.Compact
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # The differentiated forced one-form equation over the gradient carrier

Order-one specialization data for `Yang-Mills_Global.tex` L4656–4682: the
covariant gradient of a forced curvature-coupled one-form solves a forced
one-form heat equation over `OneFormVal E`, with the diagonal connection, an
explicit bounded curvature reaction, and the exact force `∇F·u + ∇G`. No
second derivative of `G` is needed for the time-weighted gradient energy.

The section `WeightedGradientEnergy` proves the weighted gradient energy estimate for the
forced connection equation on a closed slab, uniform in its length, and its rough start
(L4160–4172, L4202–4210, L6967–6986). -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace YangMillsGlobal

open Proofs

variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### The diagonal connection on the gradient carrier -/

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
/-- A skew fiber action stays skew on one-form values. -/
theorem oneFormDiagonalAction_inner_skew (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    (X : 𝔤) (v w : OneFormVal E) :
    inner ℝ (oneFormDiagonalAction act X v) w =
      -inner ℝ v (oneFormDiagonalAction act X w) := by
  simp only [PiLp.inner_apply]
  change (∑ j : Fin 2, inner ℝ (act X (v j)) (w j)) =
    -∑ j : Fin 2, inner ℝ (v j) (act X (w j))
  simp_rw [hSkew X (v _)]
  rw [Finset.sum_neg_distrib]

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
/-- The diagonal covariant derivative commutes with component projection. -/
theorem covD_oneFormDiagonalAction_apply (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {A : Torus2 → OneFormVal 𝔤} {W : Torus2 → OneFormVal E}
    (hW : ContDiff ℝ 1 (W ∘ torusProj)) (d j : Fin 2) (x : Torus2) :
    covD (oneFormDiagonalAction act) A d W x j = covD act A d (fun y => W y j) x := by
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) j
  change P (torusPartial d W x) + act (A x d) (W x j) =
    torusPartial d (fun y => W y j) x + act (A x d) (W x j)
  congr 1
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have hWd := hW.differentiable (by simp) ξ
  have h := P.hasFDerivAt.comp ξ hWd.hasFDerivAt
  change HasFDerivAt ((fun y => W y j) ∘ torusProj) _ ξ at h
  rw [torusPartial_torusProj hWd, torusPartial_torusProj h.differentiableAt, h.fderiv]
  rfl

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
/-- The diagonal first-order dissipation density splits over components. -/
theorem norm_sq_covD_oneFormDiagonalAction (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {A : Torus2 → OneFormVal 𝔤} {W : Torus2 → OneFormVal E}
    (hW : ContDiff ℝ 1 (W ∘ torusProj)) (d : Fin 2) (x : Torus2) :
    ‖covD (oneFormDiagonalAction act) A d W x‖ ^ 2 =
      ∑ j : Fin 2, ‖covD act A d (fun y => W y j) x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun j _ => by rw [covD_oneFormDiagonalAction_apply act hW d j x]

/-- The diagonal covariant Laplacian commutes with component projection. -/
theorem covLap_oneFormDiagonalAction_apply (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {A : Torus2 → OneFormVal 𝔤} {W : Torus2 → OneFormVal E}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hW : ContDiff ℝ 2 (W ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    covLap (oneFormDiagonalAction act) A W x j = covLap act A (fun y => W y j) x := by
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) j
  change P (∑ d, covD (oneFormDiagonalAction act) A d
    (covD (oneFormDiagonalAction act) A d W) x) =
      ∑ d, covD act A d (covD act A d (fun y => W y j)) x
  rw [map_sum]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  have hD : ContDiff ℝ 1 (covD (oneFormDiagonalAction act) A d W ∘ torusProj) :=
    contDiff_covD_comp_torusProj _ hA (by norm_num; exact hW) d
  change covD (oneFormDiagonalAction act) A d
    (covD (oneFormDiagonalAction act) A d W) x j = _
  rw [covD_oneFormDiagonalAction_apply act hD d j x,
    funext (covD_oneFormDiagonalAction_apply act (hW.of_le (by norm_num)) d j)]

/-- The one-form Laplacian over the gradient carrier, entry by entry. -/
theorem covLapOneForm_oneFormDiagonalAction_apply (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {A : Torus2 → OneFormVal 𝔤} {W : Torus2 → OneFormVal (OneFormVal E)}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hW : ContDiff ℝ 2 (W ∘ torusProj))
    (i j : Fin 2) (x : Torus2) :
    covLapOneForm (oneFormDiagonalAction act) A W x i j = covLap act A (fun y => W y i j) x := by
  have hWi : ContDiff ℝ 2 ((fun y => W y i) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => OneFormVal E) i).contDiff.comp hW
  exact covLap_oneFormDiagonalAction_apply act hA hWi j x

/-! ### The curvature reaction on the gradient -/

/-- The two curvature actions on a covariant gradient: `2F` on the
derivative index and `2F` on the form index. -/
@[expose] noncomputable def covariantGradientHeatReaction (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤) (x : Torus2) :
    OneFormVal (OneFormVal E) →L[ℝ] OneFormVal (OneFormVal E) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun W => WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j =>
        curvatureContraction act (fun l => curvature S A x j l) (fun l => W i l) +
        curvatureContraction act (fun l => curvature S A x i l) (fun l => W l j)))
      map_add' := fun W W' => by
        apply PiLp.ext
        intro i
        apply PiLp.ext
        intro j
        simp only [PiLp.add_apply, curvatureContraction, map_add,
          Finset.sum_add_distrib, smul_add]
        abel
      map_smul' := fun c W => by
        apply PiLp.ext
        intro i
        apply PiLp.ext
        intro j
        simp only [PiLp.smul_apply, RingHom.id_apply, curvatureContraction,
          map_smul, ← Finset.smul_sum, smul_add, smul_comm (2 : ℝ) c] }

theorem covariantGradientHeatReaction_apply (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤) (x : Torus2)
    (W : OneFormVal (OneFormVal E)) (i j : Fin 2) :
    covariantGradientHeatReaction S act A x W i j =
      curvatureContraction act (fun l => curvature S A x j l) (fun l => W i l) +
      curvatureContraction act (fun l => curvature S A x i l) (fun l => W l j) :=
  rfl

private theorem norm_curvatureContraction_le_four (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (F : Fin 2 → 𝔤) (v : Fin 2 → E) {f w : ℝ}
    (hF : ∀ i, ‖F i‖ ≤ f) (hv : ∀ i, ‖v i‖ ≤ w) :
    ‖curvatureContraction act F v‖ ≤ 4 * ‖act.toContinuousBilinearMap‖ * f * w := by
  have hf : 0 ≤ f := (norm_nonneg (F 0)).trans (hF 0)
  have h (j : Fin 2) : ‖act (F j) (v j)‖ ≤ ‖act.toContinuousBilinearMap‖ * f * w :=
    (act.toContinuousBilinearMap.le_opNorm₂ (F j) (v j)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hF j)
        (ContinuousLinearMap.opNorm_nonneg act.toContinuousBilinearMap)) (hv j)
        (norm_nonneg (v j)) (mul_nonneg (ContinuousLinearMap.opNorm_nonneg
          act.toContinuousBilinearMap) hf))
  rw [curvatureContraction, Fin.sum_univ_two, norm_smul, Real.norm_of_nonneg (by norm_num)]
  calc
    _ ≤ 2 * (‖act (F 0) (v 0)‖ + ‖act (F 1) (v 1)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ 2 * (‖act.toContinuousBilinearMap‖ * f * w + ‖act.toContinuousBilinearMap‖ * f * w) :=
      mul_le_mul_of_nonneg_left (add_le_add (h 0) (h 1)) (by norm_num)
    _ = _ := by ring

private theorem norm_curvature_le_zero_one (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2) (i j : Fin 2) :
    ‖curvature S A x i j‖ ≤ ‖curvature S A x 0 1‖ := by
  fin_cases i <;> fin_cases j
  · simp [curvature_self]
  · rfl
  · change ‖curvature S A x 1 0‖ ≤ ‖curvature S A x 0 1‖
    rw [curvature_swap S A x 0 1, norm_neg]
  · simp [curvature_self]

omit [FiniteDimensional ℝ E] in
private theorem norm_twoIndex_le_of_components {g : OneFormVal (OneFormVal E)} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i j : Fin 2, ‖g i j‖ ≤ c) : ‖g‖ ≤ 2 * c := by
  have hsq (i j : Fin 2) : ‖g i j‖ ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
  apply (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp
  simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  nlinarith only [hsq 0 0, hsq 0 1, hsq 1 0, hsq 1 1]

/-- The gradient reaction is bounded by an explicit universal multiple of
the bilinear action norm times the independent curvature component. -/
theorem norm_covariantGradientHeatReaction_le (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤) (x : Torus2) :
    ‖covariantGradientHeatReaction S act A x‖ ≤
      16 * ‖act.toContinuousBilinearMap‖ * ‖curvature S A x 0 1‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun W => ?_)
  let C := 4 * ‖act.toContinuousBilinearMap‖ * ‖curvature S A x 0 1‖ * ‖W‖
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hW (i j : Fin 2) : ‖W i j‖ ≤ ‖W‖ :=
    (PiLp.norm_apply_le (W i) j).trans (PiLp.norm_apply_le W i)
  have hc (i j : Fin 2) : ‖covariantGradientHeatReaction S act A x W i j‖ ≤ C + C := by
    have h₁ : ‖curvatureContraction act (fun l => curvature S A x j l) (fun l => W i l)‖ ≤ C :=
      norm_curvatureContraction_le_four act _ _ (norm_curvature_le_zero_one S A x j) (hW i)
    have h₂ : ‖curvatureContraction act (fun l => curvature S A x i l) (fun l => W l j)‖ ≤ C :=
      norm_curvatureContraction_le_four act _ _ (norm_curvature_le_zero_one S A x i)
        (fun l => hW l j)
    rw [covariantGradientHeatReaction_apply]
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
  calc
    ‖covariantGradientHeatReaction S act A x W‖ ≤ 2 * (C + C) :=
      norm_twoIndex_le_of_components (by linarith) hc
    _ = 16 * ‖act.toContinuousBilinearMap‖ * ‖curvature S A x 0 1‖ * ‖W‖ := by
      dsimp only [C]
      ring

/-! ### The reassembled equation -/

omit [FiniteDimensional ℝ E] in
private theorem hasDerivAt_twoIndex_of_components {f : ℝ → OneFormVal (OneFormVal E)}
    {f' : OneFormVal (OneFormVal E)} {r : ℝ}
    (hf : ∀ i j : Fin 2, HasDerivAt (fun t => f t i j) (f' i j) r) :
    HasDerivAt f f' r := by
  have hrow (i : Fin 2) : HasDerivAt (fun t => f t i) (f' i) r := by
    have h : HasDerivAt (fun t j => f t i j) (fun j => f' i j) r := hasDerivAt_pi.mpr (hf i)
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => E)).symm.toContinuousLinearMap
      |>.hasFDerivAt.comp_hasDerivAt r h
  have h : HasDerivAt (fun t i => f t i) (fun i => f' i) r := hasDerivAt_pi.mpr hrow
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => OneFormVal E)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt r h

/-- The covariant gradient of a forced curvature-coupled one-form solves,
as a one-form over `OneFormVal E`, the diagonal heat equation with the
gradient curvature reaction and the exact force `∇F·u + ∇G`. -/
theorem hasDerivAt_covariantGradientOneForm_forced_oneForm (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hAct : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {a b t T : ℝ} (ha : 0 < a) (hb : b ≤ T) (ht : t ∈ Ioo a b)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → OneFormVal E} {G : Torus2 → OneFormVal E}
    (hu : ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2)) (Icc a b ×ˢ univ))
    (hG : ContDiff ℝ 1 (G ∘ torusProj))
    (hEq : ∀ x, HasDerivAt (fun r => u r x) (covLapCurv S act (B t) (u t) x + G x) t)
    (x : Torus2) :
    HasDerivAt (fun r => covariantGradientOneForm act (B r) (u r) x)
      (covLapOneForm (oneFormDiagonalAction act) (B t)
          (covariantGradientOneForm act (B t) (u t)) x +
        covariantGradientHeatReaction S act (B t) x
          (covariantGradientOneForm act (B t) (u t) x) +
        (curvatureGradientForcing S act (B t) x (u t x) +
          covariantGradientOneForm act (B t) G x)) t := by
  have htI := Ioo_subset_Icc_self ht
  have hBs : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) :=
    (hB.1.of_le (by simp)).mono
      (Set.prod_mono (fun _ h => ⟨ha.trans_le h.1, h.2.trans hb⟩) Subset.rfl)
  have hBt : ContDiff ℝ 2 (B t ∘ torusProj) := contDiff_torusLift_slice (f := B) hBs htI
  have hUt : ContDiff ℝ 3 (u t ∘ torusProj) := contDiff_torusLift_slice (f := u) hu htI
  have hD : ContDiff ℝ 2 (covariantGradientOneForm act (B t) (u t) ∘ torusProj) := by
    apply contDiff_piLp'
    intro i
    apply contDiff_piLp'
    intro j
    exact contDiff_covD_comp_torusProj act (u := fun y => u t y i) hBt (by
      norm_num
      exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i).contDiff.comp hUt) j
  apply hasDerivAt_twoIndex_of_components
  intro i j
  have h := hasDerivAt_covariantGradientOneForm_forced S act hAct ha hb ht hB hu hG hEq x i j
  change HasDerivAt (fun r => covariantGradientOneForm act (B r) (u r) x i j)
    (covLap act (B t) (fun y => covariantGradientOneForm act (B t) (u t) y i j) x +
      curvatureContraction act (fun l => curvature S (B t) x j l)
        (fun l => covariantGradientOneForm act (B t) (u t) x i l) +
      curvatureContraction act (fun l => curvature S (B t) x i l)
        (fun l => covariantGradientOneForm act (B t) (u t) x l j) +
      curvatureContraction act
        (fun l => covD S.bracket (B t) j (fun y => curvature S (B t) y i l) x)
        (fun l => u t x l) +
      covD act (B t) j (fun y => G y i) x) t at h
  refine h.congr_deriv ?_
  simp only [PiLp.add_apply]
  rw [covLapOneForm_oneFormDiagonalAction_apply act (hBt.of_le (by norm_num)) hD i j x,
    covariantGradientHeatReaction_apply]
  change _ = _ + _ +
    (curvatureContraction act
        (fun l => covD S.bracket (B t) j (fun y => curvature S (B t) y i l) x)
        (fun l => u t x l) +
      covD act (B t) j (fun y => G y i) x)
  abel

/-- Slab form, shaped for the generic forced one-form energy: carrier
`OneFormVal E`, action `oneFormDiagonalAction act`, potential
`covariantGradientHeatReaction`, force `∇F·u + ∇G`. -/
theorem isClassicalSolOn_covariantGradientOneForm_forced (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hAct : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u G : ℝ → Torus2 → OneFormVal E}
    (hu : IsClassicalSolOn (fun r f y => covLapCurv S act (B r) f y + G r y) (Icc a b) u)
    (hG : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => G p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    IsClassicalSolOn (fun r f y => covLapOneForm (oneFormDiagonalAction act) (B r) f y +
        covariantGradientHeatReaction S act (B r) y (f y) +
        (curvatureGradientForcing S act (B r) y (u r y) +
          covariantGradientOneForm act (B r) (G r) y))
      (Icc a b) (fun r => covariantGradientOneForm act (B r) (u r)) := by
  have hBs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨ha.trans_le hp.1.1, hp.1.2.trans hb⟩, hp.2⟩)
  refine ⟨?_, fun t ht x => ?_⟩
  · apply contDiffOn_piLp'
    intro i
    apply contDiffOn_piLp'
    intro j
    have hUi : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2) i)
        (Icc a b ×ˢ univ) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i).contDiff.comp_contDiffOn hu.1
    exact contDiffOn_covD_torusLift act hab (m := (⊤ : ℕ∞)) (u := fun r z => u r z i) hBs
      (by simpa using hUi) j
  · have ht' : t ∈ Ioo a b := by rwa [interior_Icc] at ht
    exact hasDerivAt_covariantGradientOneForm_forced_oneForm S act hAct ha hb ht' hB
      (hu.1.of_le (by simp)) (contDiff_torusLift_slice (f := G) hG (Ioo_subset_Icc_self ht'))
      (fun y => hu.2 t ht y) x

/-- Time-weighted energy for the covariant gradient of a forced curvature-coupled
one-form on a positive smooth slab. The source is the actual differentiated force.
The dissipation is the weighted sum of squared second covariant derivatives. -/
theorem sqrt_integral_timeWeighted_covariantGradientOneForm_forced_energy_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hAct : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u G : ℝ → Torus2 → OneFormVal E}
    (hu : IsClassicalSolOn (fun r f y => covLapCurv S act (B r) f y + G r y) (Icc a b) u)
    (hG : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => G p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    {K : ℝ → Torus2 → ℝ}
    (hK : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => K q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hKb : ∀ r ∈ Ioo a b, ∀ y, HasDerivAt (fun p => K p y) (-flatLap (K r) y) r)
    (hKn : ∀ r ∈ Icc a b, ∀ y, 0 ≤ K r y) {t : ℝ} (ht : t ∈ Icc a b) :
    Real.sqrt ((t - a) * (∫ y, K t y * ‖covariantGradientOneForm act (B t) (u t) y‖ ^ 2) +
      2 * ∫ r in a..t, (r - a) * ∫ y, K r y * ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
        ‖covD act (B r) j (fun z => covD act (B r) k (fun w => u r w i) z) y‖ ^ 2) ≤
      Real.exp (∫ r in a..t, ⨆ z : Torus2, ‖covariantGradientHeatReaction S act (B r) z‖) *
        (Real.sqrt (∫ r in a..b, ∫ y, K r y *
            ‖covariantGradientOneForm act (B r) (u r) y‖ ^ 2) +
          ∫ r in a..t, Real.sqrt (r - a) * Real.sqrt (∫ y, K r y *
            ‖curvatureGradientForcing S act (B r) y (u r y) +
              covariantGradientOneForm act (B r) (G r) y‖ ^ 2)) := by
  have hBs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨ha.trans_le hp.1.1, hp.1.2.trans hb⟩, hp.2⟩)
  have hB₁ : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) :=
    hBs.of_le (by simp)
  -- curvature and its covariant derivative are continuous on the closed slab
  have hF (i l : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => curvature S (B p.1) (torusProj p.2) i l)
      (Icc a b ×ˢ univ) :=
    contDiffOn_curvature_torusLift S hab (m := (⊤ : ℕ∞)) (by simpa using hBs) i l
  have hFc (i l : Fin 2) :
      Continuous (fun q : Icc a b × Torus2 => curvature S (B q.1) q.2 i l) :=
    continuous_torusLift_slab (f := fun r x => curvature S (B r) x i l) (hF i l).continuousOn
  have hDF (i l j : Fin 2) : Continuous (fun q : Icc a b × Torus2 =>
      covD S.bracket (B q.1) j (fun z => curvature S (B q.1) z i l) q.2) :=
    continuous_torusLift_slab
      (f := fun r x => covD S.bracket (B r) j (fun z => curvature S (B r) z i l) x)
      (contDiffOn_covD_torusLift S.bracket hab (m := (⊤ : ℕ∞))
        (u := fun r z => curvature S (B r) z i l) hBs (by simpa using hF i l) j).continuousOn
  -- operator-norm continuity of the actual gradient reaction
  have hR : Continuous (fun q : Icc a b × Torus2 =>
      covariantGradientHeatReaction S act (B q.1) q.2) := by
    refine continuous_clm_apply.mpr fun W => ?_
    have hC (i : Fin 2) (w : Fin 2 → E) : Continuous (fun q : Icc a b × Torus2 =>
        curvatureContraction act (fun l => curvature S (B q.1) q.2 i l) w) := by
      have hl (l : Fin 2) : Continuous (fun q : Icc a b × Torus2 =>
          act (curvature S (B q.1) q.2 i l) (w l)) :=
        (act.toContinuousBilinearMap.continuous.comp (hFc i l)).clm_apply continuous_const
      change Continuous (fun q : Icc a b × Torus2 =>
        (2 : ℝ) • ∑ l : Fin 2, act (curvature S (B q.1) q.2 i l) (w l))
      exact (continuous_finsetSum Finset.univ fun l _ => hl l).const_smul (2 : ℝ)
    change Continuous (fun q : Icc a b × Torus2 => WithLp.toLp 2 (fun i => WithLp.toLp 2
      (fun j =>
        curvatureContraction act (fun l => curvature S (B q.1) q.2 j l) (fun l => W i l) +
        curvatureContraction act (fun l => curvature S (B q.1) q.2 i l) (fun l => W l j))))
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => OneFormVal E)).comp (continuous_pi fun i =>
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 => E)).comp (continuous_pi fun j =>
        (hC j (fun l => W i l)).add (hC i (fun l => W l j))))
  -- continuity of the actual combined force `∇F·u + ∇G`
  have huC : Continuous (fun q : Icc a b × Torus2 => u q.1 q.2) :=
    continuous_torusLift_slab (f := u) hu.1.continuousOn
  have hForce : Continuous (fun q : Icc a b × Torus2 =>
      curvatureGradientForcing S act (B q.1) q.2 (u q.1 q.2)) := by
    have hl (i j l : Fin 2) : Continuous (fun q : Icc a b × Torus2 =>
        act (covD S.bracket (B q.1) j (fun z => curvature S (B q.1) z i l) q.2)
          (u q.1 q.2 l)) :=
      (act.toContinuousBilinearMap.continuous.comp (hDF i l j)).clm_apply
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) l).continuous.comp huC)
    change Continuous (fun q : Icc a b × Torus2 => WithLp.toLp 2 (fun i => WithLp.toLp 2
      (fun j => (2 : ℝ) • ∑ l : Fin 2,
        act (covD S.bracket (B q.1) j (fun z => curvature S (B q.1) z i l) q.2)
          (u q.1 q.2 l))))
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => OneFormVal E)).comp (continuous_pi fun i =>
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 => E)).comp (continuous_pi fun j =>
        (continuous_finsetSum Finset.univ fun l _ => hl i j l).const_smul (2 : ℝ)))
  have hGc (i j : Fin 2) : Continuous (fun q : Icc a b × Torus2 =>
      covD act (B q.1) j (fun z => G q.1 z i) q.2) := by
    have hGi : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => G p.1 (torusProj p.2) i)
        (Icc a b ×ˢ univ) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i).contDiff.comp_contDiffOn hG
    exact continuous_torusLift_slab
      (f := fun r x => covD act (B r) j (fun z => G r z i) x)
      (contDiffOn_covD_torusLift act hab (m := 0) (u := fun r z => G r z i)
        (hB₁.of_le (by simp)) (by simpa only [zero_add] using hGi) j).continuousOn
  have hGrad : Continuous (fun q : Icc a b × Torus2 =>
      covariantGradientOneForm act (B q.1) (G q.1) q.2) := by
    change Continuous (fun q : Icc a b × Torus2 => WithLp.toLp 2 (fun i => WithLp.toLp 2
      (fun j => covD act (B q.1) j (fun z => G q.1 z i) q.2)))
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => OneFormVal E)).comp (continuous_pi fun i =>
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 => E)).comp (continuous_pi fun j => hGc i j))
  have hu' := isClassicalSolOn_covariantGradientOneForm_forced S act hAct ha hab hb hB hu hG
  have hEnergy := sqrt_integral_timeWeighted_oneForm_forced_energy_le
    (R := fun r y => covariantGradientHeatReaction S act (B r) y)
    (G := fun r y => curvatureGradientForcing S act (B r) y (u r y) +
      covariantGradientOneForm act (B r) (G r) y)
    (oneFormDiagonalAction act) (oneFormDiagonalAction_inner_skew act hskew) hab hB₁
    hR (hForce.add hGrad) hu' hK hKb hKn ht
  have hWi (r : ℝ) (hr : r ∈ Icc a b) (i : Fin 2) :
      ContDiff ℝ 1 ((fun z => covariantGradientOneForm act (B r) (u r) z i) ∘ torusProj) := by
    have h := contDiff_torusLift_slice
      (f := fun r => covariantGradientOneForm act (B r) (u r)) hu'.1 hr
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => OneFormVal E) i).contDiff.comp
      (h.of_le (by simp))
  have hD (r : ℝ) (hr : r ∈ Icc a b) :
      (∫ y, K r y * ∑ i : Fin 2, ∑ j : Fin 2,
        ‖covD (oneFormDiagonalAction act) (B r) j
          (fun z => covariantGradientOneForm act (B r) (u r) z i) y‖ ^ 2) =
      ∫ y, K r y * ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
        ‖covD act (B r) j (fun z => covD act (B r) k (fun w => u r w i) z) y‖ ^ 2 := by
    refine MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun y => congrArg (K r y * ·) ?_)
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact norm_sq_covD_oneFormDiagonalAction act (hWi r hr i) j y
  have hI : (∫ r in a..t, (r - a) * ∫ y, K r y * ∑ i : Fin 2, ∑ j : Fin 2,
        ‖covD (oneFormDiagonalAction act) (B r) j
          (fun z => covariantGradientOneForm act (B r) (u r) z i) y‖ ^ 2) =
      ∫ r in a..t, (r - a) * ∫ y, K r y * ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
        ‖covD act (B r) j (fun z => covD act (B r) k (fun w => u r w i) z) y‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le ht.1] at hr
    exact congrArg ((r - a) * ·) (hD r ⟨hr.1, hr.2.trans ht.2⟩)
  rwa [hI] at hEnergy

namespace Proofs

section WeightedGradientEnergy

open scoped ENNReal

private theorem weightedGradient_slab {a b : ℝ} (hab : a < b) {m : ℕ∞ω}
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {B : ℝ → Torus2 → OneFormVal 𝔤}
    {u : ℝ → Torus2 → OneFormVal E}
    (hB : ContDiffOn ℝ m (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hu : ContDiffOn ℝ (m + 1) (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ m
    (fun p : ℝ × (Fin 2 → ℝ) =>
      covariantGradientOneForm act (B p.1) (u p.1) (torusProj p.2))
      (Icc a b ×ˢ univ) := by
  apply contDiffOn_piLp'
  intro i
  apply contDiffOn_piLp'
  intro j
  exact contDiffOn_covD_torusLift act hab (u := fun r y => u r y i) hB
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i).contDiff.comp_contDiffOn hu) j

private theorem weightedGradient_forcing_slab (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u G : ℝ → Torus2 → OneFormVal E}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hG : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => G p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) =>
      curvatureHeatPotential S act (B p.1) (torusProj p.2) (u p.1 (torusProj p.2)) +
        G p.1 (torusProj p.2)) (Icc a b ×ˢ univ) := by
  refine ContDiffOn.add ?_ hG
  apply contDiffOn_piLp'
  intro i
  have hf (j : Fin 2) : ContDiffOn ℝ 1
      (fun p : ℝ × (Fin 2 → ℝ) => curvature S (B p.1) (torusProj p.2) i j)
      (Icc a b ×ˢ univ) :=
    contDiffOn_curvature_torusLift S hab (m := 1) (hB.of_le (by simp)) i j
  have huv (j : Fin 2) : ContDiffOn ℝ 1
      (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2) j) (Icc a b ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) j).contDiff.comp_contDiffOn
      (hu.of_le (by simp))
  change ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => (2 : ℝ) •
    ∑ j : Fin 2, act (curvature S (B p.1) (torusProj p.2) i j) (u p.1 (torusProj p.2) j))
    (Icc a b ×ˢ univ)
  exact (ContDiffOn.sum fun j _ =>
    (act.toContinuousBilinearMap.contDiff.comp_contDiffOn (hf j)).clm_apply
      (huv j)).const_smul (2 : ℝ)

private theorem weightedGradient_hessian_slab {a b : ℝ} (hab : a < b)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {B : ℝ → Torus2 → OneFormVal 𝔤}
    {u : ℝ → Torus2 → OneFormVal E}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (i j k : Fin 2) :
    Continuous (fun p : Icc a b × Torus2 =>
      covD act (B p.1) j (covD act (B p.1) k (fun w => u p.1 w i)) p.2) := by
  apply continuous_torusLift_slab
    (f := fun r x => covD act (B r) j (covD act (B r) k (fun w => u r w i)) x)
  have hi : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2) i) (Icc a b ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i).contDiff.comp_contDiffOn hu
  have hj := contDiffOn_covD_torusLift act hab (m := (⊤ : ℕ∞))
    (u := fun r y => u r y i) hB (by simpa using hi) k
  exact (contDiffOn_covD_torusLift act hab (m := (⊤ : ℕ∞))
    (u := fun r => covD act (B r) k (fun y => u r y i)) hB (by simpa using hj) j).continuousOn

private noncomputable def weightedGradient_reaction (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤)
    (x : Torus2) (W : OneFormVal (OneFormVal E)) : OneFormVal (OneFormVal E) :=
  WithLp.toLp 2 (fun i => curvatureHeatPotential S act A x (W i))

private theorem weightedGradient_equation_slab (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hAct : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc a b) B) {u P : ℝ → Torus2 → OneFormVal E}
    (hu : IsClassicalSolOn (fun r f y => covLapOneForm act (B r) f y + P r y) (Icc a b) u)
    (hP : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => P p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    IsClassicalSolOn (fun r f y => covLapOneForm (oneFormDiagonalAction act) (B r) f y +
      (weightedGradient_reaction S act (B r) y (covariantGradientOneForm act (B r) (u r) y) +
        covariantGradientOneForm act (B r) (P r) y)) (Icc a b)
      (fun r => covariantGradientOneForm act (B r) (u r)) := by
  let W (r : ℝ) := covariantGradientOneForm act (B r) (u r)
  have hW := weightedGradient_slab hab (m := (⊤ : ℕ∞)) act hB.1 (by simpa using hu.1)
  refine ⟨hW, fun r hr y => ?_⟩
  have hrI := interior_subset hr
  have hBr : ContDiff ℝ 2 (B r ∘ torusProj) :=
    contDiff_torusLift_slice (f := B) (hB.1.of_le (by simp)) hrI
  have hWr : ContDiff ℝ 2 (W r ∘ torusProj) :=
    contDiff_torusLift_slice (f := W) (hW.of_le (by simp)) hrI
  have hPr := contDiff_torusLift_slice (f := P) hP hrI
  apply hasDerivAt_twoIndex_of_components
  intro i j
  let π := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
  let U (r : ℝ) (x : Torus2) := u r x i
  have hU : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => U p.1 (torusProj p.2)) (Icc a b ×ˢ univ) :=
    π.contDiff.comp_contDiffOn hu.1
  have hUr : ContDiff ℝ 3 (U r ∘ torusProj) :=
    contDiff_torusLift_slice (f := U) (hU.of_le (by simp)) hrI
  have hdu (x : Torus2) : HasDerivAt (fun t => U t x)
      (covLap act (B r) (U r) x + P r x i) r := by
    refine (π.hasFDerivAt.comp_hasDerivAt r (hu.2 r hr x)).congr_deriv ?_
    rw [map_add]
    rfl
  have h := hasDerivAt_covD_heat_commutator S act hAct hr (hU.of_le (by simp)) hdu
    (fun k => (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) k).contDiff.comp hBr)
    hUr j y (hB.2 r hr y)
  have hLap := contDiff_covLap_comp_torusProj act (m := 1) hBr hUr
  rw [covD_add_of_differentiable act (B r) (hLap.differentiable (by simp))
    ((π.contDiff.comp hPr).differentiable (by simp)), add_sub_cancel_left] at h
  apply h.congr_deriv
  simp only [PiLp.add_apply]
  rw [covLapOneForm_oneFormDiagonalAction_apply act (hBr.of_le (by norm_num)) hWr]
  change _ + _ + ((2 : ℝ) • (∑ l : Fin 2, act (curvature S (B r) y j l) (W r y i l)) +
    act ((-covDivCurvature S (B r) y) j) (U r y) +
    act (covDivCurvature S (B r) y j) (U r y)) =
      _ + ((2 : ℝ) • (∑ l : Fin 2, act (curvature S (B r) y j l) (W r y i l)) + _)
  simp only [PiLp.neg_apply, map_neg, LinearMap.neg_apply]
  rw [show (fun z => W r z i j) = covD act (B r) j (U r) from rfl,
    show covariantGradientOneForm act (B r) (P r) y i j =
      covD act (B r) j (fun z => P r z i) y from rfl]
  abel

private theorem weightedGradient_continuous_integral {a b : ℝ} {f : ℝ → Torus2 → ℝ}
    (hf : Continuous (fun p : Icc a b × Torus2 => f p.1 p.2)) :
    ContinuousOn (fun r => ∫ y, f r y) (Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun r : Icc a b => ∫ y, f r y)
  simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
    (μ := (volume : Measure Torus2)) (s := univ) (f := fun (r : Icc a b) y => f r y)
    hf isCompact_univ

private theorem weightedGradient_continuous_slice {F : Type*} [TopologicalSpace F]
    {a b r : ℝ} {f : ℝ → Torus2 → F}
    (hf : Continuous (fun p : Icc a b × Torus2 => f p.1 p.2)) (hr : r ∈ Icc a b) :
    Continuous (f r) :=
  hf.comp (continuous_const (y := (⟨r, hr⟩ : Icc a b)) |>.prodMk continuous_id)

private theorem weightedGradient_forcing_work_le (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {A : Torus2 → OneFormVal 𝔤} {W : Torus2 → OneFormVal (OneFormVal E)}
    {P : Torus2 → OneFormVal E} (hA : ContDiff ℝ 1 (A ∘ torusProj))
    (hW : ContDiff ℝ 1 (W ∘ torusProj)) (hP : ContDiff ℝ 1 (P ∘ torusProj)) :
    2 * (∫ y, inner ℝ (W y) (covariantGradientOneForm act A P y)) ≤
      (∫ y, ∑ i : Fin 2, ∑ j : Fin 2, ‖covD act A j (fun z => W z i j) y‖ ^ 2) +
        2 * ∫ y, ‖P y‖ ^ 2 := by
  let P₁ (i : Fin 2) (y : Torus2) := P y i
  let W₁ (i j : Fin 2) (y : Torus2) := W y i j
  let L (i j : Fin 2) (y : Torus2) := inner ℝ (W₁ i j y) (covD act A j (P₁ i) y)
  let N (i j : Fin 2) (y : Torus2) := ‖covD act A j (W₁ i j) y‖ ^ 2
  let H (i : Fin 2) (y : Torus2) := ‖P₁ i y‖ ^ 2
  let π := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E)
  have hP₁ (i : Fin 2) : ContDiff ℝ 1 (P₁ i ∘ torusProj) := (π i).contDiff.comp hP
  have hW₁ (i j : Fin 2) : ContDiff ℝ 1 (W₁ i j ∘ torusProj) :=
    (π j).contDiff.comp
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => OneFormVal E) i).contDiff.comp hW)
  have hCov {v : Torus2 → E} (hv : ContDiff ℝ 1 (v ∘ torusProj)) (j : Fin 2) :
      Continuous (covD act A j v) :=
    continuous_of_continuous_comp_torusProj
      (contDiff_covD_comp_torusProj act (m := 0) (hA.of_le (by simp))
        (by simpa only [zero_add] using hv) j).continuous
  have hLi (i j : Fin 2) : Integrable (L i j) volume :=
    ((continuous_of_continuous_comp_torusProj (hW₁ i j).continuous).inner
      (hCov (hP₁ i) j)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hNi (i j : Fin 2) : Integrable (N i j) volume :=
    ((hCov (hW₁ i j) j).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hPi (i : Fin 2) : Integrable (H i) volume :=
    ((continuous_of_continuous_comp_torusProj (hP₁ i).continuous).norm.pow 2
      |>.integrable_of_hasCompactSupport (.of_compactSpace _))
  have hWork (i j : Fin 2) :
      2 * (∫ y, L i j y) ≤ (∫ y, N i j y) + ∫ y, H i y := by
    have hIB : (∫ y, L i j y) =
        -(∫ y, inner ℝ (covD act A j (W₁ i j) y) (P₁ i y)) := calc
      _ = ∫ y, inner ℝ (covD act A j (P₁ i) y) (W₁ i j y) :=
        integral_congr_ae (Eventually.of_forall fun y => real_inner_comm _ _)
      _ = -(∫ y, inner ℝ (P₁ i y) (covD act A j (W₁ i j) y)) :=
        integral_inner_covD_eq_neg_of_skew act hskew hA (hP₁ i) (hW₁ i j) j
      _ = _ := congrArg Neg.neg
        (integral_congr_ae (Eventually.of_forall fun y => real_inner_comm _ _))
    rw [hIB, ← integral_neg, ← integral_const_mul, ← integral_add (hNi i j) (hPi i)]
    refine integral_mono (((hCov (hW₁ i j) j).inner
      (continuous_of_continuous_comp_torusProj (hP₁ i).continuous)).neg.const_mul 2
        |>.integrable_of_hasCompactSupport (.of_compactSpace _))
      ((hNi i j).add (hPi i)) fun y => ?_
    have h := sq_nonneg ‖covD act A j (W₁ i j) y + P₁ i y‖
    rw [norm_add_sq_real] at h
    change 2 * -inner ℝ (covD act A j (W₁ i j) y) (P₁ i y) ≤
      ‖covD act A j (W₁ i j) y‖ ^ 2 + ‖P₁ i y‖ ^ 2
    linarith only [h]
  have hsum {f : Fin 2 → Fin 2 → Torus2 → ℝ}
      (hf : ∀ i j, Integrable (f i j) volume) :
      (∫ y, ∑ i : Fin 2, ∑ j : Fin 2, f i j y) =
        ∑ i : Fin 2, ∑ j : Fin 2, ∫ y, f i j y := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hf i j))]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hf i j)
  change 2 * (∫ y, inner ℝ (W y) (covariantGradientOneForm act A P y)) ≤
    (∫ y, ∑ i : Fin 2, ∑ j : Fin 2, N i j y) + 2 * ∫ y, ‖P y‖ ^ 2
  simp only [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2]
  change 2 * (∫ y, ∑ i : Fin 2, ∑ j : Fin 2, L i j y) ≤
    (∫ y, ∑ i : Fin 2, ∑ j : Fin 2, N i j y) + 2 * ∫ y, ∑ i : Fin 2, H i y
  rw [hsum hLi, hsum hNi, integral_finsetSum _ (fun i _ => hPi i)]
  simpa only [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, two_nsmul, two_mul] using
    (Finset.sum_le_sum fun (i : Fin 2) (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun (j : Fin 2) (_ : j ∈ Finset.univ) => hWork i j)

/-- TeX L4160–4172, L4202–4210 and L6980–6985. Write the equation as the
componentwise covariant heat equation forced by the entire potential and external
forcing. In the gradient equation the curvature-derivative terms of the commutator
and of the time derivative of the connection cancel by the Yang–Mills equation,
leaving the reaction F∇u and the differentiated forcing. For the constant heat
weight, spatial integration by parts charges only its weighted L² norm. -/
theorem exists_weighted_gradient_energy_of_curvature_forcing_L2_internal
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hAct : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a b : ℝ}, a < b → ∀ {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Icc a b) B →
      ∀ {u G : ℝ → Torus2 → OneFormVal E},
      IsClassicalSolOn (fun r f y => covLapCurv S act (B r) f y + G r y)
        (Icc a b) u →
      ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => G p.1 (torusProj p.2))
        (Icc a b ×ˢ univ) →
      ∀ t ∈ Icc a b,
        Real.sqrt ((t - a) * ∫ y, ‖covariantGradientOneForm act (B t) (u t) y‖ ^ 2) +
        Real.sqrt (∫ r in a..b, (r - a) * ∫ y, ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
          ‖covD act (B r) j (fun z => covD act (B r) k (fun w => u r w i) z) y‖ ^ 2) ≤
        C * ((1 + Real.sqrt (∫ r in a..b, (r - a) *
          (⨆ y : Torus2, ‖curvature S (B r) y 0 1‖) ^ 2)) *
          Real.sqrt (∫ r in a..b, ∫ y, ‖covariantGradientOneForm act (B r) (u r) y‖ ^ 2) +
          Real.sqrt (∫ r in a..b, (r - a) * ∫ y,
            ‖curvatureHeatPotential S act (B r) y (u r y) + G r y‖ ^ 2)) := by
  let c := 8 * ‖act.toContinuousBilinearMap‖
  have hc : 0 ≤ c := mul_nonneg (by norm_num) (ContinuousLinearMap.opNorm_nonneg _)
  refine ⟨8 * (2 + c), by linarith only [hc], ?_⟩
  intro a b hab B hB u G hu hG t ht
  let W (r : ℝ) := covariantGradientOneForm act (B r) (u r)
  let P (r : ℝ) (y : Torus2) := curvatureHeatPotential S act (B r) y (u r y) + G r y
  let R (r : ℝ) (y : Torus2) := weightedGradient_reaction S act (B r) y (W r y)
  let L (r : ℝ) := covariantGradientOneForm act (B r) (P r)
  let F (r : ℝ) := ⨆ y : Torus2, ‖curvature S (B r) y 0 1‖
  let Q (r : ℝ) := ∫ y, ‖W r y‖ ^ 2
  let D (r : ℝ) := ∫ y, ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
    ‖covD act (B r) j (fun z => W r z i k) y‖ ^ 2
  let H (r : ℝ) := ∫ y, ‖P r y‖ ^ 2
  have hP := weightedGradient_forcing_slab S act hab hB.1 hu.1 hG
  have hu' : IsClassicalSolOn (fun r f y => covLapOneForm act (B r) f y + P r y)
      (Icc a b) u := by
    refine ⟨hu.1, fun r hr y => (hu.2 r hr y).congr_deriv ?_⟩
    simp only [P, curvatureHeatPotential_apply, covLapCurv, add_assoc]
  have hEq := weightedGradient_equation_slab S act hAct hab hB hu' hP
  have hFc (i j : Fin 2) : Continuous (fun p : Icc a b × Torus2 => curvature S (B p.1) p.2 i j) :=
    continuous_torusLift_slab (f := fun r y => curvature S (B r) y i j)
      (contDiffOn_curvature_torusLift S hab (m := (⊤ : ℕ∞))
        (by simpa using hB.1) i j).continuousOn
  have hWc : Continuous (fun p : Icc a b × Torus2 => W p.1 p.2) :=
    continuous_torusLift_slab (f := W) hEq.1.continuousOn
  have hLc : Continuous (fun p : Icc a b × Torus2 => L p.1 p.2) :=
    continuous_torusLift_slab (f := L)
      (weightedGradient_slab hab (m := 0) act (hB.1.of_le (by simp))
        (by simpa only [zero_add] using hP)).continuousOn
  have hRc : Continuous (fun p : Icc a b × Torus2 => R p.1 p.2) := by
    have hφ := ((curvatureHeatAction act).continuous.comp
      (continuous_pi fun i => continuous_pi (hFc i))).const_smul (2 : ℝ)
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => OneFormVal E)).comp
      (continuous_pi fun i => hφ.clm_apply
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => OneFormVal E) i).continuous.comp hWc))
  have hQc : ContinuousOn Q (Icc a b) := weightedGradient_continuous_integral (hWc.norm.pow 2)
  have hDc : ContinuousOn D (Icc a b) :=
    weightedGradient_continuous_integral (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
        (weightedGradient_hessian_slab hab act hB.1 hu.1 i j k).norm.pow 2)
  have hPc : Continuous (fun p : Icc a b × Torus2 => P p.1 p.2) :=
    continuous_torusLift_slab (f := P) hP.continuousOn
  have hHc : ContinuousOn H (Icc a b) := weightedGradient_continuous_integral (hPc.norm.pow 2)
  have hFcont : ContinuousOn F (Icc a b) := by
    let K : C(Icc a b × Torus2, 𝔤) := ⟨_, hFc 0 1⟩
    rw [continuousOn_iff_continuous_domRestrict]
    have hNorm (r : Icc a b) : ‖K.curry r‖ = F r :=
      ContinuousMap.norm_eq_iSup_norm (K.curry r)
    change Continuous (fun r : Icc a b => F r)
    simpa only [← hNorm] using K.curry.continuous.norm
  have hQ₀ (r : ℝ) : 0 ≤ Q r := integral_nonneg fun _ => sq_nonneg _
  have hD₀ (r : ℝ) : 0 ≤ D r := integral_nonneg fun _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hH₀ (r : ℝ) : 0 ≤ H r := integral_nonneg fun _ => sq_nonneg _
  have hF₀ (r : ℝ) : 0 ≤ F r := Real.iSup_nonneg fun _ => norm_nonneg _
  have hReact (r : ℝ) (hr : r ∈ Icc a b) :
      (∫ y, inner ℝ (W r y) (R r y)) ≤ (c * F r) * Q r := by
    have hCurv := weightedGradient_continuous_slice
      (f := fun s y => curvature S (B s) y 0 1) (hFc 0 1) hr
    have hbdd : BddAbove (range fun y => ‖curvature S (B r) y 0 1‖) :=
      (isCompact_range hCurv.norm).bddAbove
    rw [← integral_const_mul]
    refine integral_mono
      (((weightedGradient_continuous_slice hWc hr).inner
        (weightedGradient_continuous_slice hRc hr)).integrable_of_hasCompactSupport
          (.of_compactSpace _))
      (((weightedGradient_continuous_slice hWc hr).norm.pow 2).const_mul _
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)) fun y => ?_
    have hRy : ‖R r y‖ ≤ c * F r * ‖W r y‖ := by
      have hcomp (i j : Fin 2) : ‖R r y i j‖ ≤
          4 * ‖act.toContinuousBilinearMap‖ * F r * ‖W r y‖ :=
        norm_curvatureContraction_le_four act _ _
          (fun l => (norm_curvature_le_zero_one S (B r) y j l).trans (le_ciSup hbdd y))
          (fun l => (PiLp.norm_apply_le (W r y i) l).trans (PiLp.norm_apply_le (W r y) i))
      refine (norm_twoIndex_le_of_components ?_ hcomp).trans_eq ?_
      · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (ContinuousLinearMap.opNorm_nonneg _)) (hF₀ r)) (norm_nonneg _)
      · dsimp only [c]
        ring
    exact (real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left hRy (norm_nonneg _)).trans_eq (by ring))
  have hZ (x : Torus2) : flatLap (fun _ : Torus2 => (1 : ℝ)) x = 0 := by
    have hConst (j : Fin 2) (k : ℝ) :
        torusPartial j (fun _ : Torus2 => k) = fun _ => 0 := by
      funext y
      obtain ⟨v, rfl⟩ := torusProj_surjective y
      rw [torusPartial_torusProj (by exact differentiableAt_const k)]
      simp [Function.comp_def]
    simp only [flatLap, hConst, Finset.sum_const_zero]
  have hHessian (r : ℝ) (hr : r ∈ Icc a b) :
      (∫ y, ∑ i : Fin 2, ∑ j : Fin 2, ‖covD act (B r) j (fun z => W r z i j) y‖ ^ 2) ≤
        D r := by
    have hC (i j k : Fin 2) := weightedGradient_continuous_slice
      (f := fun r y => covD act (B r) j (fun z => W r z i k) y)
      (weightedGradient_hessian_slab hab act hB.1 hu.1 i j k) hr
    refine integral_mono
      ((continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (hC i j j).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        continuous_finsetSum _ fun k _ =>
          (hC i j k).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)) fun y => ?_
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    exact Finset.single_le_sum (fun k _ => sq_nonneg
      ‖covD act (B r) j (fun z => W r z i k) y‖) (Finset.mem_univ j)
  have hα : ∀ r ∈ Ioo a b, ∃ e' : ℝ,
      HasDerivAt (fun v => (v - a) * Q v) e' r ∧
        e' + (r - a) * D r ≤ Q r + 2 * (c * (Real.sqrt (r - a) * F r)) *
          Real.sqrt ((r - a) * Q r) * Real.sqrt (Q r) + 2 * ((r - a) * H r) := by
    intro r hr
    have hrI := Ioo_subset_Icc_self hr
    have hBr : ContDiff ℝ 1 (B r ∘ torusProj) :=
      contDiff_torusLift_slice (f := B) (hB.1.of_le (by simp)) hrI
    have hWr : ContDiff ℝ 1 (W r ∘ torusProj) :=
      contDiff_torusLift_slice (f := W) (hEq.1.of_le (by simp)) hrI
    have hPr := contDiff_torusLift_slice (f := P) hP hrI
    have hDsplit : (∫ y, ∑ i : Fin 2, ∑ j : Fin 2,
        ‖covD (oneFormDiagonalAction act) (B r) j (fun z => W r z i) y‖ ^ 2) = D r := by
      apply integral_congr_ae
      filter_upwards with y
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      exact norm_sq_covD_oneFormDiagonalAction act
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => OneFormVal E) i).contDiff.comp hWr) j y
    have hEnergy := hasDerivAt_integral_weighted_oneForm_norm_sq_forced
      (oneFormDiagonalAction act) (oneFormDiagonalAction_inner_skew act hskew) hab
      (hB.1.of_le (by simp)) (R := fun _ _ => 0) continuous_const (hRc.add hLc)
      (by simpa only [zero_apply, add_zero, add_assoc] using hEq)
      (K := fun _ _ => 1) contDiffOn_const
      (fun v _ y => by simpa only [hZ, neg_zero] using (hasDerivAt_const v (1 : ℝ))) hr
    simp only [one_mul, zero_apply, inner_zero_right, integral_zero,
      mul_zero, zero_add] at hEnergy
    rw [hDsplit] at hEnergy
    have hPair : (∫ y, inner ℝ (W r y) (R r y + L r y)) =
        (∫ y, inner ℝ (W r y) (R r y)) + ∫ y, inner ℝ (W r y) (L r y) := by
      simp only [inner_add_right]
      exact integral_add
        (((weightedGradient_continuous_slice hWc hrI).inner
          (weightedGradient_continuous_slice hRc hrI)).integrable_of_hasCompactSupport
            (.of_compactSpace _))
        (((weightedGradient_continuous_slice hWc hrI).inner
          (weightedGradient_continuous_slice hLc hrI)).integrable_of_hasCompactSupport
            (.of_compactSpace _))
    rw [hPair] at hEnergy
    refine ⟨_, ((hasDerivAt_id' r).sub_const a).mul hEnergy, ?_⟩
    have hτ : 0 ≤ r - a := sub_nonneg.mpr hr.1.le
    have hForce : 2 * (∫ y, inner ℝ (W r y) (L r y)) ≤ D r + 2 * H r :=
      (weightedGradient_forcing_work_le act hskew hBr hWr hPr).trans
        (add_le_add (hHessian r hrI) le_rfl)
    have hRwork := hReact r hrI
    have hp : (c * (Real.sqrt (r - a) * F r)) * Real.sqrt ((r - a) * Q r) *
        Real.sqrt (Q r) = (r - a) * ((c * F r) * Q r) := by
      rw [Real.sqrt_mul hτ]
      linear_combination
        (c * F r * (Real.sqrt (Q r)) ^ 2) * Real.sq_sqrt hτ +
          ((r - a) * c * F r) * Real.sq_sqrt (hQ₀ r)
    rw [show 2 * (c * (Real.sqrt (r - a) * F r)) * Real.sqrt ((r - a) * Q r) *
        Real.sqrt (Q r) = 2 * ((r - a) * ((c * F r) * Q r)) by linear_combination 2 * hp]
    change 1 * Q r + (r - a) * (2 * ((∫ y, inner ℝ (W r y) (R r y)) +
        ∫ y, inner ℝ (W r y) (L r y)) - 2 * D r) + (r - a) * D r ≤ _
    have hWork : 2 * ((∫ y, inner ℝ (W r y) (R r y)) + ∫ y, inner ℝ (W r y) (L r y)) -
        2 * D r ≤ 2 * ((c * F r) * Q r) - D r + 2 * H r := by
      linarith only [hRwork, hForce]
    nlinarith only [mul_le_mul_of_nonneg_left hWork hτ]
  have h := sqrt_energy_sup_add_dissipation_of_mixed_work_internal hab
    (e := fun r => (r - a) * Q r) (d := fun r => (r - a) * D r)
    (f := fun r => c * (Real.sqrt (r - a) * F r)) (h := fun r => 2 * ((r - a) * H r))
    ((continuousOn_id.sub continuousOn_const).mul hQc)
    ((continuousOn_id.sub continuousOn_const).mul hDc) hQc
    (((Real.continuous_sqrt.comp_continuousOn
      (continuousOn_id.sub continuousOn_const)).mul hFcont).const_mul c)
    (((continuousOn_id.sub continuousOn_const).mul hHc).const_mul 2)
    (fun r hr => mul_nonneg (sub_nonneg.mpr hr.1) (hQ₀ r))
    (fun r hr => mul_nonneg (sub_nonneg.mpr hr.1) (hD₀ r)) (fun r _ => hQ₀ r)
    (fun r _ => mul_nonneg hc (mul_nonneg (Real.sqrt_nonneg _) (hF₀ r)))
    (fun r hr => mul_nonneg zero_le_two (mul_nonneg (sub_nonneg.mpr hr.1) (hH₀ r)))
    hα t ht
  change Real.sqrt ((t - a) * Q t) + Real.sqrt (∫ r in a..b, (r - a) * D r) ≤
    8 * (2 + c) * ((1 + Real.sqrt (∫ r in a..b, (r - a) * F r ^ 2)) *
      Real.sqrt (∫ r in a..b, Q r) + Real.sqrt (∫ r in a..b, (r - a) * H r))
  have hFc2 : (∫ r in a..b, (c * (Real.sqrt (r - a) * F r)) ^ 2) =
      c ^ 2 * ∫ r in a..b, (r - a) * F r ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hab.le] at hr
    rw [mul_pow c, mul_pow (Real.sqrt (r - a)), Real.sq_sqrt (sub_nonneg.mpr hr.1)]
  simp only [sub_self, zero_mul, Real.sqrt_zero, zero_add] at h
  rw [hFc2, intervalIntegral.integral_const_mul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq hc, Real.sqrt_mul zero_le_two] at h
  rw [mul_assoc (8 : ℝ), mul_add (2 + c)]
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num : (0 : ℝ) ≤ 8))
  · rw [← mul_assoc (2 + c)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    nlinarith only [hc, Real.sqrt_nonneg (∫ r in a..b, (r - a) * F r ^ 2)]
  · refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have h₂ : Real.sqrt 2 ≤ 2 := by
      calc
        Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 2 := Real.sqrt_sq zero_le_two
    linarith only [hc, h₂]

private theorem weightedGradient_ofReal_spatial_integral {a b r : ℝ}
    {f : ℝ → Torus2 → ℝ} (hf : Continuous (fun p : Icc a b × Torus2 => f p.1 p.2))
    (hn : ∀ y, 0 ≤ f r y) (hr : r ∈ Icc a b) :
    ENNReal.ofReal (∫ y, f r y) = ∫⁻ y, ENNReal.ofReal (f r y) :=
  ofReal_integral_eq_lintegral_ofReal
    ((weightedGradient_continuous_slice hf hr).integrable_of_hasCompactSupport (.of_compactSpace _))
    (Eventually.of_forall hn)

private theorem weightedGradient_ofReal_time_integral {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → Torus2 → ℝ} (hf : Continuous (fun p : Icc a b × Torus2 => f p.1 p.2))
    (hn : ∀ r y, 0 ≤ f r y) {w : ℝ → ℝ} (hw : ContinuousOn w (Icc a b))
    (hwn : ∀ r ∈ Icc a b, 0 ≤ w r) :
    ENNReal.ofReal (∫ r in a..b, w r * ∫ y, f r y) =
      ∫⁻ r in Ioc a b, ENNReal.ofReal (w r) * ∫⁻ y, ENNReal.ofReal (f r y) := by
  have hi : IntervalIntegrable (fun r => w r * ∫ y, f r y) volume a b :=
    (hw.mul (weightedGradient_continuous_integral hf)).intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_of_le hab, ofReal_integral_eq_lintegral_ofReal hi.1
    (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr =>
      mul_nonneg (hwn r (Ioc_subset_Icc_self hr)) (integral_nonneg (hn r)))]
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro r hr
  change ENNReal.ofReal (w r * ∫ y, f r y) =
    ENNReal.ofReal (w r) * ∫⁻ y, ENNReal.ofReal (f r y)
  rw [ENNReal.ofReal_mul (hwn r (Ioc_subset_Icc_self hr)),
    weightedGradient_ofReal_spatial_integral hf (hn r) (Ioc_subset_Icc_self hr)]

private theorem weightedGradient_curvature_le_curvNorm (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {a b : ℝ} (hab : a ≤ b) :
    ENNReal.ofReal (Real.sqrt (∫ r in a..b, (r - a) *
      (⨆ y : Torus2, ‖curvature S (B r) y 0 1‖) ^ 2)) ≤
      curvNorm S B (fun r => curvature S (B r)) a b 0 := by
  let F (r : ℝ) := ⨆ y : Torus2, ‖curvature S (B r) y 0 1‖
  let P (r : ℝ) := weightedTwoFormSup S B (fun r => curvature S (B r)) [] (1 / 2) a r
  have hn (r : ℝ) (hr : r ∈ Icc a b) : 0 ≤ (r - a) * F r ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hr.1) (sq_nonneg _)
  change ENNReal.ofReal (Real.sqrt (∫ r in a..b, (r - a) * F r ^ 2)) ≤ _
  have hInt : 0 ≤ ∫ r in a..b, (r - a) * F r ^ 2 :=
    intervalIntegral.integral_nonneg hab hn
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hInt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine (ENNReal.rpow_le_rpow ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
    (show (∫⁻ r in Icc a b, P r ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ _ from ?_)
  · refine (ofReal_intervalIntegral_le_lintegral hab fun r hr =>
      hn r (Ioc_subset_Icc_self hr)).trans (setLIntegral_mono' measurableSet_Icc fun r hr => ?_)
    have hr₀ : 0 ≤ r - a := sub_nonneg.mpr hr.1
    have hF : 0 ≤ F r := Real.iSup_nonneg fun _ => norm_nonneg _
    have hP : ENNReal.ofReal (Real.sqrt (r - a) * F r) ≤ P r := by
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow]
      exact mul_le_mul' le_rfl (ofReal_iSup_norm_curvature01_le_iSup_twoFormNorm S (B r))
    rw [show (r - a) * F r ^ 2 = (Real.sqrt (r - a) * F r) ^ 2 by
      rw [mul_pow, Real.sq_sqrt hr₀], ENNReal.ofReal_pow
      (mul_nonneg (Real.sqrt_nonneg _) hF), ENNReal.rpow_two]
    exact pow_le_pow_left' hP 2
  · simp only [P, curvNorm, Finset.sum_range_one, covariantDerivativeWords, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_zero, zero_add, zero_div]
    exact le_self_add

/-- TeX L4160–4172 and L6967–6986. Restart the positive-slab weighted estimate
with weight r minus the start time, which vanishes at the start, so no initial
trace enters. Let that start decrease to zero and use nonnegative time integrals
for the dissipation. -/
theorem exists_rough_start_weighted_gradient_energy_internal
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hAct : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T : ℝ}, 0 < T → ∀ {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Ioc 0 T) B →
      ∀ {u G : ℝ → Torus2 → OneFormVal E},
      IsClassicalSolOn (fun r f y => covLapCurv S act (B r) f y + G r y)
        (Ioc 0 T) u →
      ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => G p.1 (torusProj p.2))
        (Ioc 0 T ×ˢ univ) →
      let A (r : ℝ) :=
        ∫⁻ y, ENNReal.ofReal (‖covariantGradientOneForm act (B r) (u r) y‖ ^ 2)
      let D (r : ℝ) :=
        ∫⁻ y, ENNReal.ofReal (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
          ‖covD act (B r) j (fun z => covD act (B r) k (fun w => u r w i) z) y‖ ^ 2)
      let H (r : ℝ) :=
        ∫⁻ y, ENNReal.ofReal (‖curvatureHeatPotential S act (B r) y (u r y) + G r y‖ ^ 2)
      ∀ t ∈ Ioc 0 T,
        (ENNReal.ofReal t * A t) ^ (1 / 2 : ℝ) +
          (∫⁻ r in Ioc 0 T, ENNReal.ofReal r * D r) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal C * ((1 + curvNorm S B (fun r => curvature S (B r)) 0 T 0) *
          (∫⁻ r in Ioc 0 T, A r) ^ (1 / 2 : ℝ) +
          (∫⁻ r in Ioc 0 T, ENNReal.ofReal r * H r) ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC, hEst⟩ :=
    exists_weighted_gradient_energy_of_curvature_forcing_L2_internal S act hAct hskew
  refine ⟨C, hC, ?_⟩
  intro T hT B hB u G hu hG
  dsimp only
  intro t ht
  let W (r : ℝ) := covariantGradientOneForm act (B r) (u r)
  let P (r : ℝ) (y : Torus2) := curvatureHeatPotential S act (B r) y (u r y) + G r y
  let Q₀ (r : ℝ) (y : Torus2) := ‖W r y‖ ^ 2
  let D₀ (r : ℝ) (y : Torus2) := ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
    ‖covD act (B r) j (fun z => W r z i k) y‖ ^ 2
  let H₀ (r : ℝ) (y : Torus2) := ‖P r y‖ ^ 2
  let A (r : ℝ) := ∫⁻ y, ENNReal.ofReal (Q₀ r y)
  let D (r : ℝ) := ∫⁻ y, ENNReal.ofReal (D₀ r y)
  let H (r : ℝ) := ∫⁻ y, ENNReal.ofReal (H₀ r y)
  let F (r : ℝ) := ⨆ y : Torus2, ‖curvature S (B r) y 0 1‖
  let K := curvNorm S B (fun r => curvature S (B r)) 0 T 0
  let R := ENNReal.ofReal C * ((1 + K) * (∫⁻ r in Ioc 0 T, A r) ^ (1 / 2 : ℝ) +
    (∫⁻ r in Ioc 0 T, ENNReal.ofReal r * H r) ^ (1 / 2 : ℝ))
  change (ENNReal.ofReal t * A t) ^ (1 / 2 : ℝ) +
    (∫⁻ r in Ioc 0 T, ENNReal.ofReal r * D r) ^ (1 / 2 : ℝ) ≤ R
  let s (m : ℕ) := t / ((m : ℝ) + 2)
  have hs (m : ℕ) : 0 < s m := div_pos ht.1 (by positivity)
  have hst (m : ℕ) : s m < t := div_lt_self ht.1 (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hsT (m : ℕ) : s m < T := (hst m).trans_le ht.2
  have hsMono : Antitone s := fun m n hmn =>
    div_le_div_of_nonneg_left ht.1.le (by positivity)
      (add_le_add (Nat.cast_le.mpr hmn) le_rfl)
  have hsLim : Tendsto s atTop (𝓝 0) := by
    simpa only [s, Nat.cast_add, Nat.cast_ofNat, Function.comp_def] using
      (tendsto_const_div_atTop_nhds_zero_nat t).comp (tendsto_add_atTop_nat 2)
  have hsub (m : ℕ) : Icc (s m) T ⊆ Ioc 0 T :=
    fun _ hr => ⟨(hs m).trans_le hr.1, hr.2⟩
  have hBs (m : ℕ) : IsYMFlowOn S (Icc (s m) T) B :=
    ⟨hB.1.mono (prod_mono (hsub m) Subset.rfl),
      fun r hr => hB.2 r (interior_mono (hsub m) hr)⟩
  have hUs (m : ℕ) : IsClassicalSolOn (fun r f y => covLapCurv S act (B r) f y + G r y)
      (Icc (s m) T) u :=
    ⟨hu.1.mono (prod_mono (hsub m) Subset.rfl),
      fun r hr => hu.2 r (interior_mono (hsub m) hr)⟩
  have hGs (m : ℕ) := hG.mono (prod_mono (hsub m) Subset.rfl)
  have hQc (m : ℕ) : Continuous (fun p : Icc (s m) T × Torus2 => Q₀ p.1 p.2) :=
    (continuous_torusLift_slab (f := W) (weightedGradient_slab (hsT m) (m := (⊤ : ℕ∞)) act
      (hBs m).1 (by simpa using (hUs m).1)).continuousOn).norm.pow 2
  have hDc (m : ℕ) : Continuous (fun p : Icc (s m) T × Torus2 => D₀ p.1 p.2) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun k _ =>
        (weightedGradient_hessian_slab (hsT m) act (hBs m).1 (hUs m).1 i j k).norm.pow 2
  have hHc (m : ℕ) : Continuous (fun p : Icc (s m) T × Torus2 => H₀ p.1 p.2) :=
    (continuous_torusLift_slab (f := P)
      (weightedGradient_forcing_slab S act (hsT m) (hBs m).1 (hUs m).1
        (hGs m)).continuousOn).norm.pow 2
  have hQ₀ (r : ℝ) (y : Torus2) : 0 ≤ Q₀ r y := sq_nonneg _
  have hD₀ (r : ℝ) (y : Torus2) : 0 ≤ D₀ r y :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hH₀ (r : ℝ) (y : Torus2) : 0 ≤ H₀ r y := sq_nonneg _
  let J (m : ℕ) := ∫⁻ r in Ioc (s m) T, ENNReal.ofReal (r - s m) * D r
  have hEst' (m : ℕ) : (ENNReal.ofReal (t - s m) * A t) ^ (1 / 2 : ℝ) +
      (J m) ^ (1 / 2 : ℝ) ≤ R := by
    have ht' : t ∈ Icc (s m) T := ⟨(hst m).le, ht.2⟩
    have h := hEst (hsT m) (hBs m) (hUs m) (hGs m) t ht'
    let q := ∫ r in s m..T, ∫ y, Q₀ r y
    let d := ∫ r in s m..T, (r - s m) * ∫ y, D₀ r y
    let p := ∫ r in s m..T, (r - s m) * ∫ y, H₀ r y
    let k := ∫ r in s m..T, (r - s m) * F r ^ 2
    let e := (t - s m) * ∫ y, Q₀ t y
    change Real.sqrt e + Real.sqrt d ≤ C * ((1 + Real.sqrt k) * Real.sqrt q + Real.sqrt p) at h
    have hw : ContinuousOn (fun r => r - s m) (Icc (s m) T) :=
      continuousOn_id.sub continuousOn_const
    have hwn (r : ℝ) (hr : r ∈ Icc (s m) T) : 0 ≤ r - s m := sub_nonneg.mpr hr.1
    have hq : ENNReal.ofReal q = ∫⁻ r in Ioc (s m) T, A r := by
      simpa only [one_mul, ENNReal.ofReal_one] using
        (weightedGradient_ofReal_time_integral (hsT m).le (hQc m) hQ₀
          (w := fun _ => 1) continuousOn_const (fun _ _ => zero_le_one))
    have hd : ENNReal.ofReal d = J m :=
      weightedGradient_ofReal_time_integral (hsT m).le (hDc m) hD₀ hw hwn
    have hp : ENNReal.ofReal p = ∫⁻ r in Ioc (s m) T, ENNReal.ofReal (r - s m) * H r :=
      weightedGradient_ofReal_time_integral (hsT m).le (hHc m) hH₀ hw hwn
    have he : ENNReal.ofReal e = ENNReal.ofReal (t - s m) * A t := by
      rw [show e = (t - s m) * ∫ y, Q₀ t y from rfl, ENNReal.ofReal_mul (hwn t ht'),
        weightedGradient_ofReal_spatial_integral (hQc m) (hQ₀ t) ht']
    have hSqrt {x : ℝ} (hx : 0 ≤ x) :
        ENNReal.ofReal (Real.sqrt x) = ENNReal.ofReal x ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hx (by norm_num)]
    have hS (f : ℝ → ℝ) (hf : ∀ r ∈ Icc (s m) T, 0 ≤ f r) :
        0 ≤ ∫ r in s m..T, f r := intervalIntegral.integral_nonneg (hsT m).le hf
    have hsqrtq := hSqrt (x := q) (hS _ fun r _ => integral_nonneg (hQ₀ r))
    have hsqrtd := hSqrt (x := d)
      (hS _ fun r hr => mul_nonneg (hwn r hr) (integral_nonneg (hD₀ r)))
    have hsqrtp := hSqrt (x := p)
      (hS _ fun r hr => mul_nonneg (hwn r hr) (integral_nonneg (hH₀ r)))
    have hsqrte := hSqrt (x := e) (mul_nonneg (hwn t ht') (integral_nonneg (hQ₀ t)))
    have hLift := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsqrte, hsqrtd, he, hd,
      ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add (by positivity) (Real.sqrt_nonneg _),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one (Real.sqrt_nonneg _),
      ENNReal.ofReal_one, hsqrtq, hsqrtp, hq, hp] at hLift
    have hK : ENNReal.ofReal (Real.sqrt k) ≤ K :=
      (weightedGradient_curvature_le_curvNorm S B (hsT m).le).trans
        (curvNorm_mono_interval S B _ (hs m).le le_rfl 0)
    have hsub' : Ioc (s m) T ⊆ Ioc 0 T := Ioc_subset_Ioc_left (hs m).le
    have hPh : (∫⁻ r in Ioc (s m) T, ENNReal.ofReal (r - s m) * H r) ≤
        ∫⁻ r in Ioc 0 T, ENNReal.ofReal r * H r :=
      (lintegral_mono fun r =>
        mul_le_mul' (ENNReal.ofReal_le_ofReal (sub_le_self r (hs m).le)) le_rfl).trans
          (lintegral_mono_set hsub')
    exact hLift.trans (mul_le_mul' le_rfl
      (add_le_add (mul_le_mul' (add_le_add le_rfl hK)
        (ENNReal.rpow_le_rpow (lintegral_mono_set hsub') (by norm_num)))
        (ENNReal.rpow_le_rpow hPh (by norm_num))))
  -- Monotone convergence for the extended nonnegative dissipation.
  classical
  let g (m : ℕ) := (Ioc (s m) T).indicator (fun r => ENNReal.ofReal (r - s m) * D r)
  have hgMeas (m : ℕ) : Measurable (g m) := by
    have hgC : ContinuousOn (fun r => ENNReal.ofReal (r - s m) * D r) (Icc (s m) T) := by
      have hc : ContinuousOn (fun r => (r - s m) * ∫ y, D₀ r y) (Icc (s m) T) :=
        (continuousOn_id.sub continuousOn_const).mul
          (weightedGradient_continuous_integral (hDc m))
      apply (ENNReal.continuous_ofReal.comp_continuousOn hc).congr
      intro r hr
      change ENNReal.ofReal (r - s m) * D r = ENNReal.ofReal ((r - s m) * ∫ y, D₀ r y)
      rw [ENNReal.ofReal_mul (sub_nonneg.mpr hr.1),
        weightedGradient_ofReal_spatial_integral (hDc m) (hD₀ r) hr]
    have hz : ContinuousOn (0 : ℝ → ℝ≥0∞) (Ioc (s m) T)ᶜ := continuousOn_const
    simpa only [g, piecewise_eq_indicator] using
      (hgC.mono Ioc_subset_Icc_self).measurable_piecewise hz measurableSet_Ioc
  have hgMono : Monotone g := by
    intro m n hmn r
    by_cases hr : r ∈ Ioc (s m) T
    · have hr' := Ioc_subset_Ioc_left (hsMono hmn) hr
      exact show g m r ≤ g n r by
        simp only [g, indicator_of_mem hr, indicator_of_mem hr']
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal
          (sub_le_sub_left (hsMono hmn) r)) le_rfl
    · simp only [g, indicator_of_notMem hr, zero_le]
  have hWeight (r : ℝ) :
      Tendsto (fun m => ENNReal.ofReal (r - s m)) atTop (𝓝 (ENNReal.ofReal r)) := by
    have h := (tendsto_const_nhds (x := r)).sub hsLim
    simpa only [sub_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto (r - 0)).comp h
  have hgSup (r : ℝ) :
      (⨆ m, g m r) = (Ioc 0 T).indicator (fun r => ENNReal.ofReal r * D r) r := by
    by_cases hr : r ∈ Ioc 0 T
    · have hmem : ∀ᶠ m in atTop, r ∈ Ioc (s m) T :=
        (hsLim.eventually (gt_mem_nhds hr.1)).mono fun _ h => ⟨h, hr.2⟩
      have heq : (fun m => g m r) =ᶠ[atTop] fun m => ENNReal.ofReal (r - s m) * D r :=
        hmem.mono fun m hm => indicator_of_mem hm _
      rw [indicator_of_mem hr]
      exact iSup_eq_of_tendsto (fun _ _ hmn => hgMono hmn r)
        ((ENNReal.Tendsto.mul_const (b := D r) (hWeight r)
          (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr hr.1)))).congr' heq.symm)
    · simp only [indicator_of_notMem hr]
      exact le_antisymm (iSup_le fun m => le_of_eq (indicator_of_notMem (fun h =>
        hr (hsub m (Ioc_subset_Icc_self h))) _)) zero_le
  have hJ : (⨆ m, J m) = ∫⁻ r in Ioc 0 T, ENNReal.ofReal r * D r := by
    have hInt (m : ℕ) : J m = ∫⁻ r, g m r := (lintegral_indicator measurableSet_Ioc _).symm
    simp_rw [hInt]
    rw [← lintegral_iSup hgMeas hgMono]
    simp_rw [hgSup]
    exact lintegral_indicator measurableSet_Ioc _
  have hJMono : Monotone J := fun _ _ hmn => by
    unfold J
    refine (lintegral_mono fun r =>
      mul_le_mul' (ENNReal.ofReal_le_ofReal (sub_le_sub_left (hsMono hmn) r)) le_rfl).trans ?_
    exact lintegral_mono_set (Ioc_subset_Ioc_left (hsMono hmn))
  let Z (m : ℕ) := ENNReal.ofReal (t - s m) * A t
  have hZM : Monotone Z := fun _ _ hmn =>
    mul_le_mul' (ENNReal.ofReal_le_ofReal (sub_le_sub_left (hsMono hmn) t)) le_rfl
  have hZ : (⨆ m, Z m) = ENNReal.ofReal t * A t :=
    iSup_eq_of_tendsto hZM (ENNReal.Tendsto.mul_const (hWeight t)
      (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr ht.1))))
  rw [← hZ, ← hJ, ENNReal.iSup_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.iSup_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.iSup_add_iSup_of_monotone
      (fun _ _ hmn => ENNReal.rpow_le_rpow (hZM hmn) (by norm_num))
      (fun _ _ hmn => ENNReal.rpow_le_rpow (hJMono hmn) (by norm_num))]
  exact iSup_le hEst'

end WeightedGradientEnergy

end Proofs

end YangMillsGlobal

end
