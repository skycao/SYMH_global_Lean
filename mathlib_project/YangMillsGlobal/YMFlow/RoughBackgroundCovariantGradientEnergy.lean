module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import YangMillsGlobal.Frozen.Heat.CovLapOneForm
public import YangMillsGlobal.Frozen.Heat.IsClassicalSolOn
public import YangMillsGlobal.Heat.ForcedCurvatureEnergy
public import YangMillsGlobal.Heat.HigherCovariantCommutation
public import YangMillsGlobal.YMFlow.RoughBackgroundCovariantForcedHessian

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # The differentiated forced one-form equation over the gradient carrier

Order-one specialization data for `Yang-Mills_Global.tex` L4656–4682: the
covariant gradient of a forced curvature-coupled one-form solves a forced
one-form heat equation over `OneFormVal E`, with the diagonal connection, an
explicit bounded curvature reaction, and the exact force `∇F·u + ∇G`. No
second derivative of `G` is needed for the time-weighted gradient energy. -/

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
        simp only [PiLp.toLp_apply, PiLp.add_apply, curvatureContraction, map_add,
          Finset.sum_add_distrib, smul_add]
        abel
      map_smul' := fun c W => by
        apply PiLp.ext
        intro i
        apply PiLp.ext
        intro j
        simp only [PiLp.toLp_apply, PiLp.smul_apply, RingHom.id_apply, curvatureContraction,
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
      show Continuous (fun q : Icc a b × Torus2 =>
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

end YangMillsGlobal

end
