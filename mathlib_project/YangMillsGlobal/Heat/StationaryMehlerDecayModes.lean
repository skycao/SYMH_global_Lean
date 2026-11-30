/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryComparison
public import Mathlib.Analysis.InnerProductSpace.Trace

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Spectral decomposition of the curvature Mehler quadratic trace -/

public section

open scoped InnerProductSpace NNReal

namespace YangMillsGlobal.Proofs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem trace_adjoint_comp_rotBlock_eq_sum_inner
    [CompleteSpace (OneFormVal E)] {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ (OneFormVal E))
    (T : E →ₗ[ℝ] E) (A : OneFormVal E →L[ℝ] OneFormVal E) :
    LinearMap.trace ℝ (OneFormVal E)
        (A.adjoint.comp ((rotBlockLin T).toContinuousLinearMap.comp A)).toLinearMap =
      ∑ i, inner ℝ (A (e i)) (rotBlock T (A (e i))) := by
  rw [LinearMap.trace_eq_sum_inner _ e]
  refine Finset.sum_congr rfl fun i _ => ?_
  change inner ℝ (e i) (A.adjoint (rotBlock T (A (e i)))) = _
  exact A.adjoint_inner_right _ _

/-- The cutoff Mehler quadratic trace has the spectral sum in TeX
lines 12748–12802 in any orthonormal basis. The eigenvalue sign is retained. -/
theorem sum_inner_stationaryMehlerF_rotBlock_eq_modes
    {T : E →ₗ[ℝ] E} (hT : ∀ u v : E, inner ℝ (T u) v = -inner ℝ u (T v))
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (OneFormVal E))
    (χ τ : ℝ) (x : Fin 2 → ℝ) :
    let A := χ • stationaryMehlerF T hT τ x
    (∑ i, inner ℝ (A (e i)) (rotBlock T (A (e i)))) =
      ∑ i, rotEigVal T hT i *
        (χ * (Real.exp (2 * rotEigVal T hT i * τ) * mehlerKernel (rotEigVal T hT i) τ x)) ^ 2 := by
  let : CompleteSpace (OneFormVal E) := FiniteDimensional.complete ℝ (OneFormVal E)
  let A := χ • stationaryMehlerF T hT τ x
  change (∑ i, inner ℝ (A (e i)) (rotBlock T (A (e i)))) = _
  rw [← trace_adjoint_comp_rotBlock_eq_sum_inner e T A,
    trace_adjoint_comp_rotBlock_eq_sum_inner (rotEigBasis T hT) T A]
  refine Finset.sum_congr rfl fun i _ => ?_
  let b := rotEigBasis T hT i
  let ν := rotEigVal T hT i
  let c := χ * (Real.exp (2 * ν * τ) * mehlerKernel ν τ x)
  have hAb : A b = c • b := by
    dsimp only [A, b, c, ν]
    rw [smul_apply, stationaryMehlerF_rotEigBasis, smul_smul]
  have hb : inner ℝ b b = 1 := by
    rw [real_inner_self_eq_norm_sq, (rotEigBasis T hT).orthonormal.norm_eq_one i, one_pow]
  change inner ℝ (A b) (rotBlock T (A b)) = ν * c ^ 2
  rw [hAb, rotBlock_smul_rotEigBasis hT, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, hb]
  ring

/-- Every eigenvalue of the curvature block occurs with its opposite sign. -/
theorem exists_rotEigVal_eq_neg
    {T : E →ₗ[ℝ] E} (hT : ∀ u v : E, inner ℝ (T u) v = -inner ℝ u (T v))
    (i : Fin (Module.finrank ℝ (OneFormVal E))) :
    ∃ j, rotEigVal T hT j = -rotEigVal T hT i := by
  let e := rotEigBasis T hT
  let u := e i
  let ν := rotEigVal T hT i
  let v := blockPair (u 0) (-(u 1))
  have h₀ : T (u 1) = ν • u 0 := by
    have h := congrArg (fun w : OneFormVal E => w 0) (rotBlock_rotEigBasis hT i)
    simpa only [rotBlock_apply_zero, PiLp.smul_apply] using h
  have h₁ : -(T (u 0)) = ν • u 1 := by
    have h := congrArg (fun w : OneFormVal E => w 1) (rotBlock_rotEigBasis hT i)
    simpa only [rotBlock_apply_one, PiLp.smul_apply] using h
  have hFlip : rotBlock T v = (-ν) • v := by
    apply PiLp.ext
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [PiLp.smul_apply, rotBlock_apply_zero]
      dsimp only [v]
      rw [blockPair_apply_zero, blockPair_apply_one, map_neg, h₀, neg_smul]
    · rw [PiLp.smul_apply, rotBlock_apply_one]
      dsimp only [v]
      rw [blockPair_apply_zero, blockPair_apply_one, h₁, smul_neg, neg_smul, neg_neg]
  have hv : v ≠ 0 := by
    intro h
    apply e.orthonormal.ne_zero i
    apply PiLp.ext
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simpa only [v, blockPair_apply_zero, PiLp.zero_apply] using
        congrArg (fun w : OneFormVal E => w 0) h
    · have hneg : -(u 1) = 0 := by
        simpa only [v, blockPair_apply_one, PiLp.zero_apply] using
          congrArg (fun w : OneFormVal E => w 1) h
      exact neg_eq_zero.mp hneg
  obtain ⟨j, hj⟩ : ∃ j, inner ℝ (e j) v ≠ 0 := by
    by_contra! h
    apply hv
    simpa only [h, zero_smul, Finset.sum_const_zero] using (e.sum_repr' v).symm
  have h := isSymmetric_rotBlockLin hT (e j) v
  change inner ℝ (rotBlock T (e j)) v = inner ℝ (e j) (rotBlock T v) at h
  rw [show rotBlock T (e j) = rotEigVal T hT j • e j from rotBlock_rotEigBasis hT j,
    hFlip, real_inner_smul_left, real_inner_smul_right] at h
  exact ⟨j, mul_right_cancel₀ hj h⟩

omit [FiniteDimensional ℝ E] in
private theorem norm_blockPair_zero_left (u : E) : ‖blockPair (0 : E) u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, blockPair_apply_zero, blockPair_apply_one]
  simp

omit [FiniteDimensional ℝ E] in
private theorem norm_blockPair_zero_right (u : E) : ‖blockPair u (0 : E)‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, blockPair_apply_zero, blockPair_apply_one]
  simp

/-- The positive maximum of the curvature-block spectrum is the norm of
the underlying skew operator, as in TeX line 12752. -/
theorem exists_rotEigVal_eq_opNorm
    {T : E →ₗ[ℝ] E} (hT : ∀ u v : E, inner ℝ (T u) v = -inner ℝ u (T v))
    (hn : 0 < ‖T.toContinuousLinearMap‖) :
    ∃ i, rotEigVal T hT i = ‖T.toContinuousLinearMap‖ := by
  classical
  let e := rotEigBasis T hT
  let ν := rotEigVal T hT
  let m : ℝ≥0 := Finset.univ.sup fun i => |ν i|.toNNReal
  have hm (i : Fin (Module.finrank ℝ (OneFormVal E))) : |ν i| ≤ (m : ℝ) := by
    have h : |ν i|.toNNReal ≤ m := Finset.le_sup (f := fun j => |ν j|.toNNReal) (Finset.mem_univ i)
    simpa only [Real.coe_toNNReal _ (abs_nonneg _)] using (NNReal.coe_le_coe.2 h)
  have hBlock (w : OneFormVal E) : ‖rotBlock T w‖ ≤ (m : ℝ) * ‖w‖ := by
    have hEq : rotBlock T w = ∑ i, ν i • (inner ℝ (e i) w • e i) := by
      conv_lhs => rw [← e.sum_repr' w]
      rw [rotBlock_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [rotBlock_smul, rotBlock_rotEigBasis hT, smul_comm]
    rw [hEq]
    exact norm_spectral_apply_le e ν m.coe_nonneg hm w
  have hUpper : ‖T.toContinuousLinearMap‖ ≤ (m : ℝ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ m.coe_nonneg
    intro u
    have hEq : rotBlock T (blockPair 0 u) = blockPair (T u) 0 := by
      apply PiLp.ext
      intro j
      fin_cases j <;> simp [rotBlock_apply_zero, rotBlock_apply_one, blockPair_apply_zero,
        blockPair_apply_one]
    have h := hBlock (blockPair 0 u)
    rwa [hEq, norm_blockPair_zero_left, norm_blockPair_zero_right] at h
  have hNonempty : (Finset.univ : Finset (Fin (Module.finrank ℝ (OneFormVal E)))).Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    have hm₀ : m = 0 := by dsimp only [m]; rw [he, Finset.sup_empty]; rfl
    exact hn.not_ge (by simpa only [hm₀, NNReal.coe_zero] using hUpper)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup _ hNonempty (fun j => |ν j|.toNNReal)
  change m = |ν i|.toNNReal at hi
  have hAbs : |ν i| = ‖T.toContinuousLinearMap‖ := by
    refine le_antisymm (abs_rotEigVal_le hT (norm_nonneg _) T.toContinuousLinearMap.le_opNorm i) ?_
    simpa only [hi, Real.coe_toNNReal _ (abs_nonneg _)] using hUpper
  by_cases hν : 0 ≤ ν i
  · exact ⟨i, (abs_of_nonneg hν).symm.trans hAbs⟩
  · obtain ⟨j, hj⟩ := exists_rotEigVal_eq_neg hT i
    exact ⟨j, hj.trans ((abs_of_neg (lt_of_not_ge hν)).symm.trans hAbs)⟩

end YangMillsGlobal.Proofs
