/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Setting.YMHSetting
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Tangent matrices of differentiable gauge paths -/

public section

open Filter Asymptotics
open scoped Topology Matrix.Norms.Operator

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

noncomputable local instance {n : ℕ} : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
  let m : MetricSpace (Matrix (Fin n) (Fin n) ℝ) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

/-- Noncommutative telescoping identity. -/
private theorem pow_sub_pow_eq_sum_noncomm {R : Type*} [Ring R] (A B : R) (k : ℕ) :
    A ^ k - B ^ k = ∑ j ∈ Finset.range k, A ^ j * (A - B) * B ^ (k - 1 - j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hshift : ∑ j ∈ Finset.range k, A ^ j * (A - B) * B ^ (k + 1 - 1 - j) =
        (∑ j ∈ Finset.range k, A ^ j * (A - B) * B ^ (k - 1 - j)) * B := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [show k + 1 - 1 - j = k - 1 - j + 1 by omega, pow_succ, ← mul_assoc]
    rw [hshift, ← ih, show k + 1 - 1 - k = 0 by omega, pow_zero, mul_one,
      pow_succ, pow_succ, sub_mul, mul_sub]
    abel

/-- Telescoping estimate with uniformly bounded lower powers. -/
private theorem norm_pow_sub_pow_le_of_bounds {R : Type*} [NormedRing R] (A B : R) (N : ℕ)
    {CA CB : ℝ} (hA : ∀ j < N, ‖A ^ j‖ ≤ CA) (hB : ∀ j < N, ‖B ^ j‖ ≤ CB) :
    ‖A ^ N - B ^ N‖ ≤ N * (CA * ‖A - B‖ * CB) := by
  rw [pow_sub_pow_eq_sum_noncomm]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ Finset.range N, ‖A ^ j * (A - B) * B ^ (N - 1 - j)‖
      ≤ ∑ _j ∈ Finset.range N, CA * ‖A - B‖ * CB := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        have hCA : 0 ≤ CA := (norm_nonneg _).trans (hA j hj')
        exact norm_mul₃_le.trans (mul_le_mul
          (mul_le_mul_of_nonneg_right (hA j hj') (norm_nonneg _)) (hB _ (by omega))
          (norm_nonneg _) (mul_nonneg hCA (norm_nonneg _)))
    _ = N * (CA * ‖A - B‖ * CB) := by simp

private theorem norm_le_of_mem_orthogonalGroup {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) : ‖A‖ ≤ n := by
  rw [Matrix.linfty_opNorm_def]
  have hsup : (Finset.univ.sup fun i => ∑ j, ‖A i j‖₊) ≤ (n : NNReal) :=
    Finset.sup_le fun i _ => by
      calc ∑ j, ‖A i j‖₊ ≤ ∑ _j : Fin n, (1 : NNReal) :=
            Finset.sum_le_sum fun j _ => by
              rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
              exact entry_norm_bound_of_unitary hA i j
        _ = n := by simp
  exact_mod_cast hsup

private theorem isClosed_orthogonalGroup_matrix :
    IsClosed (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  have h : (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) =
      {A | A.transpose * A = 1} := by
    ext A
    exact Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ
  rw [h]
  exact isClosed_eq (continuous_id.matrix_transpose.mul continuous_id) continuous_const

/-- Internal helper: an orthogonal curve through `1` with derivative `X` at `0`
has `γ (t/N) ^ N → exp (t • X)`. -/
private theorem tendsto_pow_of_hasDerivAt_zero {γ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hγ0 : γ 0 = 1) (hγ : HasDerivAt γ X 0)
    (hmem : ∀ s, γ s ∈ Matrix.orthogonalGroup (Fin n) ℝ) (t : ℝ) :
    Tendsto (fun N : ℕ => γ (t / N) ^ N) atTop (𝓝 (NormedSpace.exp (t • X))) := by
  have : CompleteSpace (Matrix (Fin n) (Fin n) ℝ) := FiniteDimensional.complete ℝ _
  have hexp : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X)) X 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const X (0 : ℝ)
  have hγo : (fun s : ℝ => γ s - 1 - s • X) =o[𝓝 0] fun s => s := by
    simpa only [hγ0, sub_zero] using hγ.isLittleO
  have heo : (fun s : ℝ => NormedSpace.exp (s • X) - 1 - s • X) =o[𝓝 0] fun s => s := by
    simpa only [zero_smul, NormedSpace.exp_zero, sub_zero] using hexp.isLittleO
  have hlo : (fun s => γ s - NormedSpace.exp (s • X)) =o[𝓝 0] fun s => s :=
    (hγo.sub heo).congr_left fun s => by abel
  have hlo' := hlo.comp_tendsto (tendsto_const_div_atTop_nhds_zero_nat t)
  -- N · ‖d(t/N)‖ → 0
  have hu : Tendsto (fun N : ℕ => (N : ℝ) *
      ‖γ (t / N) - NormedSpace.exp ((t / N) • X)‖) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hδ : 0 < ε / (|t| + 1) := by positivity
    filter_upwards [hlo'.def hδ, eventually_ge_atTop 1] with N hN hN1
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    calc (N : ℝ) * ‖γ (t / N) - NormedSpace.exp ((t / N) • X)‖
        ≤ N * (ε / (|t| + 1) * ‖t / (N : ℝ)‖) := mul_le_mul_of_nonneg_left hN hNpos.le
      _ = ε / (|t| + 1) * |t| := by
          rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]; field_simp
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [abs_nonneg t]
  -- uniform bound for exp on the compact time interval
  obtain ⟨CB, hCB⟩ : ∃ C, ∀ s ∈ Set.Icc (-|t|) |t|, ‖NormedSpace.exp (s • X)‖ ≤ C :=
    isCompact_Icc.exists_bound_of_continuousOn
      (fun s _ => (hasDerivAt_exp_smul_const X s).continuousAt.continuousWithinAt)
  have hpowexp (s : ℝ) (j : ℕ) :
      NormedSpace.exp (s • X) ^ j = NormedSpace.exp (((j : ℝ) * s) • X) := by
    rw [← NormedSpace.exp_nsmul, mul_smul, Nat.cast_smul_eq_nsmul]
  have hIcc (N j : ℕ) (hj : j < N) : (j : ℝ) * (t / N) ∈ Set.Icc (-|t|) |t| := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hjN : (j : ℝ) ≤ N := by exact_mod_cast hj.le
    rw [Set.mem_Icc, ← abs_le, abs_mul, abs_div, Nat.abs_cast, Nat.abs_cast]
    calc (j : ℝ) * (|t| / N) ≤ N * (|t| / N) := by gcongr
      _ = |t| := by field_simp
  have hu' : Tendsto (fun N : ℕ => (n : ℝ) * CB * ((N : ℝ) *
      ‖γ (t / N) - NormedSpace.exp ((t / N) • X)‖)) atTop (𝓝 0) := by
    have := hu.const_mul ((n : ℝ) * CB); rwa [mul_zero] at this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _) ?_ hu'
  filter_upwards [eventually_ge_atTop 1] with N hN1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNt : (N : ℝ) * (t / N) = t := by field_simp
  rw [show NormedSpace.exp (t • X) = NormedSpace.exp ((t / N) • X) ^ N by
    rw [hpowexp, hNt]]
  calc _ ≤ (N : ℝ) * ((n : ℝ) * ‖γ (t / N) - NormedSpace.exp ((t / N) • X)‖ * CB) :=
        norm_pow_sub_pow_le_of_bounds _ _ N
          (fun j _ => norm_le_of_mem_orthogonalGroup (pow_mem (hmem _) j))
          (fun j hj => by rw [hpowexp]; exact hCB _ (hIcc N j hj))
    _ = _ := by ring

/-- A differentiable curve in `G` through `1` has ambient derivative in the Lie algebra. -/
theorem YMHSetting.mem_range_ι_of_hasDerivAt_zero (S : YMHSetting n 𝔤 V) (c : ℝ → S.G)
    {X : Matrix (Fin n) (Fin n) ℝ} (hc0 : c 0 = 1)
    (hc : HasDerivAt (fun s => ((c s : Matrix.orthogonalGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ)) X 0) :
    X ∈ LinearMap.range S.ι := by
  refine (S.mem_range_ι X).mpr fun t => ?_
  have hK : IsClosed ((fun g : Matrix.orthogonalGroup (Fin n) ℝ =>
      (g : Matrix (Fin n) (Fin n) ℝ)) '' (S.G : Set (Matrix.orthogonalGroup (Fin n) ℝ))) :=
    isClosed_orthogonalGroup_matrix.isClosedMap_subtype_val _ S.isClosed_G
  have hlim := tendsto_pow_of_hasDerivAt_zero
    (γ := fun s => ((c s : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ))
    (by simp [hc0]) hc (fun s => (c s : Matrix.orthogonalGroup (Fin n) ℝ).2) t
  obtain ⟨g, hg, hge⟩ := hK.mem_of_tendsto hlim (Eventually.of_forall fun N =>
    ⟨((c (t / N) ^ N : S.G) : Matrix.orthogonalGroup (Fin n) ℝ), (c (t / N) ^ N).2,
      by simp⟩)
  exact ⟨g, hg, hge⟩

/-- General base point: right-translate by `c t₀⁻¹`. -/
theorem YMHSetting.mul_inv_mem_range_ι_of_hasDerivAt (S : YMHSetting n 𝔤 V)
    (c : ℝ → S.G) {X : Matrix (Fin n) (Fin n) ℝ} {t₀ : ℝ}
    (hc : HasDerivAt (fun s => ((c s : Matrix.orthogonalGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ)) X t₀) :
    X * ((((c t₀)⁻¹ : S.G) : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
      ∈ LinearMap.range S.ι := by
  refine S.mem_range_ι_of_hasDerivAt_zero (fun s => c (t₀ + s) * (c t₀)⁻¹) (by simp) ?_
  have h1 : HasDerivAt (fun s => ((c (t₀ + s) : Matrix.orthogonalGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ)) X 0 :=
    HasDerivAt.comp_const_add t₀ 0 (by simpa using hc)
  exact h1.mul_const _


end YangMillsGlobal

end
