module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import YangMillsGlobal.YMFlow.FlatHeat.SpectralEnergy
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.PSeries
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The endpoint Strichartz estimate for the flat heat flow -/

public section

namespace YangMillsGlobal

open Finset MeasureTheory

/-- `∫₀ᵀ e^{-tμ} dt ≤ 1/μ` for every real `T` and `μ > 0`. -/
private theorem integral_exp_neg_mul_le_inv (μ T : ℝ) (hμ : 0 < μ) :
    ∫ t in (0:ℝ)..T, Real.exp (-(t * μ)) ≤ 1 / μ := by
  have hμ' : μ ≠ 0 := hμ.ne'
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) T,
      HasDerivAt (fun t => -Real.exp (-(t * μ)) / μ) (Real.exp (-(t * μ))) t := by
    intro t _
    have h : HasDerivAt (fun x : ℝ => Real.exp (-(x * μ)))
        (Real.exp (-(t * μ)) * -μ) t := by
      simpa only [id, Pi.neg_apply, one_mul] using ((hasDerivAt_id t).mul_const μ).neg.exp
    refine (h.neg.div_const μ).congr_deriv ?_
    field_simp [hμ']
  have hint : IntervalIntegrable (fun t : ℝ => Real.exp (-(t * μ)))
      MeasureTheory.volume 0 T :=
    (by fun_prop : Continuous fun t : ℝ => Real.exp (-(t * μ))).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp only [zero_mul, neg_zero, Real.exp_zero]
  have he := Real.exp_pos (-(T * μ))
  rw [← sub_div, div_le_div_iff_of_pos_right hμ]
  linarith

/-- Finite weighted Schur test for a symmetric nonnegative kernel (any real `b`). -/
private theorem sum_sum_mul_le_of_weighted_schur {ι : Type*} (s : Finset ι)
    (K : ι → ι → ℝ) (hKsymm : ∀ i j, K i j = K j i)
    (hK0 : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ K i j)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i) (C : ℝ)
    (hrow : ∀ i ∈ s, ∑ j ∈ s, w j * K i j ≤ C * w i) (b : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, b i * b j * K i j ≤ C * ∑ i ∈ s, b i ^ 2 := by
  have hpt : ∀ i ∈ s, ∀ j ∈ s, 2 * (b i * b j * K i j) ≤
      b i ^ 2 * (w j / w i) * K i j + b j ^ 2 * (w i / w j) * K i j := by
    intro i hi j hj
    have hwi := (hw i hi).ne'
    have hwj := (hw j hj).ne'
    have hsq : b i ^ 2 * (w j / w i) + b j ^ 2 * (w i / w j) - 2 * (b i * b j)
        = (b i * w j - b j * w i) ^ 2 / (w i * w j) := by
      field_simp [hwi, hwj] <;> ring
    have key : 0 ≤ b i ^ 2 * (w j / w i) + b j ^ 2 * (w i / w j) - 2 * (b i * b j) := by
      rw [hsq]; exact div_nonneg (sq_nonneg _) (mul_pos (hw i hi) (hw j hj)).le
    have hfac : b i ^ 2 * (w j / w i) * K i j + b j ^ 2 * (w i / w j) * K i j
          - 2 * (b i * b j * K i j)
        = (b i ^ 2 * (w j / w i) + b j ^ 2 * (w i / w j) - 2 * (b i * b j)) * K i j := by
      ring
    rw [← sub_nonneg, hfac]
    exact mul_nonneg key (hK0 i hi j hj)
  have hsum : 2 * ∑ i ∈ s, ∑ j ∈ s, b i * b j * K i j ≤
      ∑ i ∈ s, ∑ j ∈ s, b i ^ 2 * (w j / w i) * K i j +
      ∑ i ∈ s, ∑ j ∈ s, b j ^ 2 * (w i / w j) * K i j := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun j hj => hpt i hi j hj
  have hswap : ∑ i ∈ s, ∑ j ∈ s, b j ^ 2 * (w i / w j) * K i j =
      ∑ i ∈ s, ∑ j ∈ s, b i ^ 2 * (w j / w i) * K i j := by
    conv_lhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hKsymm j i]
  have hrow' : ∑ i ∈ s, ∑ j ∈ s, b i ^ 2 * (w j / w i) * K i j
      ≤ C * ∑ i ∈ s, b i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hwi := hw i hi
    have hfac : ∑ j ∈ s, b i ^ 2 * (w j / w i) * K i j
        = b i ^ 2 / w i * ∑ j ∈ s, w j * K i j := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [hfac]
    calc b i ^ 2 / w i * ∑ j ∈ s, w j * K i j
        ≤ b i ^ 2 / w i * (C * w i) :=
          mul_le_mul_of_nonneg_left (hrow i hi) (div_nonneg (sq_nonneg _) hwi.le)
      _ = C * b i ^ 2 * (w i / w i) := by ring
      _ = C * b i ^ 2 := by rw [div_self hwi.ne', mul_one]
  linarith

/-- The time integral of the squared exponential sum is at most the kernel quadratic form. -/
private theorem integral_sq_sum_exp_le_kernel {ι : Type*} (s : Finset ι) (lam b : ι → ℝ)
    (hlam : ∀ i ∈ s, 0 < lam i) (hb : ∀ i ∈ s, 0 ≤ b i) (T : ℝ) :
    ∫ t in (0:ℝ)..T, (∑ i ∈ s, b i * Real.exp (-(t * lam i))) ^ 2
      ≤ ∑ i ∈ s, ∑ j ∈ s, b i * b j * (1 / (lam i + lam j)) := by
  have hexp : ∀ t : ℝ, (∑ i ∈ s, b i * Real.exp (-(t * lam i))) ^ 2
      = ∑ i ∈ s, ∑ j ∈ s, b i * b j * Real.exp (-(t * (lam i + lam j))) := by
    intro t
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [mul_add, neg_add, Real.exp_add]
    ring
  simp only [hexp]
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    (by fun_prop : Continuous fun t : ℝ =>
      ∑ j ∈ s, b i * b j * Real.exp (-(t * (lam i + lam j)))).intervalIntegrable 0 T]
  refine sum_le_sum fun i hi => ?_
  rw [intervalIntegral.integral_finsetSum fun j _ =>
    (by fun_prop : Continuous fun t : ℝ =>
      b i * b j * Real.exp (-(t * (lam i + lam j)))).intervalIntegrable 0 T]
  refine sum_le_sum fun j hj => ?_
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (integral_exp_neg_mul_le_inv _ T (add_pos (hlam i hi) (hlam j hj)))
    (mul_nonneg (hb i hi) (hb j hj))

/-- A finite weighted Schur bound for the squared time integral of the heat multiplier. -/
theorem integral_sq_sum_abs_exp_le_of_schur {ι : Type*} (s : Finset ι)
    (lam w a : ι → ℝ) (C T : ℝ)
    (hlam : ∀ i ∈ s, 0 < lam i) (hw : ∀ i ∈ s, 0 < w i)
    (hrow : ∀ i ∈ s, ∑ j ∈ s, w j / (lam i + lam j) ≤ C * w i) :
    ∫ t in (0:ℝ)..T, (∑ i ∈ s, |a i| * Real.exp (-(t * lam i))) ^ 2
      ≤ C * ∑ i ∈ s, |a i| ^ 2 := by
  refine (integral_sq_sum_exp_le_kernel s lam (fun i => |a i|) hlam
    (fun i _ => abs_nonneg _) T).trans ?_
  refine sum_sum_mul_le_of_weighted_schur s (fun i j => 1 / (lam i + lam j))
    (fun i j => by show 1 / (lam i + lam j) = 1 / (lam j + lam i); rw [add_comm])
    ?_ w hw C ?_ (fun i => |a i|)
  · intro i hi j hj
    exact (one_div_pos.2 (add_pos (hlam i hi) (hlam j hj))).le
  · intro i hi
    simpa only [mul_one_div] using hrow i hi

/-- Max-norm radius. -/
private def maxNorm (k : Fin 2 → ℤ) : ℕ := max (k 0).natAbs (k 1).natAbs

/-- The integer lattice box of radius `n`. -/
private def latticeBox (n : ℕ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n

private theorem mem_latticeBox {n : ℕ} {k : Fin 2 → ℤ} : k ∈ latticeBox n ↔ maxNorm k ≤ n := by
  simp only [latticeBox, Fintype.mem_piFinset, Finset.mem_Icc, maxNorm, max_le_iff, Fin.forall_fin_two]
  constructor
  · rintro ⟨⟨a, b⟩, c, d⟩; omega
  · rintro ⟨a, b⟩; omega

private theorem card_latticeBox (n : ℕ) : (latticeBox n).card = (2 * n + 1) ^ 2 := by
  simp only [latticeBox, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
  rw [this]

/-- The lattice shell at radius `n`. -/
private def latticeShell (n : ℕ) : Finset (Fin 2 → ℤ) := (latticeBox n).filter fun k => maxNorm k = n

private theorem card_latticeShell (n : ℕ) (hn : 1 ≤ n) : (latticeShell n).card = 8 * n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hsub : latticeBox m ⊆ latticeBox (m + 1) := fun k hk => by
    rw [mem_latticeBox] at hk ⊢; omega
  have hshell : latticeShell (m + 1) = latticeBox (m + 1) \ latticeBox m := by
    ext k; simp only [latticeShell, mem_filter, mem_sdiff, mem_latticeBox]; omega
  rw [hshell, Finset.card_sdiff_of_subset hsub, card_latticeBox, card_latticeBox]
  ring_nf
  omega

private theorem mem_latticeShell {n : ℕ} {k : Fin 2 → ℤ} :
    k ∈ latticeShell n ↔ maxNorm k = n := by
  rw [latticeShell, mem_filter, mem_latticeBox]
  exact ⟨And.right, fun h => ⟨h.le, h⟩⟩

/-- Laplacian eigenvalue `k₀² + k₁²` of a lattice mode. -/
private noncomputable def latticeLambda (k : Fin 2 → ℤ) : ℝ := (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2

/-- The squared lattice radius is bounded by the Laplacian eigenvalue. -/
private theorem sq_maxNorm_le_latticeLambda (k : Fin 2 → ℤ) :
    ((maxNorm k : ℝ)) ^ 2 ≤ latticeLambda k := by
  have e : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) ^ 2 = (z : ℝ) ^ 2 := fun z => by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  unfold latticeLambda maxNorm
  rcases le_total (k 0).natAbs (k 1).natAbs with h | h
  · rw [max_eq_right h, e]; exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h, e]; exact le_add_of_nonneg_right (sq_nonneg _)

/-- One fibre of `maxNorm` contains at most `8 n` modes. -/
private theorem sum_fiber_maxNorm_le {n : ℕ} (hn : 0 < n) (s : Finset (Fin 2 → ℤ))
    (g : ℕ → ℝ) (hg : 0 ≤ g n) :
    ∑ j ∈ s.filter (fun j => maxNorm j = n), g (maxNorm j) ≤ (8 * n : ℝ) * g n := by
  have hcard : (s.filter (fun j => maxNorm j = n)).card ≤ 8 * n :=
    calc (s.filter (fun j => maxNorm j = n)).card ≤ (latticeShell n).card :=
          card_le_card fun j hj => mem_latticeShell.2 (mem_filter.1 hj).2
      _ = 8 * n := card_latticeShell n hn
  calc ∑ j ∈ s.filter (fun j => maxNorm j = n), g (maxNorm j)
      = ∑ j ∈ s.filter (fun j => maxNorm j = n), g n :=
        sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2]
    _ = ((s.filter (fun j => maxNorm j = n)).card : ℝ) * g n := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (8 * n : ℝ) * g n := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hg

/-- Grouping by shells: a nonnegative function of `maxNorm`, summed over modes of radius `1..N`. -/
private theorem sum_comp_maxNorm_le_shell (N : ℕ) (s : Finset (Fin 2 → ℤ))
    (hs : ∀ j ∈ s, 0 < maxNorm j ∧ maxNorm j ≤ N) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) :
    ∑ j ∈ s, g (maxNorm j) ≤ ∑ n ∈ Icc 1 N, (8 * n : ℝ) * g n := by
  have hmaps : ∀ j ∈ s, maxNorm j ∈ Icc 1 N := fun j hj =>
    mem_Icc.2 ⟨(hs j hj).1, (hs j hj).2⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  exact sum_le_sum fun n hn =>
    sum_fiber_maxNorm_le (mem_Icc.1 hn).1 s g (hg n)

/-- Numerical row bound over radii. -/
private theorem sum_Icc_eight_div_sq_add_sq_le (m N : ℕ) (hm : 0 < m) :
    ∑ n ∈ Icc 1 N, (8 : ℝ) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≤ 24 / m := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hlow : ∑ n ∈ (Icc 1 N).filter (fun n => n ≤ m),
      (8 : ℝ) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≤ 8 / m := by
    have hcard : ((Icc 1 N).filter (fun n => n ≤ m)).card ≤ m :=
      calc ((Icc 1 N).filter (fun n => n ≤ m)).card ≤ (Icc 1 m).card := by
            refine card_le_card fun n hn => ?_
            rw [mem_filter, mem_Icc] at hn
            exact mem_Icc.2 ⟨hn.1.1, hn.2⟩
        _ = m := by simp
    calc ∑ n ∈ (Icc 1 N).filter (fun n => n ≤ m), (8 : ℝ) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)
        ≤ ∑ n ∈ (Icc 1 N).filter (fun n => n ≤ m), (8 : ℝ) / (m : ℝ) ^ 2 :=
          sum_le_sum fun n _ => div_le_div_of_nonneg_left (by norm_num) (pow_pos hm' 2)
            (le_add_of_nonneg_right (sq_nonneg _))
      _ = (((Icc 1 N).filter (fun n => n ≤ m)).card : ℝ) * (8 / (m : ℝ) ^ 2) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * (8 / (m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 8 / m := by field_simp [hm'.ne'] <;> ring
  have hhigh : ∑ n ∈ (Icc 1 N).filter (fun n => ¬ n ≤ m),
      (8 : ℝ) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≤ 16 / m := by
    calc ∑ n ∈ (Icc 1 N).filter (fun n => ¬ n ≤ m), (8 : ℝ) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)
        ≤ ∑ n ∈ (Icc 1 N).filter (fun n => ¬ n ≤ m), 8 * ((n : ℝ) ^ 2)⁻¹ := by
          refine sum_le_sum fun n hn => ?_
          rw [mem_filter, mem_Icc] at hn
          have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left
            (inv_anti₀ (pow_pos hn0 2) (le_add_of_nonneg_left (sq_nonneg _))) (by norm_num)
      _ = 8 * ∑ n ∈ (Icc 1 N).filter (fun n => ¬ n ≤ m), ((n : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
      _ ≤ 8 * ∑ n ∈ Ioo m (N + 1), ((n : ℝ) ^ 2)⁻¹ := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ ?_) (by norm_num)
          · intro n hn
            rw [mem_filter, mem_Icc] at hn
            exact mem_Ioo.2 ⟨by omega, by omega⟩
          · intro n _ _; positivity
      _ ≤ 8 * (2 / ((m : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le m (N + 1)) (by norm_num)
      _ = 16 / ((m : ℝ) + 1) := by ring
      _ ≤ 16 / m := div_le_div_of_nonneg_left (by norm_num) hm' (by linarith)
  calc ∑ n ∈ Icc 1 N, (8 : ℝ) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)
      = ∑ n ∈ (Icc 1 N).filter (fun n => n ≤ m), (8 : ℝ) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)
        + ∑ n ∈ (Icc 1 N).filter (fun n => ¬ n ≤ m), (8 : ℝ) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) :=
        (sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ 8 / m + 16 / m := add_le_add hlow hhigh
    _ = 24 / m := by ring

/-- Uniform finite-set Schur row bound. -/
private theorem shell_row_le (i : Fin 2 → ℤ) (hi : 0 < maxNorm i) (s : Finset (Fin 2 → ℤ))
    (hs : ∀ j ∈ s, 0 < maxNorm j) :
    ∑ j ∈ s, 1 / (maxNorm j : ℝ) / (latticeLambda i + latticeLambda j)
      ≤ 24 / (maxNorm i : ℝ) := by
  have hm : (0 : ℝ) < maxNorm i := Nat.cast_pos.2 hi
  have hsN : ∀ j ∈ s, 0 < maxNorm j ∧ maxNorm j ≤ s.sup maxNorm :=
    fun j hj => ⟨hs j hj, le_sup hj⟩
  calc ∑ j ∈ s, 1 / (maxNorm j : ℝ) / (latticeLambda i + latticeLambda j)
      ≤ ∑ j ∈ s, 1 / (maxNorm j : ℝ) / ((maxNorm i : ℝ) ^ 2 + (maxNorm j : ℝ) ^ 2) := by
        refine sum_le_sum fun j _ => ?_
        exact div_le_div_of_nonneg_left (by positivity)
          (add_pos_of_pos_of_nonneg (pow_pos hm 2) (sq_nonneg _))
          (add_le_add (sq_maxNorm_le_latticeLambda i) (sq_maxNorm_le_latticeLambda j))
    _ ≤ ∑ n ∈ Icc 1 (s.sup maxNorm),
          (8 * n : ℝ) * (1 / (n : ℝ) / ((maxNorm i : ℝ) ^ 2 + (n : ℝ) ^ 2)) :=
        sum_comp_maxNorm_le_shell _ s hsN
          (fun n => 1 / (n : ℝ) / ((maxNorm i : ℝ) ^ 2 + (n : ℝ) ^ 2)) (fun n => by positivity)
    _ = ∑ n ∈ Icc 1 (s.sup maxNorm), (8 : ℝ) / ((maxNorm i : ℝ) ^ 2 + (n : ℝ) ^ 2) := by
        refine sum_congr rfl fun n hn => ?_
        have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := (mem_Icc.1 hn).1; omega)
        have hsum : (maxNorm i : ℝ) ^ 2 + (n : ℝ) ^ 2 ≠ 0 := by positivity
        field_simp [hn', hsum] <;> ring
    _ ≤ 24 / (maxNorm i : ℝ) := sum_Icc_eight_div_sq_add_sq_le _ _ hi

/-- Truncated shell sum of `1 / maxNorm²`. -/
private theorem sum_inv_sq_maxNorm_le (N : ℕ) (s : Finset (Fin 2 → ℤ))
    (hs : ∀ j ∈ s, 0 < maxNorm j ∧ maxNorm j ≤ N) :
    ∑ j ∈ s, ((maxNorm j : ℝ) ^ 2)⁻¹ ≤ 8 * (1 + Real.log N) := by
  calc ∑ j ∈ s, ((maxNorm j : ℝ) ^ 2)⁻¹
      ≤ ∑ n ∈ Icc 1 N, (8 * n : ℝ) * ((n : ℝ) ^ 2)⁻¹ :=
        sum_comp_maxNorm_le_shell N s hs (fun n => ((n : ℝ) ^ 2)⁻¹) (fun n => by positivity)
    _ = 8 * ∑ n ∈ Icc 1 N, (n : ℝ)⁻¹ := by
        rw [mul_sum]
        refine sum_congr rfl fun n hn => ?_
        have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := (mem_Icc.1 hn).1; omega)
        field_simp [hn'] <;> ring
    _ = 8 * (harmonic N : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ 8 * (1 + Real.log N) :=
        mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (by norm_num)

/-- Truncated sum of `1 / λ`. -/
private theorem sum_inv_latticeLambda_le (N : ℕ) (s : Finset (Fin 2 → ℤ))
    (hs : ∀ j ∈ s, 0 < maxNorm j ∧ maxNorm j ≤ N) :
    ∑ j ∈ s, (latticeLambda j)⁻¹ ≤ 8 * (1 + Real.log N) :=
  (sum_le_sum fun j hj => inv_anti₀ (pow_pos (Nat.cast_pos.2 (hs j hj).1) 2)
      (sq_maxNorm_le_latticeLambda j)).trans (sum_inv_sq_maxNorm_le N s hs)

/-- The finite positive-mode heat multiplier on the two-torus satisfies the time-integrated
endpoint bound of the flat heat flow. -/
theorem integral_sq_sum_abs_exp_le_torus_frequencies (s : Finset (Fin 2 → ℤ)) (a : (Fin 2 → ℤ) → ℝ)
    (T : ℝ) (hs : ∀ k ∈ s, 0 < max (k 0).natAbs (k 1).natAbs) :
    ∫ t in (0 : ℝ)..T, (∑ k ∈ s, |a k| * Real.exp (-(t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)))) ^ 2
      ≤ 24 * ∑ k ∈ s, |a k| ^ 2 := by
  apply integral_sq_sum_abs_exp_le_of_schur s latticeLambda (fun k => (maxNorm k : ℝ)⁻¹) a 24 T
  · intro k hk
    exact (pow_pos (Nat.cast_pos.2 (hs k hk)) 2).trans_le (sq_maxNorm_le_latticeLambda k)
  · exact fun k hk => inv_pos.2 (Nat.cast_pos.2 (hs k hk))
  · intro k hk
    simpa only [one_div, div_eq_mul_inv, one_mul] using shell_row_le k (hs k hk) s hs

/-- The sum of reciprocal positive eigenvalues below a lattice radius grows at most
logarithmically in that radius. -/
theorem sum_inv_sq_torus_frequencies_le (N : ℕ) (s : Finset (Fin 2 → ℤ))
    (hs : ∀ k ∈ s, 0 < max (k 0).natAbs (k 1).natAbs ∧ max (k 0).natAbs (k 1).natAbs ≤ N) :
    ∑ k ∈ s, (((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2))⁻¹ ≤ 8 * (1 + Real.log N) :=
  sum_inv_latticeLambda_le N s hs

open Filter Set
open scoped NNReal Topology

private noncomputable def realCoeff (f : C(Torus2, ℝ)) (k : Fin 2 → ℤ) : ℂ :=
  torusFourierCoeff (fun y => (f y : ℂ)) k

private noncomputable def heatMajorantTerm (f : C(Torus2, ℝ)) (t : ℝ) (k : Fin 2 → ℤ) : ℝ :=
  ‖realCoeff f k‖ * Real.exp (-(t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)))

private theorem hasSum_sq_realCoeff (f : C(Torus2, ℝ)) :
    HasSum (fun k => ‖realCoeff f k‖ ^ 2) ((2 * Real.pi) ^ 2 * ∫ x, f x ^ 2) := by
  let fC : C(Torus2, ℂ) := ⟨fun y => (f y : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have h := hasSum_sq_torusFourierCoeff fC
  have hn : (fun x => ‖fC x‖ ^ 2) = fun x => f x ^ 2 := funext fun x => by
    change ‖(f x : ℂ)‖ ^ 2 = _; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hn] at h
  exact h

private theorem norm_realCoeff_le (f : C(Torus2, ℝ)) (k) : ‖realCoeff f k‖ ≤ ∫ x, |f x| := by
  unfold realCoeff torusFourierCoeff
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun x => ?_))
  change ‖torusChar (-k) x * (f x : ℂ)‖ = |f x|
  rw [norm_mul, norm_torusChar, one_mul, Complex.norm_real, Real.norm_eq_abs]

private theorem summable_heatMajorantTerm (f : C(Torus2, ℝ)) {t : ℝ} (ht : 0 < t) :
    Summable (heatMajorantTerm f t) := by
  have hW : Summable (fun k : Fin 2 → ℤ => Real.exp (-(t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)))) := by
    simpa only [neg_mul] using summable_torusHeatFourierWeight ht
  exact Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    (fun k => mul_le_mul_of_nonneg_right (norm_realCoeff_le f k) (Real.exp_pos _).le)
    (hW.mul_left (∫ x, |f x|))

private theorem abs_flatHeatEvolution_le_fourier_majorant (f : C(Torus2, ℝ))
    (t : ℝ) (ht : 0 < t) (x : Torus2) :
    |flatHeatEvolution (Real.toNNReal t) f x| ≤
      ((2 * Real.pi) ^ 2)⁻¹ * ∑' k, heatMajorantTerm f t k := by
  let a : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  let term (k : Fin 2 → ℤ) : ℂ := (2 * Real.pi : ℂ)⁻¹ ^ 2 *
    ((Real.exp (-t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) : ℂ) *
      torusChar k x * realCoeff f k)
  have ht' : 0 < ((Real.toNNReal t : ℝ≥0) : ℝ) := by
    rwa [Real.coe_toNNReal t ht.le]
  have hSeries : HasSum term (flatHeatEvolution (Real.toNNReal t) f x : ℂ) := by
    simpa only [term, realCoeff, Real.coe_toNNReal t ht.le] using
      hasSum_flatHeatEvolution_torusFourier ht' f x
  have hTerm (k : Fin 2 → ℤ) : ‖term k‖ ≤ a * heatMajorantTerm f t k := by
    have hScale : ‖(2 * Real.pi : ℂ)⁻¹ ^ 2‖ = a := by
      have hCast : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      rw [hCast, norm_pow, norm_inv, inv_pow, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    dsimp only [term]
    simp only [norm_mul, hScale, norm_torusChar, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    simp only [heatMajorantTerm, neg_mul]
    rw [mul_comm (Real.exp _) ‖realCoeff f k‖]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hSeries.tsum_eq]
  exact tsum_of_norm_bounded ((summable_heatMajorantTerm f ht).hasSum.mul_left a) hTerm

private theorem integral_sq_sum_heatMajorantTerm_le (f : C(Torus2, ℝ)) {T : ℝ}
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (s : Finset (Fin 2 → ℤ)) :
    (∫ t in (0 : ℝ)..T, (∑ k ∈ s, heatMajorantTerm f t k) ^ 2)
      ≤ 48 * ((2 * Real.pi) ^ 2 * ∫ x, f x ^ 2) := by
  classical
  set A := ‖realCoeff f 0‖
  set s' := s.filter (fun k => k ≠ 0)
  have hterm0 (t : ℝ) (k) : 0 ≤ heatMajorantTerm f t k :=
    mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have hcont (u : Finset (Fin 2 → ℤ)) : Continuous fun t => ∑ k ∈ u, heatMajorantTerm f t k := by
    unfold heatMajorantTerm
    fun_prop
  have hsplit (t : ℝ) : ∑ k ∈ s, heatMajorantTerm f t k ≤ A + ∑ k ∈ s', heatMajorantTerm f t k := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun k => k = 0)]
    refine add_le_add ?_ le_rfl
    calc ∑ k ∈ s.filter (fun k => k = 0), heatMajorantTerm f t k
        ≤ ∑ k ∈ ({0} : Finset _), heatMajorantTerm f t k :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk => Finset.mem_singleton.2 (Finset.mem_filter.1 hk).2)
            (fun k _ _ => hterm0 t k)
      _ = A := by simp [heatMajorantTerm, A]
  have hpos : ∀ k ∈ s', 0 < max (k 0).natAbs (k 1).natAbs := by
    intro k hk
    have hk0 : k ≠ 0 := (Finset.mem_filter.1 hk).2
    rcases Nat.eq_zero_or_pos (max (k 0).natAbs (k 1).natAbs) with h | h
    · have h0 : k 0 = 0 := Int.natAbs_eq_zero.1 (by omega)
      have h1 : k 1 = 0 := Int.natAbs_eq_zero.1 (by omega)
      exact absurd (funext fun i => by fin_cases i <;> simp [h0, h1]) hk0
    · exact h
  have hP : (∫ t in (0 : ℝ)..T, (∑ k ∈ s', heatMajorantTerm f t k) ^ 2)
      ≤ 24 * ∑ k ∈ s', ‖realCoeff f k‖ ^ 2 := by
    simpa only [abs_norm, heatMajorantTerm] using
      integral_sq_sum_abs_exp_le_torus_frequencies s' (fun k => ‖realCoeff f k‖) T hpos
  have hpt : ∀ t ∈ Set.Icc (0:ℝ) T, (∑ k ∈ s, heatMajorantTerm f t k) ^ 2
      ≤ 2 * A ^ 2 + 2 * (∑ k ∈ s', heatMajorantTerm f t k) ^ 2 := fun t _ => by
    have h1 := pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => hterm0 t k) (hsplit t) 2
    have h2 := sq_nonneg (A - ∑ k ∈ s', heatMajorantTerm f t k)
    nlinarith [h1, h2]
  have hparse := ((hasSum_sq_realCoeff f).summable.sum_le_tsum (insert 0 s')
    (fun k _ => sq_nonneg _)).trans_eq (hasSum_sq_realCoeff f).tsum_eq
  rw [Finset.sum_insert (by simp [s'])] at hparse
  have hT := mul_le_mul_of_nonneg_right hT1 (by positivity : 0 ≤ 2 * A ^ 2)
  calc _ ≤ ∫ t in (0:ℝ)..T, (2 * A ^ 2 + 2 * (∑ k ∈ s', heatMajorantTerm f t k) ^ 2) :=
        intervalIntegral.integral_mono_on hT0 (((hcont s).pow 2).intervalIntegrable 0 T)
          ((continuous_const.add (continuous_const.mul ((hcont s').pow 2))).intervalIntegrable 0 T) hpt
    _ = T * (2 * A ^ 2) + 2 * ∫ t in (0:ℝ)..T, (∑ k ∈ s', heatMajorantTerm f t k) ^ 2 := by
        have hSq : IntervalIntegrable
            (fun t => 2 * (∑ k ∈ s', heatMajorantTerm f t k) ^ 2) volume 0 T :=
          (continuous_const.mul ((hcont s').pow 2)).intervalIntegrable 0 T
        rw [intervalIntegral.integral_add intervalIntegrable_const hSq,
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul]
    _ ≤ _ := by nlinarith [hT, hP, hparse, sq_nonneg A]

private theorem integral_sq_norm_flatHeatEvolution_le_of_pointwise (f : C(Torus2, ℝ))
    {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hpt : ∀ t : ℝ, 0 < t → ∀ x, |flatHeatEvolution (Real.toNNReal t) f x| ≤
      ((2 * Real.pi) ^ 2)⁻¹ * ∑' k, heatMajorantTerm f t k) :
    (∫ t in (0 : ℝ)..T, ‖flatHeatEvolution (Real.toNNReal t) f‖ ^ 2) ≤
      ((2 * Real.pi) ^ 2)⁻¹ ^ 2 * (48 * ((2 * Real.pi) ^ 2 * ∫ x, f x ^ 2)) := by
  set κ : ℝ := ((2 * Real.pi) ^ 2)⁻¹ ^ 2
  have hκ : 0 ≤ κ := by positivity
  set g : ℝ → ℝ := fun t => ‖flatHeatEvolution (Real.toNNReal t) f‖ ^ 2
  have hg : Continuous g := ((continuous_flatHeatEvolution f).comp continuous_real_toNNReal).norm.pow 2
  set S : Finset (Fin 2 → ℤ) → ℝ → ℝ := fun s t => ∑ k ∈ s, heatMajorantTerm f t k
  have hS (s) : Continuous (S s) := by simp only [S, heatMajorantTerm]; fun_prop
  have hdom {t : ℝ} (ht : 0 < t) : g t ≤ κ * (∑' k, heatMajorantTerm f t k) ^ 2 := by
    have hB0 : 0 ≤ ((2 * Real.pi) ^ 2)⁻¹ * ∑' k, heatMajorantTerm f t k :=
      mul_nonneg (by positivity) (tsum_nonneg fun k => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    have hn := (ContinuousMap.norm_le (flatHeatEvolution (Real.toNNReal t) f) hB0).2 fun x => by
      simpa only [Real.norm_eq_abs] using hpt t ht x
    simpa only [κ, g, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hn 2
  obtain ⟨u, hu⟩ : ∃ u : ℕ → Finset (Fin 2 → ℤ), Tendsto u atTop atTop := by
    obtain ⟨e, he⟩ := exists_surjective_nat (Fin 2 → ℤ)
    refine ⟨fun n => (Finset.range n).image e, tendsto_atTop_finset_of_monotone ?_ ?_⟩
    · intro a b hab; exact Finset.image_subset_image (Finset.range_mono hab)
    · intro x; obtain ⟨m, rfl⟩ := he x
      exact ⟨m + 1, Finset.mem_image_of_mem e (Finset.mem_range.2 (Nat.lt_add_one m))⟩
  set H : ℕ → ℝ → ℝ := fun n t => min (g t) (κ * S (u n) t ^ 2)
  have hH (n) : Continuous (H n) := hg.min (continuous_const.mul ((hS (u n)).pow 2))
  simp only [intervalIntegral.integral_of_le hT0]
  have hlim : Tendsto (fun n => ∫ t in Set.Ioc 0 T, H n t) atTop (𝓝 (∫ t in Set.Ioc 0 T, g t)) := by
    refine tendsto_integral_filter_of_dominated_convergence g
      (Eventually.of_forall fun n => (hH n).aestronglyMeasurable)
      (Eventually.of_forall fun n => ae_of_all _ fun t => ?_)
      (hg.intervalIntegrable 0 T).1 ?_
    · rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (mul_nonneg hκ (sq_nonneg _)))]
      exact min_le_left _ _
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hconv : Tendsto (fun n => S (u n) t) atTop (𝓝 (∑' k, heatMajorantTerm f t k)) :=
        (show Tendsto (fun s : Finset (Fin 2 → ℤ) => ∑ k ∈ s, heatMajorantTerm f t k) atTop
          (𝓝 (∑' k, heatMajorantTerm f t k)) from (summable_heatMajorantTerm f ht.1).hasSum).comp hu
      have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => g t) atTop (𝓝 (g t))).min
        ((hconv.pow 2).const_mul κ)
      rwa [min_eq_left (hdom ht.1)] at h
  refine le_of_tendsto_of_tendsto' hlim tendsto_const_nhds fun n => ?_
  rw [← intervalIntegral.integral_of_le hT0]
  calc ∫ t in (0:ℝ)..T, H n t ≤ ∫ t in (0:ℝ)..T, κ * S (u n) t ^ 2 :=
        intervalIntegral.integral_mono_on hT0 ((hH n).intervalIntegrable 0 T)
          ((continuous_const.mul ((hS (u n)).pow 2)).intervalIntegrable 0 T) fun t _ => min_le_right _ _
    _ = κ * ∫ t in (0:ℝ)..T, S (u n) t ^ 2 := intervalIntegral.integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (integral_sq_sum_heatMajorantTerm_le f hT0 hT1 (u n)) hκ

/-- The endpoint flat-heat estimate for the actual semigroup on continuous real data. -/
theorem integral_sq_norm_flatHeatEvolution_le (f : C(Torus2, ℝ))
    {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    (∫ t in (0 : ℝ)..T, ‖flatHeatEvolution (Real.toNNReal t) f‖ ^ 2) ≤
      48 / (2 * Real.pi) ^ 2 * ∫ x, f x ^ 2 := by
  refine (integral_sq_norm_flatHeatEvolution_le_of_pointwise f hT0 hT1
    (abs_flatHeatEvolution_le_fourier_majorant f)).trans_eq ?_
  field_simp [Real.pi_ne_zero]

end YangMillsGlobal
