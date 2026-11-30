/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Step 1 of the Z-lemma: choice of `R` and `A`

Deterministic content of Step 1 of the proof of Lemma `prelim:lem-Z-supermartingale-bound`
(`Yang-Mills_Global.tex`, L3683–3689): for `g z = z - c √z / log z + K` with `c, p > 0` and
`α > 1/2`, one can choose `R ≥ 10` and `A ≥ 0` such that, for `z ≥ 10`,
`max (g z) 0 ^ p ≤ z ^ p - z ^ (p - α)` when `z > R`, and `max (g z) 0 ^ p ≤ A ^ p` when `z ≤ R`.

Internal helper; not a source-facing statement.

The large-`z` bound uses the Bernoulli-type inequality `(1 - t) ^ p ≤ 1 - min p 1 * t` on
`[0, 1]` together with the asymptotics `log z = o(z ^ r)` for every `r > 0`. -/

public section

namespace YangMillsGlobal

/-- Bernoulli-type bound: for `0 ≤ t ≤ 1` and `p > 0`, `(1 - t) ^ p ≤ 1 - min p 1 * t`. -/
theorem zLemma_one_sub_rpow_le {p t : ℝ} (hp : 0 < p) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) ^ p ≤ 1 - min p 1 * t := by
  rcases le_total p 1 with h | h
  · rw [min_eq_left h]
    have := rpow_one_add_le_one_add_mul_self (s := -t) (by linarith) hp.le h
    rw [← sub_eq_add_neg] at this
    linarith
  · rw [min_eq_right h, one_mul]
    calc (1 - t) ^ p ≤ (1 - t) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' (by linarith) (by linarith) zero_le_one h
      _ = 1 - t := Real.rpow_one _

/-- Bernoulli-type bound in homogeneous form: for `0 ≤ y ≤ z`, `0 < z`, `p > 0`,
`y ^ p ≤ z ^ p - min p 1 * z ^ (p - 1) * (z - y)`. -/
theorem zLemma_rpow_le_sub {p y z : ℝ} (hp : 0 < p) (hy : 0 ≤ y) (hyz : y ≤ z) (hz : 0 < z) :
    y ^ p ≤ z ^ p - min p 1 * z ^ (p - 1) * (z - y) := by
  have hyz' : y = z * (1 - (z - y) / z) := by field_simp; ring
  have ht0 : 0 ≤ (z - y) / z := div_nonneg (by linarith) hz.le
  have ht1 : (z - y) / z ≤ 1 := by rw [div_le_one hz]; linarith
  have hzp : 0 < z ^ p := Real.rpow_pos_of_pos hz p
  calc y ^ p = z ^ p * (1 - (z - y) / z) ^ p := by
        conv_lhs => rw [hyz']
        exact Real.mul_rpow hz.le (by linarith)
    _ ≤ z ^ p * (1 - min p 1 * ((z - y) / z)) :=
        mul_le_mul_of_nonneg_left (zLemma_one_sub_rpow_le hp ht0 ht1) hzp.le
    _ = z ^ p - min p 1 * z ^ (p - 1) * (z - y) := by
        rw [Real.rpow_sub_one hz.ne']
        field_simp

/-- Choice of `R` and `A` in Step 1 of the proof of the Z-lemma: for
`g z = z - c √z / log z + K`, `max (g z) 0 ^ p ≤ z ^ p - z ^ (p - α)` for `z > R`, and
`max (g z) 0 ^ p ≤ A ^ p` for `10 ≤ z ≤ R`. -/
theorem zLemma_exists_R_A {c K p α : ℝ} (hc : 0 < c) (hp : 0 < p) (hα : 1 / 2 < α) :
    ∃ R A : ℝ, 10 ≤ R ∧ 0 ≤ A ∧ ∀ z : ℝ, 10 ≤ z →
      (R < z → max (z - c * Real.sqrt z / Real.log z + K) 0 ^ p ≤ z ^ p - z ^ (p - α)) ∧
      (z ≤ R → max (z - c * Real.sqrt z / Real.log z + K) 0 ^ p ≤ A ^ p) := by
  set m : ℝ := min p 1 with hm_def
  have hm : 0 < m := lt_min hp one_pos
  have hε1 : 0 < m * c / 2 := by positivity
  have hε2 : 0 < c / (2 * (|K| + 1)) := by positivity
  have h1 := (isLittleO_log_rpow_atTop (sub_pos.mpr hα)).bound hε1
  have h2 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound hε2
  obtain ⟨R0, hR0⟩ := Filter.eventually_atTop.1 (h1.and h2)
  refine ⟨max 10 R0, max 10 R0 + |K|, le_max_left _ _, by positivity, fun z hz => ⟨?_, ?_⟩⟩
  · intro hRz
    have hz0 : 0 < z := by linarith
    have hlog : 0 < Real.log z := Real.log_pos (by linarith)
    have hsq : Real.sqrt z = z ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow z
    obtain ⟨hb1, hb2⟩ := hR0 z (le_trans (le_max_right _ _) hRz.le)
    rw [Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg (Real.rpow_nonneg hz0.le _)] at hb1 hb2
    set Q : ℝ := c * Real.sqrt z / Real.log z with hQ_def
    -- `K ≤ Q / 2`
    have hK : K ≤ Q / 2 := by
      have : (|K| + 1) * Real.log z ≤ c / 2 * Real.sqrt z := by
        rw [hsq]
        calc (|K| + 1) * Real.log z
            ≤ (|K| + 1) * (c / (2 * (|K| + 1)) * z ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hb2 (by positivity)
          _ = c / 2 * z ^ (1 / 2 : ℝ) := by field_simp
      have hQ2 : Q / 2 = c / 2 * Real.sqrt z / Real.log z := by rw [hQ_def]; ring
      rw [hQ2, le_div_iff₀ hlog]
      nlinarith [le_abs_self K]
    -- `z ^ (1 - α) ≤ m * Q / 2`
    have hpow : z ^ (1 - α) ≤ m * Q / 2 := by
      have hmQ : m * Q / 2 = m * c / 2 * Real.sqrt z / Real.log z := by rw [hQ_def]; ring
      rw [hmQ, le_div_iff₀ hlog, hsq]
      calc z ^ (1 - α) * Real.log z ≤ z ^ (1 - α) * (m * c / 2 * z ^ (α - 1 / 2)) :=
            mul_le_mul_of_nonneg_left hb1 (Real.rpow_nonneg hz0.le _)
        _ = m * c / 2 * (z ^ (1 - α) * z ^ (α - 1 / 2)) := by ring
        _ = m * c / 2 * z ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hz0]; norm_num
    have hrhs : z ^ (p - α) ≤ z ^ p :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rcases le_total (z - Q + K) 0 with hg | hg
    · rw [max_eq_right hg, Real.zero_rpow hp.ne']
      linarith
    · rw [max_eq_left hg]
      have hQnn : 0 ≤ Q := by positivity
      have hy : z - Q + K ≤ z := by linarith
      have key := zLemma_rpow_le_sub hp hg hy hz0
      have hsplit : z ^ (p - α) = z ^ (p - 1) * z ^ (1 - α) := by
        rw [← Real.rpow_add hz0]; ring_nf
      have hzp1 : 0 ≤ z ^ (p - 1) := Real.rpow_nonneg hz0.le _
      have : z ^ (p - α) ≤ m * z ^ (p - 1) * (z - (z - Q + K)) := by
        rw [hsplit]
        have : z ^ (1 - α) ≤ m * (Q - K) := by nlinarith
        calc z ^ (p - 1) * z ^ (1 - α) ≤ z ^ (p - 1) * (m * (Q - K)) :=
              mul_le_mul_of_nonneg_left this hzp1
          _ = m * z ^ (p - 1) * (z - (z - Q + K)) := by ring
      linarith
  · intro hzR
    have hz0 : 0 < z := by linarith
    have hlog : 0 < Real.log z := Real.log_pos (by linarith)
    have hQnn : 0 ≤ c * Real.sqrt z / Real.log z := by positivity
    apply Real.rpow_le_rpow (le_max_right _ _) _ hp.le
    apply max_le
    · linarith [le_abs_self K]
    · positivity

end YangMillsGlobal

end
