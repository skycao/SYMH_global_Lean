/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Initial.CovHolderNormOf

/-! # Pointwise bounds for the covariant Hölder quantity -/

public section

open Set
open scoped ENNReal

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E]

/-- Pointwise weighted bounds on the field and each directional derivative
give an upper bound on its covariant Hölder quantity. -/
theorem covHolderNormOf_le_of_weighted_value_derivative
    {D : ℝ → Fin 2 → (Torus2 → E) → Torus2 → E} {κ T A G : ℝ}
    {v : ℝ → Torus2 → E}
    (hval : ∀ t ∈ Ioc 0 T, ∀ x, t ^ (κ / 2) * ‖v t x‖ ≤ A)
    (hgrad : ∀ t ∈ Ioc 0 T, ∀ x i, t ^ ((1 + κ) / 2) * ‖D t i (v t) x‖ ≤ G) :
    covHolderNormOf D (-κ) T v ≤ max (ENNReal.ofReal A) (ENNReal.ofReal G + ENNReal.ofReal G) := by
  have hSup {t e K : ℝ} (ht : 0 < t) {f : Torus2 → E} (hf : ∀ x, t ^ e * ‖f x‖ ≤ K) :
      ENNReal.ofReal (min (t ^ e) 1) * (⨆ x, ‖f x‖ₑ) ≤ ENNReal.ofReal K := by
    rw [ENNReal.mul_iSup]
    refine iSup_le fun x => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (le_min (Real.rpow_nonneg ht.le _) zero_le_one)]
    exact ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans (hf x))
  unfold covHolderNormOf
  apply max_le_max
  · refine iSup₂_le fun t ht => ?_
    rw [neg_neg]
    exact hSup ht.1 (hval t ht)
  · refine iSup₂_le fun t ht => ?_
    rw [neg_neg, add_comm κ, Fin.sum_univ_two, mul_add]
    exact add_le_add (hSup ht.1 fun x => hgrad t ht x 0) (hSup ht.1 fun x => hgrad t ht x 1)

/-- At times at most one, the covariant Hölder quantity controls the
pointwise weighted value without truncation of the time weight. -/
theorem weighted_norm_le_toReal_covHolderNormOf
    {D : ℝ → Fin 2 → (Torus2 → E) → Torus2 → E} {κ T t : ℝ} {v : ℝ → Torus2 → E}
    (hκ : 0 ≤ κ) (ht : t ∈ Ioc 0 T) (ht₁ : t ≤ 1)
    (hfin : covHolderNormOf D (-κ) T v ≠ ⊤) (x : Torus2) :
    t ^ (κ / 2) * ‖v t x‖ ≤ (covHolderNormOf D (-κ) T v).toReal := by
  have hw := Real.rpow_nonneg ht.1.le (κ / 2)
  have hle : ENNReal.ofReal (t ^ (κ / 2)) * ‖v t x‖ₑ ≤ covHolderNormOf D (-κ) T v := by
    unfold covHolderNormOf
    refine le_sup_of_le_left (le_iSup_of_le t (le_iSup_of_le ht ?_))
    rw [neg_neg, min_eq_left (Real.rpow_le_one ht.1.le ht₁ (div_nonneg hκ zero_le_two))]
    exact mul_le_mul_of_nonneg_left (le_iSup (fun y : Torus2 => ‖v t y‖ₑ) x) bot_le
  rw [← ofReal_norm, ← ENNReal.ofReal_mul hw] at hle
  exact (ENNReal.toReal_ofReal (mul_nonneg hw (norm_nonneg _))).symm.trans_le
    (ENNReal.toReal_mono hfin hle)

end YangMillsGlobal

end
