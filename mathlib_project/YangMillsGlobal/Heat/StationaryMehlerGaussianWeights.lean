/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absorption of displacement weights into Mehler Gaussians -/

public section

namespace YangMillsGlobal

private theorem mul_exp_neg_twice_le {a C x : ℝ} (hC : 0 ≤ C)
    (h : a ≤ C * (1 + x)) :
    a * Real.exp (-(2 * x)) ≤ C * Real.exp (-x) := by
  have hx : 1 + x ≤ Real.exp x := by
    simpa only [add_comm] using Real.add_one_le_exp x
  calc
    _ ≤ (C * Real.exp x) * Real.exp (-(2 * x)) :=
      mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left hx hC))
        (Real.exp_nonneg _)
    _ = C * Real.exp (-x) := by
      rw [mul_assoc, ← Real.exp_add, show x + -(2 * x) = -x by ring]

/-- Absorb the linear displacement weight into a Gaussian at half its original rate. -/
theorem add_displacement_mul_gaussian_le {t c r ℓ : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (hc : 0 < c) (hr : 0 ≤ r) (hℓ : ℓ ≤ 2 * r) :
    (t + ℓ) * Real.exp (-(2 * c * r ^ 2 / t)) ≤
      (3 + 2 / c) * Real.sqrt t * Real.exp (-(c * r ^ 2 / t)) := by
  let x := c * r ^ 2 / t
  let u := r / Real.sqrt t
  have hx : 0 ≤ x := div_nonneg (mul_nonneg hc.le (pow_nonneg hr _)) ht.le
  have hrt : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hrt₁ : Real.sqrt t ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht₁
  have hts : t ≤ Real.sqrt t := calc
    t = Real.sqrt t * Real.sqrt t := by rw [← pow_two, Real.sq_sqrt ht.le]
    _ ≤ Real.sqrt t * 1 := mul_le_mul_of_nonneg_left hrt₁ hrt.le
    _ = _ := mul_one _
  have hu : u ≤ 1 + u ^ 2 := by nlinarith only [sq_nonneg (u - 1)]
  have hux : x = c * u ^ 2 := by
    dsimp only [x, u]
    rw [div_pow, Real.sq_sqrt ht.le]
    ring
  have hru : Real.sqrt t * u = r := by
    dsimp only [u]
    rw [mul_comm, div_mul_cancel₀ _ hrt.ne']
  have hpoly : 3 + 2 * u ^ 2 ≤ (3 + 2 / c) * (1 + x) := calc
    _ = 3 + (2 / c) * x := by rw [hux, ← mul_assoc, div_mul_cancel₀ _ hc.ne']
    _ ≤ _ := by
      nlinarith only [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc.le, hx]
  have hweight : t + ℓ ≤ ((3 + 2 / c) * Real.sqrt t) * (1 + x) := calc
    _ ≤ Real.sqrt t + 2 * r := add_le_add hts hℓ
    _ = Real.sqrt t * (1 + 2 * u) := by rw [← hru]; ring
    _ ≤ Real.sqrt t * (3 + 2 * u ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hu]) hrt.le
    _ ≤ Real.sqrt t * ((3 + 2 / c) * (1 + x)) := mul_le_mul_of_nonneg_left hpoly hrt.le
    _ = _ := by ring
  rw [show -(2 * c * r ^ 2 / t) = -(2 * x) by dsimp only [x]; ring]
  exact mul_exp_neg_twice_le (by positivity) hweight

/-- Absorb the quadratic displacement weight into a Gaussian at half its original rate. -/
theorem add_displacement_sq_mul_gaussian_le {t c r ℓ : ℝ} (ht : 0 < t) (hc : 0 < c)
    (hr : 0 ≤ r) (hℓ₀ : 0 ≤ ℓ) (hℓ : ℓ ≤ 2 * r) :
    (t + ℓ ^ 2) * Real.exp (-(2 * c * r ^ 2 / t)) ≤
      (1 + 4 / c) * t * Real.exp (-(c * r ^ 2 / t)) := by
  let x := c * r ^ 2 / t
  have hx : 0 ≤ x := div_nonneg (mul_nonneg hc.le (pow_nonneg hr _)) ht.le
  have hs : ℓ ^ 2 ≤ 4 * r ^ 2 :=
    (pow_le_pow_left₀ hℓ₀ hℓ 2).trans_eq (by ring)
  have hpoly : 1 + (4 / c) * x ≤ (1 + 4 / c) * (1 + x) := by
    nlinarith only [div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hc.le, hx]
  have hweight : t + ℓ ^ 2 ≤ ((1 + 4 / c) * t) * (1 + x) := calc
    _ ≤ t + 4 * r ^ 2 := add_le_add le_rfl hs
    _ = t * (1 + (4 / c) * x) := by
      dsimp only [x]
      field_simp
    _ ≤ t * ((1 + 4 / c) * (1 + x)) := mul_le_mul_of_nonneg_left hpoly ht.le
    _ = _ := by ring
  rw [show -(2 * c * r ^ 2 / t) = -(2 * x) by dsimp only [x]; ring]
  exact mul_exp_neg_twice_le (by positivity) hweight

/-- Away from the pole, Gaussian decay absorbs the singular time powers of the cutoff terms. -/
theorem rpow_mul_gaussian_le_of_separated {t c r δ : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (hc : 0 < c) (hδ : 0 < δ) (hr : δ ≤ r) :
    (t ^ (-1 : ℝ) + t ^ (-(3 / 2) : ℝ)) * Real.exp (-(2 * c * r ^ 2 / t)) ≤
      (2 / (c * δ ^ 2)) * t ^ (-(1 / 2) : ℝ) * Real.exp (-(c * r ^ 2 / t)) := by
  let x := c * r ^ 2 / t
  have hδc : 0 < c * δ ^ 2 := mul_pos hc (pow_pos hδ _)
  have hδx : c * δ ^ 2 / t ≤ x := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hr 2) hc.le) ht.le
  have hexp : c * δ ^ 2 / t ≤ Real.exp x :=
    hδx.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x))
  have hdecay : Real.exp (-x) ≤ t / (c * δ ^ 2) := by
    rw [Real.exp_neg, ← inv_div]
    exact inv_anti₀ (div_pos hδc ht) hexp
  have hpow : t ^ (-1 : ℝ) ≤ t ^ (-(3 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by norm_num)
  have hreduce : t ^ (-(3 / 2) : ℝ) * t = t ^ (-(1 / 2) : ℝ) := calc
    _ = t ^ (-(3 / 2) : ℝ) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add ht]; norm_num
  rw [show -(2 * c * r ^ 2 / t) = -x + -x by dsimp only [x]; ring, Real.exp_add]
  calc
    _ ≤ (2 * t ^ (-(3 / 2) : ℝ)) * (Real.exp (-x) * Real.exp (-x)) := by
      rw [two_mul]
      exact mul_le_mul_of_nonneg_right (add_le_add hpow le_rfl)
        (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    _ = (2 * t ^ (-(3 / 2) : ℝ) * Real.exp (-x)) * Real.exp (-x) := by ring
    _ ≤ (2 * t ^ (-(3 / 2) : ℝ) * (t / (c * δ ^ 2))) * Real.exp (-x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdecay (by positivity))
        (Real.exp_nonneg _)
    _ = _ := calc
      _ = (2 / (c * δ ^ 2)) * (t ^ (-(3 / 2) : ℝ) * t) * Real.exp (-x) := by ring
      _ = _ := by rw [hreduce]

end YangMillsGlobal

end
