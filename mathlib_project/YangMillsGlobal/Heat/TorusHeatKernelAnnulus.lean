/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import YangMillsGlobal.Heat.CovariantGradientLocalization

/-! # Short-time Gaussian bounds on a separated torus annulus -/

public section

namespace YangMillsGlobal

/-- Off the diagonal the flat heat kernel gains any prescribed power of the
lag while retaining a Gaussian in the intrinsic torus distance. -/
theorem exists_torusHeatKernel_le_pow_mul_gaussian_of_separated
    (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ z : Torus2, c ≤ ‖z‖ →
      torusHeatKernel t z ≤ C * t ^ k * Real.exp (-‖z‖ ^ 2 / (16 * t)) := by
  obtain ⟨C, hC, hK⟩ := Proofs.exists_torusHeatKernel_le_gaussian_of_le_one
  let a := c ^ 2 / 16
  have ha : 0 < a := by dsimp only [a]; positivity
  refine ⟨C * ((Nat.factorial (k + 1) : ℝ) / a ^ (k + 1)), by positivity, ?_⟩
  intro t ht ht₁ z hz
  let v := ‖z‖ ^ 2 / (16 * t)
  have hav : a / t ≤ v := by
    dsimp only [a, v]
    rw [show (c ^ 2 / 16) / t = c ^ 2 / (16 * t) by ring]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hc.le hz 2) (by positivity)
  have hExp : Real.exp (-‖z‖ ^ 2 / (8 * t)) ≤ Real.exp (-(a / t)) * Real.exp (-v) := by
    calc
      _ = Real.exp (-v) * Real.exp (-v) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [v]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hav)) (Real.exp_nonneg _)
  have hDecay : Real.exp (-(a / t)) ≤
      (Nat.factorial (k + 1) : ℝ) * t ^ (k + 1) / a ^ (k + 1) := by
    have h := Real.pow_div_factorial_le_exp (a / t) (by positivity) (k + 1)
    calc
      _ = (Real.exp (a / t))⁻¹ := Real.exp_neg _
      _ ≤ ((a / t) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))⁻¹ := inv_anti₀ (by positivity) h
      _ = _ := by rw [inv_div, div_pow, div_div_eq_mul_div]
  calc
    torusHeatKernel t z ≤ C * Real.exp (-‖z‖ ^ 2 / (8 * t)) / t := hK ht ht₁ z
    _ ≤ C * ((Nat.factorial (k + 1) : ℝ) * t ^ (k + 1) / a ^ (k + 1) *
        Real.exp (-v)) / t := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hExp.trans (mul_le_mul_of_nonneg_right hDecay (Real.exp_nonneg _))) hC.le) ht.le
    _ = _ := by
      rw [pow_succ t]
      field_simp [ht.ne', ha.ne']
      simp only [v, mul_comm t (16 : ℝ)]

/-- For the derivative on the small centered chart, the annular bound retains
the same Gaussian and any prescribed power of the lag (TeX L5257–5265). -/
theorem exists_abs_torusPartial_torusHeatKernel_le_pow_mul_gaussian_of_separated
    (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ (z : Fin 2 → ℝ) (j : Fin 2),
      |z j| ≤ 1 / 10 → c ≤ ‖torusProj z‖ →
        |torusPartial j (torusHeatKernel t) (torusProj z)| ≤
          C * t ^ k * Real.exp (-‖torusProj z‖ ^ 2 / (16 * t)) := by
  obtain ⟨A, hA, hK⟩ := exists_torusHeatKernel_le_pow_mul_gaussian_of_separated (k + 1) hc
  obtain ⟨C, hC, hRem⟩ := exists_abs_two_mul_torusPartial_torusHeatKernel_add_le
  refine ⟨(C + 1) * A, by positivity, ?_⟩
  intro t ht ht₁ z j hz hcZ
  let H := torusHeatKernel t (torusProj z)
  let D := torusPartial j (torusHeatKernel t) (torusProj z)
  have hH : 0 ≤ H := (torusHeatKernel_pos ht _).le
  have htri : 2 * |D| ≤ |2 * D + H * (z j / t)| + H * (|z j| / t) := by
    calc
      2 * |D| = |(2 * D + H * (z j / t)) + -(H * (z j / t))| := by
        rw [add_neg_cancel_right, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      _ ≤ _ := by
        simpa only [abs_neg, abs_mul, abs_div, abs_of_pos ht, abs_of_nonneg hH] using
          abs_add_le (2 * D + H * (z j / t)) (-(H * (z j / t)))
  have hpow : t ^ 10 ≤ t⁻¹ := (pow_le_one₀ ht.le ht₁).trans ((one_le_inv₀ ht).2 ht₁)
  have hz' : |z j| / t ≤ t⁻¹ := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right (hz.trans (by norm_num)) ht.le
  have hD : |D| ≤ (C + 1) * t⁻¹ * H := by
    have hb : 2 * |D| ≤ (C + 1) * t⁻¹ * H :=
      htri.trans <| calc
        _ ≤ C * t ^ 10 * H + H * (|z j| / t) := add_le_add (hRem t ht ht₁ z j hz) le_rfl
        _ ≤ C * t⁻¹ * H + H * t⁻¹ := add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC) hH)
          (mul_le_mul_of_nonneg_left hz' hH)
        _ = _ := by ring
    linarith only [hb, abs_nonneg D]
  calc
    |D| ≤ (C + 1) * t⁻¹ * H := hD
    _ ≤ (C + 1) * t⁻¹ * (A * t ^ (k + 1) * Real.exp (-‖torusProj z‖ ^ 2 / (16 * t))) :=
      mul_le_mul_of_nonneg_left (hK ht ht₁ _ hcZ) (by positivity)
    _ = _ := by rw [pow_succ t]; field_simp [ht.ne']

end YangMillsGlobal

end
