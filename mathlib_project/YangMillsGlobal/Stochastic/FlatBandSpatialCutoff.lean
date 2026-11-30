/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import YangMillsGlobal.Heat.CovariantGradientLocalization

/-! # Spatial cutoff defect for the flat-band covariance -/

public section

open MeasureTheory Set

namespace YangMillsGlobal
namespace Proofs

/-- Away from the diagonal the torus heat kernel vanishes faster than any fixed power
of the lag. This controls the off-plateau contribution to the flat covariance. -/
theorem exists_torusHeatKernel_le_pow_of_separated (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ {d : ℝ}, 0 < d → d ≤ 1 → ∀ z : Torus2, c ≤ ‖z‖ →
      torusHeatKernel d z ≤ K * d ^ k := by
  obtain ⟨C, hC, hGauss⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  let a := c ^ 2 / 8
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨C * (Nat.factorial (k + 1) : ℝ) / a ^ (k + 1), by positivity, ?_⟩
  intro d hd hd₁ z hz
  have hdist := pow_le_pow_left₀ hc.le hz 2
  have harg : -(‖z‖ ^ 2 / (8 * d)) ≤ -(a / d) := by
    apply neg_le_neg
    change (c ^ 2 / 8) / d ≤ ‖z‖ ^ 2 / (8 * d)
    rw [show (c ^ 2 / 8) / d = c ^ 2 / (8 * d) by field_simp [hd.ne']]
    exact div_le_div_of_nonneg_right hdist (by positivity)
  have hExp : Real.exp (-(a / d)) ≤
      (Nat.factorial (k + 1) : ℝ) * d ^ (k + 1) / a ^ (k + 1) := by
    have h := Real.pow_div_factorial_le_exp (a / d) (div_nonneg ha.le hd.le) (k + 1)
    calc
      _ = (Real.exp (a / d))⁻¹ := Real.exp_neg _
      _ ≤ ((a / d) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))⁻¹ :=
        inv_anti₀ (by positivity) h
      _ = _ := by rw [inv_div, div_pow, div_div_eq_mul_div]
  have hGauss' := hGauss hd hd₁ z
  calc
    torusHeatKernel d z ≤ C * Real.exp (-‖z‖ ^ 2 / (8 * d)) / d := hGauss'
    _ ≤ C * Real.exp (-(a / d)) / d := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by simpa only [neg_div] using harg))
          hC.le) hd.le
    _ ≤ C * ((Nat.factorial (k + 1) : ℝ) * d ^ (k + 1) / a ^ (k + 1)) / d :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hExp hC.le) hd.le
    _ = _ := by rw [pow_succ d]; field_simp [hd.ne', ha.ne']

/-- Removing a spatial cutoff that is one near the diagonal changes a flat two-band
covariance integral by `O(N⁻¹⁰)` on horizons at most one. The window weight includes
the two time cutoffs and the squared mollifier. -/
theorem exists_abs_integral_flatBand_spatialCutoff_defect_le {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N t : ℝ}, 1 ≤ N → 0 ≤ t → t ≤ 1 →
      ∀ (x : Torus2) (w : ℝ → ℝ) (ψ : Torus2 → ℝ),
        (∀ d, 0 < d → w d ∈ Icc (0 : ℝ) 1) →
        (∀ d, 16 < N ^ 2 * d → w d = 0) →
        (∀ y, ψ y ∈ Icc (0 : ℝ) 1) → (∀ y, ‖x - y‖ < c → ψ y = 1) →
        |∫ s in (0 : ℝ)..t, ∫ y, w (t - s) * (1 - ψ y ^ 2) *
          torusHeatKernel (t - s) (x - y) ^ 2| ≤ C / N ^ 10 := by
  obtain ⟨K, hK, hHeat⟩ := exists_torusHeatKernel_le_pow_of_separated 3 hc
  let mass := (volume : Measure Torus2).real univ
  have hMass : 0 ≤ mass := measureReal_nonneg
  let K' := K ^ 2 * (16 : ℝ) ^ 6
  have hK' : 0 < K' := by dsimp [K']; positivity
  refine ⟨K' * (mass + 1), by positivity, ?_⟩
  intro N t hN ht₀ ht₁ x w ψ hw hSupport hψ hPlateau
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  let f (s : ℝ) (y : Torus2) :=
    w (t - s) * (1 - ψ y ^ 2) * torusHeatKernel (t - s) (x - y) ^ 2
  have hPointwise (s : ℝ) (hs : s ∈ Ioo 0 t) (y : Torus2) : ‖f s y‖ ≤ K' / N ^ 10 := by
    let d := t - s
    have hd : 0 < d := sub_pos.mpr hs.2
    have hd₁ : d ≤ 1 := (sub_le_self t hs.1.le).trans ht₁
    by_cases hNear : ‖x - y‖ < c
    · simp [f, hPlateau y hNear, show 0 ≤ K' / N ^ 10 by positivity]
    by_cases hLate : 16 < N ^ 2 * d
    · simp [f, hSupport d hLate, d, show 0 ≤ K' / N ^ 10 by positivity]
    have hdBound : d ≤ 16 / N ^ 2 :=
      (le_div_iff₀ (pow_pos hN₀ 2)).mpr (by simpa [mul_comm] using le_of_not_gt hLate)
    have hDef : 0 ≤ 1 - ψ y ^ 2 := sub_nonneg.mpr (pow_le_one₀ (hψ y).1 (hψ y).2)
    have hFactor : w d * (1 - ψ y ^ 2) ≤ 1 := by
      calc
        _ ≤ 1 * (1 - ψ y ^ 2) := mul_le_mul_of_nonneg_right (hw d hd).2 hDef
        _ ≤ 1 := by rw [one_mul]; exact sub_le_self 1 (sq_nonneg _)
    have hKernel₀ : 0 ≤ torusHeatKernel d (x - y) := (torusHeatKernel_pos hd _).le
    have hKernel := hHeat hd hd₁ (x - y) (le_of_not_gt hNear)
    have hPowers : N ^ 10 ≤ N ^ 12 := pow_le_pow_right₀ hN (by decide : 10 ≤ 12)
    calc
      ‖f s y‖ = w d * (1 - ψ y ^ 2) * torusHeatKernel d (x - y) ^ 2 :=
        Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hw d hd).1 hDef) (sq_nonneg _))
      _ ≤ 1 * torusHeatKernel d (x - y) ^ 2 := mul_le_mul_of_nonneg_right hFactor (sq_nonneg _)
      _ ≤ (K * d ^ 3) ^ 2 := by
        rw [one_mul]
        exact pow_le_pow_left₀ hKernel₀ hKernel 2
      _ = K ^ 2 * d ^ 6 := by ring
      _ ≤ K ^ 2 * (16 / N ^ 2) ^ 6 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hdBound 6) (sq_nonneg _)
      _ = K' / N ^ 12 := by dsimp [K']; rw [div_pow, ← pow_mul, mul_div_assoc]
      _ ≤ K' / N ^ 10 := div_le_div_of_nonneg_left hK'.le (pow_pos hN₀ _) hPowers
  have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (a := 0) (b := t) (C := (K' / N ^ 10) * mass) (f := fun s => ∫ y, f s y) (by
      filter_upwards [Ioo_ae_eq_Ioc (μ := volume) (a := 0) (b := t)] with s hs hst
      have hPos : s ∈ Ioo 0 t := (Iff.of_eq hs).mpr (uIoc_of_le ht₀ ▸ hst)
      exact norm_integral_le_of_norm_le_const <|
        Filter.Eventually.of_forall (hPointwise s hPos))
  rw [sub_zero, abs_of_nonneg ht₀, Real.norm_eq_abs] at h
  refine h.trans ((mul_le_of_le_one_right (by positivity) ht₁).trans ?_)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hK'.le) (by positivity)

end Proofs
end YangMillsGlobal

end
