/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalLagBandSlabTimeMoments

import YangMillsGlobal.Stochastic.CylindricalLagBandSlabBoxes
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # Dyadic decay of flat-smoothed band suprema on positive slabs -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace YangMillsGlobal

private theorem exists_terminalSlab_chaining_factor_le :
    ∃ J : ℝ, 0 < J ∧ ∀ p : ℝ, 8 ≤ p → (2 : ℝ≥0∞) ^ (4 / p) *
      (1 - (2 : ℝ≥0∞) ^ (4 / p - 1))⁻¹ ≤ ENNReal.ofReal J := by
  let g : ℝ≥0∞ := (1 - (2 : ℝ≥0∞) ^ (-(1 / 2) : ℝ))⁻¹
  have hg : g ≠ ⊤ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt
    (ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))).ne'
  refine ⟨2 * g.toReal + 1, by positivity, fun p hp => ?_⟩
  have hdiv : 4 / p ≤ (1 / 2 : ℝ) := calc
    _ ≤ (4 : ℝ) / 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp
    _ = _ := by norm_num
  have hpow : (2 : ℝ≥0∞) ^ (4 / p) ≤ 2 := by
    simpa only [ENNReal.rpow_one] using
      ENNReal.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num)
        (hdiv.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
  have hInv : (1 - (2 : ℝ≥0∞) ^ (4 / p - 1))⁻¹ ≤ g :=
    ENNReal.inv_le_inv' (tsub_le_tsub_left
      (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith only [hdiv] : 4 / p - 1 ≤ -(1 / 2 : ℝ))) 1)
  calc
    _ ≤ 2 * g := mul_le_mul' hpow hInv
    _ = ENNReal.ofReal (2 * g.toReal) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_toReal hg]
      norm_num
    _ ≤ _ := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)

private theorem lagBand_terminalSlab_box_count_rpow_le {T N r p : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hN : 1 ≤ N) (hr : 0 < r) (hp : 1 ≤ p) :
    let C := 2 * (2 * Real.pi + 1) ^ 2
    ((T / (N ^ 2)⁻¹ + 1) * ((2 * Real.pi + 1) ^ 2 / r)) ^ p⁻¹ ≤
      C * (N ^ (2 / p) * r ^ (-1 / p)) := by
  intro C
  have hN₀ : 0 ≤ N := zero_le_one.trans hN
  have hN₂ : 1 ≤ N ^ 2 := one_le_pow₀ hN
  have hC : 1 ≤ C := by
    dsimp only [C]
    have hπ : 1 ≤ 2 * Real.pi + 1 := by linarith only [Real.pi_pos]
    exact (one_le_pow₀ hπ).trans (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))
  have hCount : (T / (N ^ 2)⁻¹ + 1) * ((2 * Real.pi + 1) ^ 2 / r) ≤ C * N ^ 2 / r := by
    rw [div_inv_eq_mul]
    have h := add_le_add (mul_le_of_le_one_left (sq_nonneg N) hT₁) hN₂
    exact (mul_le_mul_of_nonneg_right h (div_nonneg (sq_nonneg _) hr.le)).trans_eq
      (by dsimp only [C]; ring)
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  have hCpow : C ^ p⁻¹ ≤ C := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hC (inv_le_one_of_one_le₀ hp)
  calc
    _ ≤ (C * N ^ 2 / r) ^ p⁻¹ :=
      Real.rpow_le_rpow (by positivity) hCount (inv_nonneg.mpr hp₀)
    _ = C ^ p⁻¹ * (N ^ (2 / p) * r ^ (-1 / p)) := by
      rw [Real.div_rpow (mul_nonneg (zero_le_one.trans hC) (sq_nonneg _)) hr.le,
        Real.mul_rpow (zero_le_one.trans hC) (sq_nonneg _),
        ← Real.rpow_natCast, ← Real.rpow_mul hN₀,
        show (-1 : ℝ) / p = -p⁻¹ by ring, Real.rpow_neg hr.le, div_eq_mul_inv,
        show (↑(2 : ℕ) : ℝ) * p⁻¹ = 2 / p by norm_num [div_eq_mul_inv]]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hCpow (by positivity)

/-- The point and directional increment moments at heat smoothing scale `r`
give a weighted slab supremum with decay in both the lag band and the
smoothing scale. The latter power is summable over dyadic smoothing times. -/
theorem exists_eLpNorm_iSup_terminalSlab_torus_le_dyadic_decay
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} :
    ∃ K : ℝ, 0 < K ∧ ∀ {κ N r T a b A p : ℝ},
      0 < κ → κ ≤ 1 → 1 ≤ N → 0 < r → r ≤ 1 → 0 < T → T ≤ 1 →
      0 ≤ a → a ≤ b → b ≤ T → 0 ≤ A → 8 / κ ≤ p →
      ∀ (Z : (Icc a b × Torus2) × Ω → ℝ), Measurable Z →
      (∀ ω, Continuous fun z => Z (z, ω)) →
      let L := A * min 1 (N * Real.sqrt r)⁻¹
      (∀ t x, eLpNorm (fun ω => Z ((t, x), ω)) (ENNReal.ofReal p) P ≤ ENNReal.ofReal L) →
      (∀ (s t : Icc a b) (x y : Fin 2 → ℝ),
        eLpNorm (fun ω => Z ((s, torusProj x), ω) - Z ((t, torusProj y), ω))
          (ENNReal.ofReal p) P ≤ ENNReal.ofReal
            (L * (N ^ 2 * |(s : ℝ) - t| + (|x 0 - y 0| + |x 1 - y 1|) / Real.sqrt r))) →
      let Y (ω : Ω) := ENNReal.ofReal (r ^ (κ / 2)) * (⨆ z : Icc a b × Torus2, ‖Z (z, ω)‖ₑ)
      AEStronglyMeasurable Y P ∧ eLpNorm Y (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (K * A * N ^ (-κ / 4) * r ^ (κ / 8)) := by
  obtain ⟨J, hJ, hJbound⟩ := exists_terminalSlab_chaining_factor_le
  let C := 2 * (2 * Real.pi + 1) ^ 2
  have hC : 0 < C := by dsimp only [C]; positivity
  let K := C * (4 * J + 1)
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  intro κ N r T a b A p hκ hκ₁ hN hr hr₁ hT hT₁ ha hab hb hA hp Z hZ hCont L hPoint hInc Y
  have hp₈ : 8 ≤ p := ((le_div_iff₀ hκ).2 (by linarith only [hκ₁])).trans hp
  have hp₁ : 1 ≤ p := (by norm_num : (1 : ℝ) ≤ 8).trans hp₈
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hL : 0 ≤ L := mul_nonneg hA (le_min zero_le_one (by positivity))
  have hR : 0 < (N ^ 2)⁻¹ := inv_pos.mpr (pow_pos hN₀ _)
  obtain ⟨hMeas, hBound⟩ := eLpNorm_iSup_terminalSlab_torus_le
    hR hr hr₁ hT ha hab hb hp₁ hL hL Z hZ hCont hPoint
    (fun s t x y => by
      simpa only [div_inv_eq_mul, mul_comm |(s : ℝ) - t|, mul_add] using hInc s t x y)
  refine ⟨(aemeasurable_const.mul hMeas.aemeasurable).aestronglyMeasurable, ?_⟩
  dsimp only [Y]
  rw [eLpNorm_const_mul_ennreal hMeas]
  let B := (T / (N ^ 2)⁻¹ + 1) * ((2 * Real.pi + 1) ^ 2 / r)
  have hBox : (ENNReal.ofReal B) ^ p⁻¹ ≤
      ENNReal.ofReal (C * (N ^ (2 / p) * r ^ (-1 / p))) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by dsimp only [B]; positivity)
      (inv_nonneg.mpr (zero_le_one.trans hp₁))]
    exact ENNReal.ofReal_le_ofReal (lagBand_terminalSlab_box_count_rpow_le hT hT₁ hN hr hp₁)
  have hLocal : ENNReal.ofReal (2 * (L + L)) * (2 : ℝ≥0∞) ^ (4 / p) *
        (1 - (2 : ℝ≥0∞) ^ (4 / p - 1))⁻¹ + ENNReal.ofReal L ≤
      ENNReal.ofReal ((4 * J + 1) * L) := by
    rw [mul_assoc]
    calc
      _ ≤ ENNReal.ofReal (2 * (L + L)) * ENNReal.ofReal J + ENNReal.ofReal L :=
        add_le_add (mul_le_mul_right (hJbound p hp₈) _) le_rfl
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (L + L)),
          ← ENNReal.ofReal_add (by positivity) hL]
        congr 1
        ring
  let H := N ^ (2 / p) * r ^ (-1 / p)
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  calc
    _ ≤ ENNReal.ofReal (r ^ (κ / 2)) *
        (ENNReal.ofReal (C * H) * ENNReal.ofReal ((4 * J + 1) * L)) :=
      mul_le_mul_right (hBound.trans (mul_le_mul' hBox hLocal)) _
    _ = ENNReal.ofReal (K * A *
        (N ^ (2 / p) * r ^ (κ / 2 - 1 / p) * min 1 (N * Real.sqrt r)⁻¹)) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hC.le hH),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
      congr 1
      dsimp only [H, K, L]
      simp only [sub_eq_add_neg, Real.rpow_add hr, neg_div]
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      have h := lagBand_heatSmoothing_dyadic_decay hκ hκ₁ hN hr hr₁ hp
      exact (mul_le_mul_of_nonneg_left h (by dsimp only [K]; positivity)).trans_eq (by ring))

/-- Sum the weighted slab suprema at dyadic smoothing times. The higher
moments bound their first moments on the probability space. -/
theorem lintegral_tsum_cylindricalDyadicRadius_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p α : ℝ} (hp : 1 ≤ p) (hα : 0 < α)
    {Y : ℕ → Ω → ℝ≥0∞} (hY : ∀ m, AEMeasurable (Y m) P) (B : ℝ≥0∞)
    (hB : ∀ m, eLpNorm (Y m) (ENNReal.ofReal p) P ≤
      B * ENNReal.ofReal (cylindricalDyadicRadius 1 m) ^ α) :
    AEMeasurable (fun ω => ∑' m, Y m ω) P ∧
      (∫⁻ ω, ∑' m, Y m ω ∂P) ≤
        B * ((2 : ℝ≥0∞) ^ (-α) * (1 - (2 : ℝ≥0∞) ^ (-α))⁻¹) := by
  refine ⟨AEMeasurable.tsum hY, ?_⟩
  rw [lintegral_tsum hY]
  calc
    _ ≤ ∑' m, B * ENNReal.ofReal (cylindricalDyadicRadius 1 m) ^ α := by
      refine tsum_le_tsum fun m => ?_
      have h := eLpNorm_le_eLpNorm_of_exponent_le (f := Y m) (μ := P)
        (show (1 : ℝ≥0∞) ≤ ENNReal.ofReal p by
          simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
      rw [eLpNorm_one_eq_lintegral_enorm (hY m).aestronglyMeasurable] at h
      exact (by simpa only [enorm_eq_self] using h.trans (hB m))
    _ = _ := by
      rw [tsum_cylindricalDyadicRadius_rpow hα B, ENNReal.ofReal_one, ENNReal.one_rpow, mul_one]

end YangMillsGlobal

end
