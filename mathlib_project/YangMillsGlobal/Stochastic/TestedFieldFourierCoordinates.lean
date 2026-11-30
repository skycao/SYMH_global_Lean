/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Almost-sure polynomial growth of tested Fourier coordinates

Internal helpers for #106/#107: the fixed-time distribution carried by `Ψ_B` is synthesized
from its cosine and sine coordinates once those grow at most polynomially. This file
supplies the almost-sure growth step, independently of any covariance structure.

* `lintegral_tsum_weight_mul_enorm_sq_le`: Tonelli for a weighted sum of squared coordinates.
* `ae_tsum_weight_mul_enorm_sq_lt_top`: the weighted sum is almost surely finite.
* `ae_enorm_sq_le_div_weight`: on that common event every coordinate is bounded by the
  weighted sum divided by its weight.
* `ae_exists_abs_le_mul_one_add_abs_mul_one_add_abs`: on `ℤ²`, a sample-dependent finite
  constant gives quadratic growth `|X k ω| ≤ K (1 + |k₀|)(1 + |k₁|)` for every `k`.
-/

public section

open Filter MeasureTheory
open scoped ENNReal

namespace YangMillsGlobal

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ### Generic countable coordinate families -/

private theorem aemeasurable_weight_mul_enorm_sq {X : ι → Ω → ℝ}
    (hX : ∀ k, AEMeasurable (X k) μ) (w : ι → ℝ≥0∞) (k : ι) :
    AEMeasurable (fun ω => w k * ‖X k ω‖ₑ ^ 2) μ :=
  ((hX k).enorm.pow_const 2).const_mul (w k)

/-- Tonelli bound for a weighted sum of squared coordinates with uniformly bounded second
moments. -/
theorem lintegral_tsum_weight_mul_enorm_sq_le [Countable ι] {X : ι → Ω → ℝ}
    (hX : ∀ k, AEMeasurable (X k) μ) {C : ℝ≥0∞} (hC : ∀ k, ∫⁻ ω, ‖X k ω‖ₑ ^ 2 ∂μ ≤ C)
    (w : ι → ℝ≥0∞) :
    ∫⁻ ω, ∑' k, w k * ‖X k ω‖ₑ ^ 2 ∂μ ≤ (∑' k, w k) * C := by
  rw [lintegral_tsum (f := fun k ω => w k * ‖X k ω‖ₑ ^ 2)
    (aemeasurable_weight_mul_enorm_sq hX w)]
  calc ∑' k, ∫⁻ ω, w k * ‖X k ω‖ₑ ^ 2 ∂μ
      = ∑' k, w k * ∫⁻ ω, ‖X k ω‖ₑ ^ 2 ∂μ :=
        tsum_congr fun k => lintegral_const_mul'' (w k) ((hX k).enorm.pow_const 2)
    _ ≤ ∑' k, w k * C := tsum_le_tsum fun k => mul_le_mul_right (hC k) (w k)
    _ = (∑' k, w k) * C := ENNReal.tsum_mul_right

/-- With summable weights and uniformly bounded second moments, the weighted sum of squared
coordinates is almost surely finite. -/
theorem ae_tsum_weight_mul_enorm_sq_lt_top [Countable ι] {X : ι → Ω → ℝ}
    (hX : ∀ k, AEMeasurable (X k) μ) {C : ℝ≥0∞} (hCtop : C ≠ ∞)
    (hC : ∀ k, ∫⁻ ω, ‖X k ω‖ₑ ^ 2 ∂μ ≤ C) {w : ι → ℝ≥0∞} (hw : ∑' k, w k ≠ ∞) :
    ∀ᵐ ω ∂μ, ∑' k, w k * ‖X k ω‖ₑ ^ 2 < ∞ := by
  have hmeas : AEMeasurable (fun ω => ∑' k, w k * ‖X k ω‖ₑ ^ 2) μ :=
    AEMeasurable.tsum (f := fun k ω => w k * ‖X k ω‖ₑ ^ 2)
      (aemeasurable_weight_mul_enorm_sq hX w)
  have hfin : ∫⁻ ω, ∑' k, w k * ‖X k ω‖ₑ ^ 2 ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hw hCtop)
      (lintegral_tsum_weight_mul_enorm_sq_le hX hC w)
  exact ae_lt_top' hmeas hfin

/-- On one common almost-sure event, each squared coordinate is bounded by a finite
sample-dependent constant divided by its (strictly positive) weight. -/
theorem ae_enorm_sq_le_div_weight [Countable ι] {X : ι → Ω → ℝ}
    (hX : ∀ k, AEMeasurable (X k) μ) {C : ℝ≥0∞} (hCtop : C ≠ ∞)
    (hC : ∀ k, ∫⁻ ω, ‖X k ω‖ₑ ^ 2 ∂μ ≤ C) {w : ι → ℝ≥0∞} (hw : ∑' k, w k ≠ ∞)
    (hpos : ∀ k, 0 < w k) :
    ∀ᵐ ω ∂μ, ∃ M : ℝ≥0∞, M < ∞ ∧ ∀ k, ‖X k ω‖ₑ ^ 2 ≤ M / w k := by
  filter_upwards [ae_tsum_weight_mul_enorm_sq_lt_top hX hCtop hC hw] with ω hω
  refine ⟨_, hω, fun k => ?_⟩
  rw [ENNReal.le_div_iff_mul_le (Or.inl (hpos k).ne')
    (Or.inl (ne_top_of_tsum_ne_top hw k)), mul_comm]
  exact le_tsum (fun j => w j * ‖X j ω‖ₑ ^ 2) k

/-! ### Coordinates indexed by `ℤ²` -/

/-- The product weight `(1 + |k₀|)⁻² (1 + |k₁|)⁻²` on `ℤ²`. -/
@[expose] noncomputable def fourierCoordWeight (k : Fin 2 → ℤ) : ℝ :=
  ((1 + |(k 0 : ℝ)|) ^ 2)⁻¹ * ((1 + |(k 1 : ℝ)|) ^ 2)⁻¹

theorem fourierCoordWeight_pos (k : Fin 2 → ℤ) : 0 < fourierCoordWeight k := by
  unfold fourierCoordWeight
  positivity

private theorem fourierCoord_summable_nat :
    Summable fun n : ℕ => ((1 + (n : ℝ)) ^ 2)⁻¹ := by
  refine ((summable_nat_add_iff 1).mpr
    (Real.summable_nat_pow_inv.mpr one_lt_two)).congr fun n => ?_
  simp only [Nat.cast_add, Nat.cast_one]
  rw [add_comm]

private theorem fourierCoord_summable_int :
    Summable fun n : ℤ => ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa only [Int.cast_natCast, Nat.abs_cast] using fourierCoord_summable_nat
  · simpa only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]
      using fourierCoord_summable_nat

theorem summable_fourierCoordWeight : Summable fourierCoordWeight := by
  have h1 := fourierCoord_summable_int
  have hp := h1.mul_of_nonneg h1
    (fun n => inv_nonneg.2 (pow_nonneg (by positivity) 2))
    (fun n => inv_nonneg.2 (pow_nonneg (by positivity) 2))
  exact (hp.comp_injective (finTwoArrowEquiv ℤ).injective).congr fun k => rfl

theorem tsum_ofReal_fourierCoordWeight_ne_top :
    ∑' k, ENNReal.ofReal (fourierCoordWeight k) ≠ ∞ := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (fourierCoordWeight_pos k).le)
    summable_fourierCoordWeight]
  exact ENNReal.ofReal_ne_top

private theorem ofReal_fourierCoordWeight_mul_enorm_sq (k : Fin 2 → ℤ) (x : ℝ) :
    ENNReal.ofReal (fourierCoordWeight k) * ‖x‖ₑ ^ 2 =
      ENNReal.ofReal (fourierCoordWeight k * x ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg x), Real.norm_eq_abs, sq_abs,
    ← ENNReal.ofReal_mul (fourierCoordWeight_pos k).le]

private theorem fourierCoordWeight_eq (k : Fin 2 → ℤ) :
    fourierCoordWeight k = (((1 + |(k 0 : ℝ)|) * (1 + |(k 1 : ℝ)|)) ^ 2)⁻¹ := by
  simp only [fourierCoordWeight, mul_pow, mul_inv]

/-- Quadratic growth of `ℤ²`-indexed coordinates with uniformly bounded second moments: on one
almost-sure event a finite sample-dependent constant `K` gives
`|X k ω| ≤ K (1 + |k₀|)(1 + |k₁|)` for every `k`. -/
theorem ae_exists_abs_le_mul_one_add_abs_mul_one_add_abs {X : (Fin 2 → ℤ) → Ω → ℝ}
    (hX : ∀ k, AEMeasurable (X k) μ) {C : ℝ≥0∞} (hCtop : C ≠ ∞)
    (hC : ∀ k, ∫⁻ ω, ‖X k ω‖ₑ ^ 2 ∂μ ≤ C) :
    ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 ≤ K ∧ ∀ k : Fin 2 → ℤ,
      |X k ω| ≤ K * ((1 + |(k 0 : ℝ)|) * (1 + |(k 1 : ℝ)|)) := by
  filter_upwards [ae_tsum_weight_mul_enorm_sq_lt_top hX hCtop hC
    tsum_ofReal_fourierCoordWeight_ne_top] with ω hω
  refine ⟨Real.sqrt (∑' j, ENNReal.ofReal (fourierCoordWeight j) * ‖X j ω‖ₑ ^ 2).toReal,
    Real.sqrt_nonneg _, fun k => ?_⟩
  have hle : ENNReal.ofReal (fourierCoordWeight k) * ‖X k ω‖ₑ ^ 2 ≤
      ∑' j, ENNReal.ofReal (fourierCoordWeight j) * ‖X j ω‖ₑ ^ 2 :=
    le_tsum (fun j => ENNReal.ofReal (fourierCoordWeight j) * ‖X j ω‖ₑ ^ 2) k
  rw [ofReal_fourierCoordWeight_mul_enorm_sq, ENNReal.ofReal_le_iff_le_toReal hω.ne,
    fourierCoordWeight_eq, inv_mul_le_iff₀ (by positivity)] at hle
  have ha : 0 ≤ (1 + |(k 0 : ℝ)|) * (1 + |(k 1 : ℝ)|) := by positivity
  calc |X k ω| ≤ Real.sqrt (((1 + |(k 0 : ℝ)|) * (1 + |(k 1 : ℝ)|)) ^ 2 *
        (∑' j, ENNReal.ofReal (fourierCoordWeight j) * ‖X j ω‖ₑ ^ 2).toReal) :=
        Real.abs_le_sqrt hle
    _ = _ := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha]
      ring

end YangMillsGlobal
