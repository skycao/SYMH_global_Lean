/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import YangMillsGlobal.Prelim.ZLemma.Step1
import YangMillsGlobal.Prelim.ZLemma.Step3
import YangMillsGlobal.Prelim.ZLemma.Step4
import YangMillsGlobal.Prelim.ZLemma.Step5

/-!
# Provider for the frozen anchor `supermartingale_Z_bound_v1`

This module proves `YangMillsGlobal.Proofs.supermartingale_Z_bound`, the exact
statement of the frozen anchor `YangMillsGlobal.supermartingale_Z_bound`
(`YangMillsGlobal/Frozen/Prelim/SupermartingaleZ.lean`, source
`prelim:lem-Z-supermartingale-bound`), assembling the helper modules
`YangMillsGlobal.Prelim.ZLemma.Step1`, `Step3`, `Step4`, `Step5`.

Consumers should use the frozen export `YangMillsGlobal.supermartingale_Z_bound`,
not this module (anchor sealed 2026-11-11).
-/

public section

namespace YangMillsGlobal.Proofs

open MeasureTheory
open scoped ENNReal

universe u

private theorem le_ofReal_max_rpow {E : ℝ≥0∞} {g p : ℝ} (hp : 0 < p)
    (h : E ^ (1 / p) ≤ ENNReal.ofReal g) : E ≤ ENNReal.ofReal (max g 0 ^ p) := by
  have h1 := ENNReal.rpow_le_rpow h hp.le
  rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one] at h1
  refine h1.trans ?_
  have e : ENNReal.ofReal g = ENNReal.ofReal (max g 0) := by
    rcases le_total g 0 with hg | hg
    · rw [max_eq_right hg, ENNReal.ofReal_of_nonpos hg, ENNReal.ofReal_zero]
    · rw [max_eq_left hg]
  rw [e, ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) hp.le]

/-- Provider for the frozen anchor `supermartingale_Z_bound_v1`. -/
theorem supermartingale_Z_bound (c K p : ℝ) (hc : 0 < c) (_hK : 1 ≤ K) (hp : 3 / 2 < p)
    (r α : ℝ) (hr₀ : 0 < r) (_hr : r < p - 1 / 2) (hα₀ : 1 / 2 < α) (hα : α < min (p - r) 1) :
    ∃ C : ℝ, ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
      (𝒢 : Filtration ℕ mΩ) (Z : ℕ → Ω → ℝ),
      (∀ m, Measurable[𝒢 m] (Z m)) →
      (∀ᵐ ω ∂P, ∀ m, 10 ≤ Z m ω) →
      (∀ m, ∀ᵐ ω ∂P,
        condLExp (𝒢 m) P (fun ω' => ENNReal.ofReal (Z (m + 1) ω' ^ p)) ω ^ (1 / p) ≤
          ENNReal.ofReal (Z m ω - c * Real.sqrt (Z m ω) / Real.log (Z m ω) + K)) →
      ∀ m : ℕ, ∀ᵐ ω ∂P,
        condLExp (𝒢 0) P (fun ω' => ENNReal.ofReal (Z m ω' ^ r)) ω ≤
          ENNReal.ofReal
            (min (Z 0 ω ^ r) (C * Z 0 ω ^ p / ((m : ℝ) + 1) ^ ((p - r) / α)) + C) := by
  have hmin := lt_min_iff.mp hα
  have hp0 : 0 < p := by linarith
  have hα0 : 0 < α := by linarith
  have hrp : r < p := by linarith
  have hαp : α ≤ p := by linarith [hmin.2]
  have hγ : 1 < (p - r) / α := (one_lt_div hα0).mpr hmin.1
  obtain ⟨R, A, hR10, hA, hRA⟩ := zLemma_exists_R_A (K := K) hc hp0 hα₀
  obtain ⟨B, hB, h3⟩ := zLemma_single_excursion hp0 hr₀ hrp hα0 hαp
    (R := R) (by linarith)
  obtain ⟨C, h5⟩ := zLemma_step5 (p := p) (r := r) (α := α) (R := R) hγ (by linarith) hr₀ hA hB
  refine ⟨C, ?_⟩
  intro Ω mΩ P _ 𝒢 Z hZ h10 hrec
  have hbound : ∀ m, ∀ᵐ ω ∂P,
      condLExp (𝒢 m) P (fun ω' => ENNReal.ofReal (Z (m + 1) ω' ^ p)) ω ≤
        ENNReal.ofReal (max (Z m ω - c * Real.sqrt (Z m ω) / Real.log (Z m ω) + K) 0 ^ p) := by
    intro m
    filter_upwards [hrec m] with ω hω
    exact le_ofReal_max_rpow hp0 hω
  have hlarge : ∀ m, ∀ᵐ ω ∂P, R < Z m ω →
      condLExp (𝒢 m) P (fun ω' => ENNReal.ofReal (Z (m + 1) ω' ^ p)) ω ≤
        ENNReal.ofReal (Z m ω ^ p - Z m ω ^ (p - α)) := by
    intro m
    filter_upwards [hbound m, h10] with ω hω h10ω hRz
    exact hω.trans (ENNReal.ofReal_le_ofReal ((hRA _ (h10ω m)).1 hRz))
  have hsmall : ∀ m, ∀ᵐ ω ∂P, Z m ω ≤ R →
      condLExp (𝒢 m) P (fun ω' => ENNReal.ofReal (Z (m + 1) ω' ^ p)) ω ≤
        ENNReal.ofReal (A ^ p) := by
    intro m
    filter_upwards [hbound m, h10] with ω hω h10ω hRz
    exact hω.trans (ENNReal.ofReal_le_ofReal ((hRA _ (h10ω m)).2 hRz))
  have h3' := h3 P 𝒢 Z hZ hlarge
  have hexc : ∀ j n : ℕ, ∀ᵐ ω ∂P,
      condLExp (𝒢 j) P ((zAbove R Z j n).indicator
          fun ω' => ENNReal.ofReal (Z (j + n) ω' ^ r)) ω ≤
        ENNReal.ofReal (B * Z j ω ^ p / ((n : ℝ) + 1) ^ ((p - r) / α)) := by
    intro j n
    filter_upwards [h3' j n] with ω hω
    exact hω.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
  have h4 := zLemma_excursion_from_below hp0 hA hB P 𝒢 Z hZ hsmall hexc
  have hnn : ∀ᵐ ω ∂P, ∀ m, 0 ≤ Z m ω := by
    filter_upwards [h10] with ω hω m using by linarith [hω m]
  exact h5 P 𝒢 Z hZ hnn (fun n => h3' 0 n) h4

end YangMillsGlobal.Proofs

end
