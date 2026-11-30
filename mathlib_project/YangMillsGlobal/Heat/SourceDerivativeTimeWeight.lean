/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.AdmissibleTimeScale

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Real.Sqrt

/-! # Time integration of the `min s (t - s)` weight

This internal estimate integrates the lag weight in the scalar source-derivative `L^p` bound. -/

public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace YangMillsGlobal

private theorem sourceTimeWeight_le {a t s : ℝ} (hs : s ∈ Ioo 0 t) :
    s ^ (-a) / Real.sqrt (min s (t - s)) ≤
      s ^ (-(1 / 2 + a)) * (t - s) ^ (-(0 : ℝ)) + s ^ (-a) * (t - s) ^ (-(1 / 2 : ℝ)) := by
  have hs0 : 0 < s := hs.1
  have hd0 : 0 < t - s := sub_pos.2 hs.2
  have e1 : s ^ (-(1 / 2 + a)) = s ^ (-a) * (Real.sqrt s)⁻¹ := by
    rw [show -(1 / 2 + a) = -a + -(1 / 2 : ℝ) by ring, Real.rpow_add hs0,
      Real.rpow_neg hs0.le (1 / 2), Real.sqrt_eq_rpow]
  have e2 : (t - s) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (t - s))⁻¹ := by
    rw [Real.rpow_neg hd0.le, Real.sqrt_eq_rpow]
  have hp : 0 < s ^ (-a) := Real.rpow_pos_of_pos hs0 _
  rw [neg_zero, Real.rpow_zero, mul_one, e1, e2, div_eq_mul_inv, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hp.le
  rcases le_total s (t - s) with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (inv_nonneg.2 (Real.sqrt_nonneg _))
  · rw [min_eq_right h]
    exact le_add_of_nonneg_left (inv_nonneg.2 (Real.sqrt_nonneg _))

private theorem continuousOn_sourceTimeWeight {a t : ℝ} :
    ContinuousOn (fun s : ℝ => s ^ (-a) / Real.sqrt (min s (t - s))) (Ioo 0 t) := by
  apply ContinuousOn.div
  · exact fun s hs =>
      (Real.continuousAt_rpow_const s (-a) (Or.inl hs.1.ne')).continuousWithinAt
  · have hmin : Continuous (fun s : ℝ => min s (t - s)) :=
      continuous_id.min (continuous_const.sub continuous_id)
    exact (Real.continuous_sqrt.comp hmin).continuousOn
  · intro s hs
    exact (Real.sqrt_pos.2 (lt_min hs.1 (sub_pos.2 hs.2))).ne'

/-- Time integral of the weight `s ^ (-a) / √(min s (t - s))`: integrable on `(0, t)` and
bounded by `C * t ^ (1/2 - a)` for `a < 1/2`. -/
theorem exists_sourceTimeWeight_integral_le {a : ℝ} (ha : a < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
      IntervalIntegrable (fun s : ℝ => s ^ (-a) / Real.sqrt (min s (t - s))) volume 0 t ∧
      (∫ s in 0..t, s ^ (-a) / Real.sqrt (min s (t - s))) ≤ C * t ^ (1 / 2 - a) := by
  obtain ⟨K, hK, hKt⟩ := exists_volterraPower_integral (a := 0) (b := 1 / 2 + a)
    (by norm_num) (by linarith)
  obtain ⟨L, hL, hLt⟩ := exists_volterraPower_integral (a := 1 / 2) (b := a)
    (by norm_num) (by linarith)
  refine ⟨K + L + 1, by positivity, fun t ht => ?_⟩
  obtain ⟨hI1, hE1⟩ := hKt t ht
  obtain ⟨hI2, hE2⟩ := hLt t ht
  let f : ℝ → ℝ := fun s => s ^ (-a) / Real.sqrt (min s (t - s))
  let d : ℝ → ℝ := fun s =>
    s ^ (-(1 / 2 + a)) * (t - s) ^ (-(0 : ℝ)) + s ^ (-a) * (t - s) ^ (-(1 / 2 : ℝ))
  have hD : IntervalIntegrable d volume 0 t := hI1.add hI2
  have hNonneg : ∀ s ∈ Ioo 0 t, 0 ≤ f s := fun s hs =>
    div_nonneg (Real.rpow_nonneg hs.1.le _) (Real.sqrt_nonneg _)
  have hBound : ∀ s ∈ Ioo 0 t, f s ≤ d s := fun s hs => sourceTimeWeight_le hs
  have hI : IntervalIntegrable f volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le] at hD ⊢
    apply hD.mono' (continuousOn_sourceTimeWeight.aestronglyMeasurable measurableSet_Ioo)
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    exact Eventually.of_forall fun s hs => by
      rw [Real.norm_of_nonneg (hNonneg s hs)]
      exact hBound s hs
  refine ⟨hI, (intervalIntegral.integral_mono_on_of_le_Ioo ht.le hI hD hBound).trans ?_⟩
  change (∫ s in 0..t, d s) ≤ _
  dsimp only [d]
  rw [intervalIntegral.integral_add hI1 hI2, hE1, hE2,
    show 1 - 0 - (1 / 2 + a) = 1 / 2 - a by ring, show 1 - 1 / 2 - a = 1 / 2 - a by ring]
  have hpos : 0 < t ^ (1 / 2 - a) := Real.rpow_pos_of_pos ht _
  have : (K + L + 1) * t ^ (1 / 2 - a) =
      K * t ^ (1 / 2 - a) + L * t ^ (1 / 2 - a) + t ^ (1 / 2 - a) := by
    ring
  linarith

/-- Specialization `a = (α + κ) / 2`, multiplied by `t ^ (α / 2)`. -/
theorem exists_sourceTimeWeight_integral_le_mul {α κ : ℝ} (h : α + κ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
      IntervalIntegrable
        (fun s : ℝ => s ^ (-((α + κ) / 2)) / Real.sqrt (min s (t - s))) volume 0 t ∧
      t ^ (α / 2) * (∫ s in 0..t, s ^ (-((α + κ) / 2)) / Real.sqrt (min s (t - s))) ≤
        C * t ^ ((1 - κ) / 2) := by
  obtain ⟨C, hC, hCt⟩ := exists_sourceTimeWeight_integral_le (a := (α + κ) / 2) (by linarith)
  refine ⟨C, hC, fun t ht => ⟨(hCt t ht).1, ?_⟩⟩
  refine ((mul_le_mul_of_nonneg_left (hCt t ht).2 (Real.rpow_nonneg ht.le _))).trans_eq ?_
  rw [mul_left_comm, ← Real.rpow_add ht,
    show α / 2 + (1 / 2 - (α + κ) / 2) = (1 - κ) / 2 by ring]

end YangMillsGlobal

end
