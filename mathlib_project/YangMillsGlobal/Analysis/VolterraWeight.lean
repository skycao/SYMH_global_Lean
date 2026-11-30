/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# A weighted Volterra integral estimate

The exponential weight controls the time kernel of a one-spatial-derivative
heat estimate. The rate is uniform over the interval and integrand scale.
-/

public section

open MeasureTheory Set
open scoped Topology

namespace YangMillsGlobal

private theorem integrableOn_exp_neg_mul_rpow {rate power : ℝ} (hRate : 0 < rate)
    (hPower : -1 < power) :
    IntegrableOn (fun τ : ℝ => Real.exp (-(rate * τ)) * τ ^ power) (Ioi 0) := by
  simpa only [Real.rpow_one, ← neg_mul, mul_comm] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hPower zero_lt_one hRate)

private theorem integrableOn_weakly_singular_weight {rate : ℝ} (hRate : 0 < rate) :
    IntegrableOn (fun τ : ℝ => Real.exp (-(rate * τ)) * (1 + τ ^ (-(1 / 2 : ℝ)))) (Ioi 0) := by
  have hExp := integrableOn_exp_neg_mul_rpow hRate (power := 0) (by norm_num)
  have hSing := integrableOn_exp_neg_mul_rpow hRate (power := -(1 / 2 : ℝ)) (by norm_num)
  have h := hExp.add hSing
  change IntegrableOn (fun τ : ℝ => Real.exp (-(rate * τ)) * τ ^ (0 : ℝ) +
    Real.exp (-(rate * τ)) * τ ^ (-(1 / 2 : ℝ))) (Ioi 0) at h
  simpa only [mul_add, mul_one, Real.rpow_zero] using h

/-- The exponential weight makes the Volterra kernel integrable uniformly in the time horizon. -/
theorem integral_weakly_singular_weight_Ioi {rate : ℝ} (hRate : 0 < rate) :
    (∫ τ : ℝ in Ioi 0, Real.exp (-(rate * τ)) * (1 + τ ^ (-(1 / 2 : ℝ)))) =
      1 / rate + (1 / rate) ^ (1 / 2 : ℝ) * Real.sqrt Real.pi := by
  have hExp : IntegrableOn (fun τ : ℝ => Real.exp (-(rate * τ))) (Ioi 0) := by
    simpa only [Real.rpow_zero, mul_one] using
      (integrableOn_exp_neg_mul_rpow hRate (power := 0) (by norm_num))
  have hSing := integrableOn_exp_neg_mul_rpow hRate (power := -(1 / 2 : ℝ)) (by norm_num)
  have h1 : (∫ τ : ℝ in Ioi 0, Real.exp (-(rate * τ))) = 1 / rate := by
    simpa [neg_mul] using integral_exp_mul_Ioi (neg_lt_zero.mpr hRate) (0 : ℝ)
  have hHalf : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
  have h2 :
      (∫ τ : ℝ in Ioi 0, Real.exp (-(rate * τ)) * τ ^ (-(1 / 2 : ℝ))) =
        (1 / rate) ^ (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    simpa only [hHalf, Real.Gamma_one_half_eq, mul_comm] using
      Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (by norm_num) hRate
  calc
    _ = ∫ τ : ℝ in Ioi 0, Real.exp (-(rate * τ)) + Real.exp (-(rate * τ)) * τ ^ (-(1 / 2 : ℝ)) := by
      simp only [mul_add, mul_one]
    _ = _ := by rw [integral_add hExp hSing, h1, h2]

/-- The bound for a weighted scalar kernel on any forward time interval. -/
theorem intervalIntegral_weakly_singular_weight_le {rate a t : ℝ} (hRate : 0 < rate) (hat : a ≤ t) :
    (∫ s in a..t, Real.exp (-(rate * (t - s))) * (1 + (t - s) ^ (-(1 / 2 : ℝ)))) ≤
      1 / rate + (1 / rate) ^ (1 / 2 : ℝ) * Real.sqrt Real.pi := by
  let f (τ : ℝ) := Real.exp (-(rate * τ)) * (1 + τ ^ (-(1 / 2 : ℝ)))
  change (∫ s in a..t, f (t - s)) ≤ _
  rw [intervalIntegral.integral_comp_sub_left, sub_self,
    intervalIntegral.integral_of_le (sub_nonneg.mpr hat),
    ← integral_weakly_singular_weight_Ioi hRate]
  apply setIntegral_mono_set (integrableOn_weakly_singular_weight hRate)
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with τ hτ
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg zero_le_one (Real.rpow_nonneg hτ.le _))
  · exact Filter.Eventually.of_forall fun τ hτ => hτ.1
/-- A single exponential rate controls the weighted Volterra kernel on every subinterval. -/
theorem exists_weakly_singular_weight_lt {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ rate : ℝ, 0 < rate ∧ ∀ a t : ℝ, a ≤ t →
      C * (∫ s in a..t, Real.exp (-(rate * (t - s))) *
        (1 + (t - s) ^ (-(1 / 2 : ℝ)))) < ε := by
  have hInv : Filter.Tendsto (fun rate : ℝ => 1 / rate) Filter.atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero : Filter.Tendsto (fun x : ℝ => x⁻¹)
      Filter.atTop (𝓝 0))
  have hSqrt : Filter.Tendsto (fun rate : ℝ => Real.sqrt (1 / rate)) Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp hInv
  have hLimit :
      Filter.Tendsto (fun rate : ℝ => C * (1 / rate + Real.sqrt (1 / rate) * Real.sqrt Real.pi))
        Filter.atTop (𝓝 0) := by
    simpa only [zero_mul, add_zero, mul_zero] using
      (hInv.add (hSqrt.mul_const (Real.sqrt Real.pi))).const_mul C
  have hSmall : ∀ᶠ rate : ℝ in Filter.atTop,
      C * (1 / rate + Real.sqrt (1 / rate) * Real.sqrt Real.pi) < ε :=
    hLimit.eventually (Iio_mem_nhds hε)
  obtain ⟨rate, hp, hs⟩ := ((Filter.eventually_gt_atTop (0 : ℝ)).and hSmall).exists
  refine ⟨rate, hp, fun a t hat => ?_⟩
  have h := mul_le_mul_of_nonneg_left (intervalIntegral_weakly_singular_weight_le hp hat) hC
  rw [← Real.sqrt_eq_rpow] at h
  exact h.trans_lt hs

/-- A single rate bounds the Volterra operator uniformly in the size of its input. -/
theorem exists_norm_intervalIntegral_le_of_weakly_singular {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ rate : ℝ, 0 < rate ∧ ∀ (a t : ℝ), a ≤ t → ∀ scale : ℝ, 0 ≤ scale →
      ∀ (g : ℝ → E),
      AEStronglyMeasurable g (volume.restrict (Ioc a t)) →
      (∀ s ∈ Ioo a t, ‖g s‖ ≤ (scale * C) * (Real.exp (-(rate * (t - s))) *
        (1 + (t - s) ^ (-(1 / 2 : ℝ))))) →
      IntervalIntegrable g volume a t ∧ ‖∫ s in a..t, g s‖ ≤ scale * ε := by
  obtain ⟨rate, hRate, hSmall⟩ := exists_weakly_singular_weight_lt hC hε
  refine ⟨rate, hRate, fun a t hat scale hScale g hMeas hg => ?_⟩
  let f (s : ℝ) := Real.exp (-(rate * s)) * (1 + s ^ (-(1 / 2 : ℝ)))
  have hf : IntervalIntegrable f volume 0 (t - a) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_nonneg.mpr hat)).mpr
    exact (integrableOn_weakly_singular_weight hRate).mono_set fun _ hs => hs.1
  have hShift : IntervalIntegrable (fun s => f (t - s)) volume a t := by
    have hEnd : t - (t - a) = a := by ring
    simpa only [sub_zero, hEnd] using (hf.comp_sub_left t).symm
  have hBound := hShift.const_mul (scale * C)
  have hAE : ∀ᵐ s : ℝ ∂volume, s ∈ Ioc a t → ‖g s‖ ≤ (scale * C) * f (t - s) := by
    have hEndpoint : ∀ᵐ s : ℝ ∂volume, s ≠ t := by simp [ae_iff]
    filter_upwards [hEndpoint] with s hNe hMem
    exact hg s ⟨hMem.1, lt_of_le_of_ne hMem.2 hNe⟩
  have hInt : IntervalIntegrable g volume a t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mpr
      (hBound.1.mono' hMeas ((ae_restrict_iff' measurableSet_Ioc).mpr hAE))
  have hNorm : ‖∫ s in a..t, g s‖ ≤ ∫ s in a..t, (scale * C) * f (t - s) :=
    intervalIntegral.norm_integral_le_of_norm_le hat hAE hBound
  rw [intervalIntegral.integral_const_mul, mul_assoc] at hNorm
  exact ⟨hInt, hNorm.trans (mul_le_mul_of_nonneg_left (hSmall a t hat).le hScale)⟩

end YangMillsGlobal

end
