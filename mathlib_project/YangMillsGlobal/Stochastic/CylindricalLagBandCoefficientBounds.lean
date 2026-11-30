/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalTimeLocalization

import YangMillsGlobal.Heat.ParametrixGaussianConvolution
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison

/-! # Gaussian and coefficient bounds for physical lag regulators -/

public section

open Set
open scoped Topology

namespace YangMillsGlobal

/-- A torus Gaussian with a fixed rate is dominated by a heat kernel at a scaled lag. -/
theorem lagGaussian_le_scaled_torusHeatKernel {c A u : ℝ}
    (hA : 0 < A) (hu : 0 < u) (hcA : 1 ≤ 2 * c * A) (z : Torus2) :
    u⁻¹ * Real.exp (-(c * ‖z‖ ^ 2 / u)) ≤ 4 * Real.pi * A * torusHeatKernel (A * u) z := by
  have hAu := mul_pos hA hu
  have hx : ‖z‖ ^ 2 / (2 * (A * u)) ≤ c * ‖z‖ ^ 2 / u := by
    apply (div_le_div_iff₀ (by positivity) hu).2
    calc ‖z‖ ^ 2 * u = u * ‖z‖ ^ 2 := mul_comm _ _
      _ ≤ u * ((2 * c * A) * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) hcA) hu.le
      _ = (c * ‖z‖ ^ 2) * (2 * (A * u)) := by ring
  have hExp : -(c * ‖z‖ ^ 2 / u) ≤ -(‖z‖ ^ 2) / (2 * (A * u)) := by
    rw [neg_div]
    exact neg_le_neg hx
  calc u⁻¹ * Real.exp (-(c * ‖z‖ ^ 2 / u))
      ≤ u⁻¹ * Real.exp (-(‖z‖ ^ 2) / (2 * (A * u))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (inv_nonneg.2 hu.le)
    _ = 4 * Real.pi * A *
        ((4 * Real.pi * (A * u))⁻¹ * Real.exp (-(‖z‖ ^ 2) / (2 * (A * u)))) := by
          have hScale : 4 * Real.pi * A * (4 * Real.pi * (A * u))⁻¹ = u⁻¹ := by
            rw [show 4 * Real.pi * (A * u) = (4 * Real.pi * A) * u by ring, mul_inv,
              ← mul_assoc, mul_inv_cancel₀ (by positivity : 4 * Real.pi * A ≠ 0), one_mul]
          exact (congrArg (fun b : ℝ => b * Real.exp (-(‖z‖ ^ 2) / (2 * (A * u))))
            hScale).symm.trans (mul_assoc _ _ _)
    _ ≤ 4 * Real.pi * A * torusHeatKernel (A * u) z :=
      mul_le_mul_of_nonneg_left (gaussian_le_torusHeatKernel hAu z) (by positivity)

/-- Differentiating either physical cutoff on the lag band costs at most a constant times `N²`. -/
theorem exists_abs_deriv_lagBandCoefficient_le
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ01 : ∀ v ≥ 0, χ v ∈ Icc (0 : ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ρ : ℝ → ℝ}, ρ ∈ mollifierClass →
      ∀ {ε N u : ℝ}, 0 < ε → 0 < N → 0 ≤ u → N ^ 2 * u ∈ Icc (1 / 16 : ℝ) 16 →
        |deriv (rhoEps ρ ε) u * χ (N ^ 2 * u) +
          rhoEps ρ ε u * (deriv χ (N ^ 2 * u) * N ^ 2)| ≤ C * N ^ 2 := by
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := deriv χ) (s := Icc (1 / 16 : ℝ) 16)
    (contDiff_infty_iff_deriv.1 hχ).2.continuous.continuousOn
  refine ⟨32 * (Nat.factorial 1000 : ℝ) + |D|, by positivity, ?_⟩
  intro ρ hρ ε N u hε hN hu hband
  have hχu := hχ01 (N ^ 2 * u) (mul_nonneg (sq_nonneg _) hu)
  have hρu := rhoEps_mem_Icc_of_nonneg_lag hρ (ε := ε) hu
  have hχ' : |deriv χ (N ^ 2 * u)| ≤ |D| := by
    have h := (hD (N ^ 2 * u) hband).trans (le_abs_self D)
    simpa only [Real.norm_eq_abs] using h
  calc
    _ ≤ |deriv (rhoEps ρ ε) u * χ (N ^ 2 * u)| +
          |rhoEps ρ ε u * (deriv χ (N ^ 2 * u) * N ^ 2)| := abs_add_le _ _
    _ = |deriv (rhoEps ρ ε) u| * χ (N ^ 2 * u) +
          rhoEps ρ ε u * (|deriv χ (N ^ 2 * u)| * N ^ 2) := by
      simp only [abs_mul, abs_of_nonneg hχu.1, abs_of_nonneg hρu.1,
        abs_of_nonneg (sq_nonneg N)]
    _ ≤ (32 * (Nat.factorial 1000 : ℝ) * N ^ 2) * 1 + 1 * (|D| * N ^ 2) := by
      exact add_le_add
        (mul_le_mul (abs_deriv_rhoEps_le_of_scaled_mem_Icc hρ hε hN hband) hχu.2 hχu.1
          (by positivity))
        (mul_le_mul hρu.2 (mul_le_mul_of_nonneg_right hχ' (sq_nonneg _)) (by positivity)
          zero_le_one)
    _ = _ := by ring

end YangMillsGlobal
