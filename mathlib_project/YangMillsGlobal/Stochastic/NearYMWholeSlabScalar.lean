/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Setting.Torus2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import YangMillsGlobal.Deterministic.HiggsEvolution
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Scalar estimates for the full-slab decay bound -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace YangMillsGlobal

/-- Internal (#98; TeX L13080–13090). Jensen's inequality for `a ↦ a² e^{2τa}` with the
normalized volume of the torus. -/
theorem nearYMWholeSlab_jensen_sq_exp (A : Torus2 → ℝ) (hA : Continuous A)
    (hA0 : ∀ x, 0 ≤ A x) {τ : ℝ} (hτ : 0 ≤ τ) :
    let V := (volume (Set.univ : Set Torus2)).toReal
    (∫ x, A x) ^ 2 / V * Real.exp (2 * τ * (∫ x, A x) / V) ≤
      ∫ x, A x ^ 2 * Real.exp (2 * τ * A x) := by
  intro V
  have hMass : volume (univ : Set Torus2) ≠ 0 := by
    rw [torus_volume_univ, ENNReal.ofReal_ne_zero_iff]
    positivity
  let : NeZero (volume : Measure Torus2) := ⟨fun h => hMass (by simp [h])⟩
  have hV : 0 < V := ENNReal.toReal_pos hMass (measure_ne_top _ _)
  let g (a : ℝ) := a ^ 2 * Real.exp (2 * τ * a)
  have hConvExp : ConvexOn ℝ (Ici 0) (fun a : ℝ => Real.exp (2 * τ * a)) := by
    have h := convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ (2 * τ))
    rw [preimage_univ] at h
    exact h.subset (subset_univ _) (convex_Ici _)
  have hMonoSq : MonotoneOn (fun a : ℝ => a ^ 2) (Ici 0) :=
    fun _ ha _ hb hab => (sq_le_sq₀ ha hb).2 hab
  have hMonoExp : MonotoneOn (fun a : ℝ => Real.exp (2 * τ * a)) (Ici 0) :=
    fun _ _ _ _ hab => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab (by positivity))
  have hConv : ConvexOn ℝ (Ici 0) g :=
    (convexOn_pow 2).mul hConvExp (fun a _ => sq_nonneg a)
      (fun a _ => (Real.exp_pos (2 * τ * a)).le) (hMonoSq.monovaryOn hMonoExp)
  have hg : Continuous g :=
    (continuous_id.pow 2).mul (Real.continuous_exp.comp (continuous_id.const_mul (2 * τ)))
  have hAi : Integrable A := hA.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hGi : Integrable (g ∘ A) := (hg.comp hA).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hJensen := hConv.map_average_le hg.continuousOn isClosed_Ici (ae_of_all _ hA0) hAi hGi
  simp only [average_eq, measureReal_def, smul_eq_mul, ← div_eq_inv_mul, g] at hJensen
  rw [show 2 * τ * (∫ x, A x) / V = 2 * τ * ((∫ x, A x) / V) by ring,
    show (∫ x, A x) ^ 2 / V = ((∫ x, A x) / V) ^ 2 * V by field_simp,
    mul_right_comm]
  exact (le_div_iff₀ hV).mp hJensen

/-- Internal (#98; TeX L13090–13100). The leading power dominates the two error terms. -/
theorem nearYMWholeSlab_scalar_asymptotics {c₁ c₂ c₃ η : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hη : 0 < η) :
    ∃ b > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      b * L ^ (1 + η) ≤
        c₁ * L ^ (1 + 2 * η) - c₂ * L * Real.log L - c₃ * L / (Real.log L - 1) := by
  refine ⟨c₁ / 2, by positivity, ?_⟩
  have hLog := ((isLittleO_log_rpow_atTop hη).const_mul_left (c₂ + c₃)).bound
    (show 0 < c₁ / 2 by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 2,
    hLog] with L hL hLogL hBound
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hLog1 : 1 ≤ Real.log L := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (add_nonneg hc₂ hc₃) (zero_le_one.trans hLog1)),
    abs_of_nonneg (Real.rpow_nonneg hL0.le η)] at hBound
  have hThird : c₃ * L / (Real.log L - 1) ≤ c₃ * L * Real.log L := calc
    _ ≤ c₃ * L := div_le_self (mul_nonneg hc₃ hL0.le) (by linarith)
    _ ≤ _ := le_mul_of_one_le_right (mul_nonneg hc₃ hL0.le) hLog1
  have hErrors : c₂ * L * Real.log L + c₃ * L / (Real.log L - 1) ≤
      c₁ / 2 * L ^ (1 + η) := calc
    _ ≤ c₂ * L * Real.log L + c₃ * L * Real.log L := add_le_add le_rfl hThird
    _ = ((c₂ + c₃) * Real.log L) * L := by ring
    _ ≤ (c₁ / 2 * L ^ η) * L := mul_le_mul_of_nonneg_right hBound hL0.le
    _ = _ := by rw [Real.rpow_add hL0, Real.rpow_one]; ring
  have hLeading : c₁ * L ^ (1 + η) ≤ c₁ * L ^ (1 + 2 * η) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) hc₁.le
  linarith only [hErrors, hLeading]

end YangMillsGlobal

end
