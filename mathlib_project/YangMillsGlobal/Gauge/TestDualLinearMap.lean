/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Gauge.GaugeActionApproximation
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! # Continuous linear maps on distribution values -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace YangMillsGlobal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Postcomposition on the values of a test functional. -/
@[expose] def testDualMapCLM (A : E →L[ℝ] F) (u : TestDual E) : TestDual F :=
  A.toLinearMap.comp u

@[simp] theorem testDualMapCLM_apply (A : E →L[ℝ] F) (u : TestDual E) (φ : testFunctions) :
    testDualMapCLM A u φ = A (u φ) := rfl

theorem testDualMapCLM_sub (A : E →L[ℝ] F) (u v : TestDual E) :
    testDualMapCLM A (u - v) = testDualMapCLM A u - testDualMapCLM A v :=
  LinearMap.ext fun φ => by simp

theorem IsDistribution.mapCLM (A : E →L[ℝ] F) {u : TestDual E} (hu : IsDistribution u) :
    IsDistribution (testDualMapCLM A u) := by
  obtain ⟨k, C, hC⟩ := hu
  refine ⟨k, ‖A‖ * C, fun φ => ?_⟩
  rw [testDualMapCLM_apply, mul_assoc]
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC φ) (norm_nonneg _))

theorem IsRepresentedBy.mapCLM [CompleteSpace E] [CompleteSpace F] (A : E →L[ℝ] F)
    {u : TestDual E} {f : Torus2 → E} (hu : IsRepresentedBy u f) (hf : Integrable f) :
    IsRepresentedBy (testDualMapCLM A u) (fun x => A (f x)) := fun φ => by
  rw [testDualMapCLM_apply, hu φ, ← A.integral_comp_comm (integrable_testFunction_smul φ hf)]
  simp only [map_smul]

/-- A fixed continuous linear map commutes with the frozen Fourier heat flow
of a distribution at positive time. -/
theorem heatFlow_testDualMapCLM [CompleteSpace E] (A : E →L[ℝ] F)
    {t : ℝ} (ht : 0 < t) {u : TestDual E} (hu : IsDistribution u) (x : Torus2) :
    heatFlow t (testDualMapCLM A u) x = A (heatFlow t u x) := by
  unfold heatFlow
  rw [map_smul, A.map_tsum (hu.summable_heatFlow_term ht x)]
  congr 1
  refine tsum_congr fun k => ?_
  simp only [testDualMapCLM_apply, map_smul, map_add]

theorem negHolderNorm_testDualMapCLM_le [CompleteSpace E] (A : E →L[ℝ] F)
    {α : ℝ} (hα : α < 0) {u : TestDual E} (hu : IsDistribution u) :
    negHolderNorm α (testDualMapCLM A u) ≤ ENNReal.ofReal ‖A‖ * negHolderNorm α u := by
  rw [negHolderNorm, ite_eq_left ⟨hα, hu.mapCLM A⟩]
  refine iSup₂_le fun t ht => iSup_le fun x => ?_
  rw [heatFlow_testDualMapCLM A ht.1 hu]
  have h : ‖A (heatFlow t u x)‖ₑ ≤ ENNReal.ofReal ‖A‖ * ‖heatFlow t u x‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (A.le_opNorm _)
  calc
    _ ≤ ENNReal.ofReal (t ^ (-α / 2)) * (ENNReal.ofReal ‖A‖ * ‖heatFlow t u x‖ₑ) :=
      mul_le_mul' le_rfl h
    _ = ENNReal.ofReal ‖A‖ * (ENNReal.ofReal (t ^ (-α / 2)) * ‖heatFlow t u x‖ₑ) :=
      mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul' le_rfl (le_negHolderNorm_of_isDistribution hα hu ht x)

theorem tendsto_negHolderNorm_testDualMapCLM [CompleteSpace E] (A : E →L[ℝ] F)
    {α : ℝ} (hα : α < 0) {u : TestDual E} {v : ℕ → TestDual E}
    (hu : IsDistribution u) (hv : ∀ n, IsDistribution (v n))
    (h : Tendsto (fun n => negHolderNorm α (v n - u)) atTop (𝓝 0)) :
    Tendsto (fun n => negHolderNorm α (testDualMapCLM A (v n) - testDualMapCLM A u))
      atTop (𝓝 0) := by
  have hB : Tendsto (fun n => ENNReal.ofReal ‖A‖ * negHolderNorm α (v n - u)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hB ε hε] with n hn
  rw [← testDualMapCLM_sub]
  exact (negHolderNorm_testDualMapCLM_le A hα ((hv n).sub hu)).trans hn

end YangMillsGlobal

end
