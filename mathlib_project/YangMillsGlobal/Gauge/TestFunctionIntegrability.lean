/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import YangMillsGlobal.Frozen.Analysis.CNorm
public import YangMillsGlobal.Frozen.Analysis.TestFunctions

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Test function integrability on the torus -/

public section

open MeasureTheory Set
namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Test functions as continuous functions -/

theorem continuous_testFunction (φ : testFunctions) : Continuous (φ : Torus2 → ℝ) := by
  have hφ : ContDiff ℝ (⊤ : ℕ∞) ((φ : Torus2 → ℝ) ∘ torusProj) := φ.2
  exact continuous_of_continuous_comp_torusProj hφ.continuous

/-- Pointwise values of a test function are bounded by its frozen `C⁰` norm. -/
theorem norm_testFunction_le_cNorm_zero (φ : testFunctions) (x : Torus2) :
    ‖(φ : Torus2 → ℝ) x‖ ≤ cNorm 0 φ := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hbdd : BddAbove (range fun z : Fin 2 → ℝ => ‖(φ : Torus2 → ℝ) (torusProj z)‖) := by
    refine (isCompact_range (continuous_testFunction φ).norm).bddAbove.mono ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨torusProj z, rfl⟩
  simp only [cNorm, zero_add, Finset.sum_range_one, norm_iteratedFDeriv_zero,
    Function.comp_apply]
  exact le_ciSup hbdd y

omit [NormedSpace ℝ E] in
theorem integrable_of_continuous_torus {f : Torus2 → E} (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integrable_testFunction_smul (φ : testFunctions) {f : Torus2 → E} (hf : Integrable f) :
    Integrable (fun x => (φ : Torus2 → ℝ) x • f x) :=
  (hf.norm.const_mul (cNorm 0 φ)).mono'
    ((continuous_testFunction φ).aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (ae_of_all _ fun x => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (norm_testFunction_le_cNorm_zero φ x) (norm_nonneg _))

end YangMillsGlobal

end
