/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
public import YangMillsGlobal.YMFlow.FlatHeat.TorusSmoothing
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel

/-! # Flat heat evolution of the first jet -/

public section

open Set MeasureTheory

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Extend the heat evolution to real elapsed time using the identity at negative times. -/
@[expose] noncomputable def flatHeatOperator (t : ℝ) : C(Torus2, E) →L[ℝ] C(Torus2, E) :=
  flatHeatEvolution (Real.toNNReal t)

theorem flatHeatOperator_zero : flatHeatOperator (E := E) 0 = ContinuousLinearMap.id ℝ _ := by
  simp [flatHeatOperator]

theorem flatHeatOperator_nonpos {t : ℝ} (ht : t ≤ 0) :
    flatHeatOperator (E := E) t = ContinuousLinearMap.id ℝ _ := by
  simp [flatHeatOperator, Real.toNNReal_eq_zero.mpr ht]

theorem flatHeatOperator_apply_pos {t : ℝ} (ht : 0 < t) (f : C(Torus2, E)) (x : Torus2) :
    flatHeatOperator t f x = ∫ y, torusHeatKernel t y • f (x - y) := by
  have hpos : (0 : ℝ) < Real.toNNReal t := by simpa [Real.coe_toNNReal _ ht.le] using ht
  simpa only [flatHeatOperator, Real.coe_toNNReal _ ht.le] using
    flatHeatEvolution_apply_pos hpos f x

theorem norm_flatHeatOperator_le_one (t : ℝ) : ‖flatHeatOperator (E := E) t‖ ≤ 1 :=
  norm_flatHeatEvolution_le_one (Real.toNNReal t)

theorem continuousOn_flatHeatOperator_apply (f : C(Torus2, E)) :
    ContinuousOn (fun t => flatHeatOperator t f) (Ici 0) :=
  ((continuous_flatHeatEvolution f).comp continuous_real_toNNReal).continuousOn

private theorem flatHeatOperator_pos {t : ℝ} (ht : 0 < t) :
    flatHeatOperator (E := E) t = torusConvolutionCLM (torusHeatJet ⟨t, ht⟩).1.1 := by
  ext f x
  rw [flatHeatOperator_apply_pos ht, torusConvolutionCLM_apply]
  simp only [torusConvolution, torusHeatJet_value]

/-- Heat evolution of the first jet. The derivative is transported by the same heat operator. -/
@[expose] noncomputable def flatHeatC1 (t : ℝ) (f : torusC1Submodule E) : torusC1Submodule E :=
  ⟨(flatHeatOperator t f.1.1, flatHeatOperator t f.1.2), fun x => by
    by_cases ht : 0 < t
    · simp only [flatHeatOperator_pos ht]
      simpa only [Function.comp_def, torusConvolutionCLM_apply] using
        hasFDerivAt_torusConvolution (torusHeatJet ⟨t,ht⟩).1.1 f x
    · simp only [flatHeatOperator_nonpos (le_of_not_gt ht), ContinuousLinearMap.id_apply]
      exact f.2 x⟩

theorem flatHeatC1_value (t : ℝ) (f : torusC1Submodule E) :
    (flatHeatC1 t f).1.1 = flatHeatOperator t f.1.1 := by unfold flatHeatC1; rfl

theorem flatHeatC1_derivative (t : ℝ) (f : torusC1Submodule E) :
    (flatHeatC1 t f).1.2 = flatHeatOperator t f.1.2 := by unfold flatHeatC1; rfl

theorem flatHeatC1_zero (f : torusC1Submodule E) : flatHeatC1 0 f = f := by
  apply torusC1_ext_value
  simp [flatHeatC1_value, flatHeatOperator_zero]

theorem continuousOn_flatHeatC1 (f : torusC1Submodule E) :
    ContinuousOn (fun t => flatHeatC1 t f) (Ici 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply Continuous.subtype_mk
  exact (continuousOn_flatHeatOperator_apply f.1.1).domRestrict.prodMk
    (continuousOn_flatHeatOperator_apply f.1.2).domRestrict

theorem norm_flatHeatC1_le (t : ℝ) (f : torusC1Submodule E) : ‖flatHeatC1 t f‖ ≤ ‖f‖ := by
  change max ‖flatHeatOperator t f.1.1‖ ‖flatHeatOperator t f.1.2‖ ≤ max ‖f.1.1‖ ‖f.1.2‖
  apply max_le_max
  all_goals
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    apply mul_le_of_le_one_left (norm_nonneg _) (norm_flatHeatOperator_le_one _)

theorem flatHeatSmoothing_value {t : ℝ} (ht : 0 < t) (f : C(Torus2, E)) :
    (flatHeatSmoothing E t f).1.1 = flatHeatOperator t f := by
  ext x
  rw [flatHeatSmoothing_pos E ht, torusConvolutionToC1CLM_value,
    flatHeatOperator_pos ht, torusConvolutionCLM_apply]

/-- At positive times the heat evolution is spatially smooth. -/
theorem contDiff_flatHeatOperator_apply {t : ℝ} (ht : 0 < t) (f : C(Torus2, E)) :
    ContDiff ℝ (⊤ : ℕ∞) (flatHeatOperator t f ∘ torusProj) := by
  exact (contDiffOn_flatHeatEvolution_positive f).comp_contDiff
    (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht, mem_univ _⟩)

end YangMillsGlobal

end
