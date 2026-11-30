/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.FlatHeat.TorusTranslation
public import YangMillsGlobal.YMFlow.DeTurck.MildLocal

/-! # Spatial translations of the mild DeTurck equation -/

public section

open Set MeasureTheory

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable local instance translateFieldGroup : NormedAddCommGroup C(Torus2, E) := inferInstance
noncomputable local instance translateFieldSpace : NormedSpace ℝ C(Torus2, E) := inferInstance
noncomputable local instance translateJetGroup :
    NormedAddCommGroup (torusC1Submodule E) := inferInstance
noncomputable local instance translateJetSpace : NormedSpace ℝ (torusC1Submodule E) :=
  instNormedSpaceTorusC1

theorem torusTranslate_flatHeat (a : Torus2) (t : ℝ) (f : C(Torus2, E)) :
    torusTranslate a (flatHeatOperator t f) = flatHeatOperator t (torusTranslate a f) := by
  by_cases ht : 0 < t
  · ext x
    simp only [torusTranslate_apply, flatHeatOperator_apply_pos ht]
    apply integral_congr_ae
    filter_upwards with y
    rw [add_sub_right_comm]
  · have h : flatHeatOperator (E := E) t = ContinuousLinearMap.id ℝ _ :=
      flatHeatOperator_nonpos (le_of_not_gt ht)
    rw [h]
    rfl

theorem torusTranslateJet_flatHeatC1 (a : Torus2) (t : ℝ) (f : torusC1Submodule E) :
    torusTranslateJet a (flatHeatC1 t f) = flatHeatC1 t (torusTranslateJet a f) := by
  apply torusC1_ext_value
  rw [torusTranslateJet_value, flatHeatC1_value, flatHeatC1_value, torusTranslateJet_value,
    torusTranslate_flatHeat]
  exact fun _ => rfl

theorem torusTranslateJet_smoothing (a : Torus2) (t : ℝ) (f : C(Torus2, E)) :
    torusTranslateJet a (flatHeatSmoothing E t f) = flatHeatSmoothing E t (torusTranslate a f) := by
  by_cases ht : 0 < t
  · apply torusC1_ext_value
    rw [torusTranslateJet_value, flatHeatSmoothing_value ht, flatHeatSmoothing_value ht,
      torusTranslate_flatHeat]
    exact fun _ => rfl
  · rw [flatHeatSmoothing_nonpos E (le_of_not_gt ht)]
    simp

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem torusTranslate_deturckNonlinearC1 (S : YMHSetting n 𝔤 V) (a : Torus2)
    (f : torusC1Submodule (OneFormVal 𝔤)) :
    torusTranslate a (deturckNonlinearC1 S f) = deturckNonlinearC1 S (torusTranslateJet a f) := by
  ext x : 1
  simp only [torusTranslate_apply, deturckNonlinearC1_apply, deturckNonlinear,
    torusTranslateJet_value, torusTranslate_apply]
  simp only [torusPartial, add_right_comm x a]

theorem torusTranslateJet_duhamel (a : Torus2) {T : ℝ} (hT : 0 ≤ T)
    (f : C(Icc 0 T, C(Torus2, E))) :
    ((torusTranslateJet a).compLeftContinuous ℝ _)
      (duhamelTimeCLM hT (flatHeatSmoothing E) (integrableOn_flatHeatSmoothing E T) f) =
    duhamelTimeCLM hT (flatHeatSmoothing E) (integrableOn_flatHeatSmoothing E T)
      (((torusTranslate a).compLeftContinuous ℝ _) f) :=
  duhamelTimeCLM_commute hT (flatHeatSmoothing E) (integrableOn_flatHeatSmoothing E T)
    (torusTranslate a) (torusTranslateJet a) (torusTranslateJet_smoothing a) f

@[expose] noncomputable def torusTranslatePath (a : Torus2) (T : ℝ) :
    C(Icc (0 : ℝ) T, torusC1Submodule E) →L[ℝ] C(Icc (0 : ℝ) T, torusC1Submodule E) :=
  (torusTranslateJet a).compLeftContinuous ℝ _

omit [CompleteSpace E] in
theorem torusTranslatePath_apply [CompleteSpace E] (a : Torus2) (T : ℝ)
    (f : C(Icc (0 : ℝ) T, torusC1Submodule E))
    (t : Icc (0 : ℝ) T) : torusTranslatePath a T f t = torusTranslateJet a (f t) := rfl

omit [CompleteSpace E] in
theorem norm_torusTranslatePath_le [CompleteSpace E] (a : Torus2) (T : ℝ)
    (f : C(Icc (0 : ℝ) T, torusC1Submodule E)) :
    ‖torusTranslatePath a T f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t =>
    (norm_torusTranslateJet_le a (f t)).trans (f.norm_coe_le_norm t)

theorem torusTranslatePath_freeHeat (a : Torus2) (T : ℝ) (A : torusC1Submodule E) :
    torusTranslatePath a T (freeHeatPath T A) = freeHeatPath T (torusTranslateJet a A) := by
  ext t : 1
  simp only [torusTranslatePath_apply, freeHeatPath_apply, torusTranslateJet_flatHeatC1]

theorem torusTranslatePath_fix (S : YMHSetting n 𝔤 V) (a : Torus2) {T : ℝ} (hT : 0 ≤ T)
    (A : torusC1Submodule (OneFormVal 𝔤)) (u : C(Icc (0 : ℝ) T, torusC1Submodule (OneFormVal 𝔤)))
    (h : u = freeHeatPath T A + duhamelTimeCLM hT (flatHeatSmoothing (OneFormVal 𝔤))
      (integrableOn_flatHeatSmoothing _ T) ((deturckForcingMap S).comp u)) :
    torusTranslatePath a T u = freeHeatPath T (torusTranslateJet a A) +
      duhamelTimeCLM hT (flatHeatSmoothing (OneFormVal 𝔤)) (integrableOn_flatHeatSmoothing _ T)
        ((deturckForcingMap S).comp (torusTranslatePath a T u)) := by
  have heq := congrArg (torusTranslatePath a T) h
  rw [map_add, torusTranslatePath_freeHeat] at heq
  apply heq.trans
  apply congrArg (_ + ·)
  unfold torusTranslatePath
  apply (torusTranslateJet_duhamel a hT ((deturckForcingMap S).comp u)).trans
  apply congrArg (duhamelTimeCLM hT (flatHeatSmoothing (OneFormVal 𝔤))
    (integrableOn_flatHeatSmoothing _ T))
  ext t : 1
  change torusTranslate a (deturckForcingMap S (u t)) =
    deturckForcingMap S (torusTranslateJet a (u t))
  simpa only [deturckForcingMap_apply] using torusTranslate_deturckNonlinearC1 S a (u t)

end YangMillsGlobal

end
