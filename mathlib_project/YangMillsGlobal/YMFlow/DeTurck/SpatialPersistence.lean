/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.DeTurck.Persistence
public import YangMillsGlobal.YMFlow.DeTurck.Translation

/-! # Spatial persistence for the mild fixed point -/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace YangMillsGlobal

noncomputable section

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local instance persistenceConnJet : NormedSpace ℝ (torusC1Submodule (OneFormVal 𝔤)) :=
  instNormedSpaceTorusC1
local instance persistenceConnPathGroup (T : ℝ) :
    NormedAddCommGroup (DeTurckPath T 𝔤) := inferInstance
local instance persistenceConnPathSpace (T : ℝ) :
    NormedSpace ℝ (DeTurckPath T 𝔤) := inferInstance
local instance persistenceForcingGroup (T : ℝ) :
    NormedAddCommGroup (DeTurckForcingPath T 𝔤) := inferInstance
local instance persistenceForcingSpace (T : ℝ) :
    NormedSpace ℝ (DeTurckForcingPath T 𝔤) := inferInstance

private theorem forcingPath_eq (S : YMHSetting n 𝔤 V) {T : ℝ} (u : DeTurckPath T 𝔤) :
    (deturckForcingMap S).comp u = deturckPathNonlinear S T u := by
  ext t : 1
  simp only [ContinuousMap.comp_apply, deturckForcingMap_apply, deturckPathNonlinear_apply]

/-- On an interval where Picard is strictly contractive, the fixed point inherits
the smooth translation orbit of the initial connection. -/
theorem contDiff_translated_mildPath (S : YMHSetting n 𝔤 V) {T R : ℝ} (hT : 0 ≤ T)
    (hR : 0 ≤ R) (A : torusC1Submodule (OneFormVal 𝔤)) (u : DeTurckPath T 𝔤)
    (hu : ‖u‖ < R)
    (hA : ContDiff ℝ (⊤ : ℕ∞) (fun y => torusTranslateJet (torusProj y) A))
    (hfixed : u = freeHeatPath T A + duhamelTimeCLM hT (flatHeatSmoothing (OneFormVal 𝔤))
      (integrableOn_flatHeatSmoothing _ T) ((deturckForcingMap S).comp u))
    (hsmall : (∫ s in Ioc 0 T, ‖flatHeatSmoothing (OneFormVal 𝔤) s‖) * deturckLip S R < 1) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => torusTranslatePath (torusProj y) T u) := by
  let W := fun y => torusTranslatePath (torusProj y) T u
  let F := fun y => freeHeatPath T (torusTranslateJet (torusProj y) A)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := by
    simpa only [F, Function.comp_def, freeHeatPathCLM_apply] using
      (freeHeatPathCLM (E := OneFormVal 𝔤) T).contDiff.comp hA
  have hw (y) : ‖W y‖ < R := (norm_torusTranslatePath_le ..).trans_lt hu
  let K := flatHeatSmoothing (OneFormVal 𝔤)
  have heq (y) : W y = F y + duhamelTimeConvolution hT K (integrableOn_flatHeatSmoothing _ T)
      (deturckPathNonlinear S T (W y)) := by
    simpa only [duhamelTimeCLM_apply, forcingPath_eq, W, F, K] using
      torusTranslatePath_fix S (torusProj y) hT A u hfixed
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨ψ, hψ, _, hnear⟩ := deturckDuhamel_local_branch S hT K
    (integrableOn_flatHeatSmoothing _ T) hR (hw x) (heq x) hsmall
  apply (hψ.comp x (hF.contDiffAt)).congr_of_eventuallyEq
  filter_upwards [hF.continuous.continuousAt.tendsto.eventually hnear] with y hy
  exact hy.2.2 (W y) (hw y).le (heq y)

private noncomputable def evaluatePathAtZero (T : ℝ) :
    DeTurckPath T 𝔤 →L[ℝ] C(Icc 0 T, OneFormVal 𝔤) :=
  let L : torusC1Submodule (OneFormVal 𝔤) →L[ℝ] OneFormVal 𝔤 :=
    (ContinuousMap.evalCLM ℝ (M := OneFormVal 𝔤) (0 : Torus2)).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (torusC1Submodule (OneFormVal 𝔤)).subtypeL)
  L.compLeftContinuous ℝ (Icc (0 : ℝ) T)

noncomputable def mildSpatialCurve {T : ℝ} (u : DeTurckPath T 𝔤) (x : Fin 2 → ℝ) :
    C(Icc 0 T, OneFormVal 𝔤) := evaluatePathAtZero T (torusTranslatePath (torusProj x) T u)

omit [FiniteDimensional ℝ 𝔤] in
theorem mildSpatialCurve_apply [FiniteDimensional ℝ 𝔤] {T : ℝ}
    (u : DeTurckPath T 𝔤) (x : Fin 2 → ℝ) (t : Icc 0 T) :
    mildSpatialCurve u x t = (u t).1.1 (torusProj x) := by
  change (torusTranslateJet (torusProj x) (u t)).1.1 0 = _
  rw [torusTranslateJet_value, torusTranslate_apply, zero_add]

omit [FiniteDimensional ℝ 𝔤] in
theorem contDiff_mildSpatialCurve [FiniteDimensional ℝ 𝔤] {T : ℝ} (u : DeTurckPath T 𝔤)
    (h : ContDiff ℝ (⊤ : ℕ∞) (fun y => torusTranslatePath (torusProj y) T u)) :
    ContDiff ℝ (⊤ : ℕ∞) (mildSpatialCurve u) := by
  unfold mildSpatialCurve
  exact (evaluatePathAtZero (𝔤 := 𝔤) T).contDiff.comp h

end

end YangMillsGlobal

end
