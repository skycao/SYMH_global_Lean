/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.DeTurck.Equation
import YangMillsGlobal.YMFlow.DeTurck.ParabolicEquation
public import YangMillsGlobal.YMFlow.DeTurck.SpatialPersistence
import YangMillsGlobal.YMFlow.DeTurck.Orbit
import YangMillsGlobal.YMFlow.DeTurck.ClassicalMild

/-! # Classical local DeTurck solutions obtained from the mild equation -/

public section

open Set

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

noncomputable local instance smoothLocalJetGroup :
    NormedAddCommGroup (torusC1Submodule (OneFormVal 𝔤)) := inferInstance
noncomputable local instance smoothLocalJetSpace :
    NormedSpace ℝ (torusC1Submodule (OneFormVal 𝔤)) :=
  instNormedSpaceTorusC1
noncomputable local instance smoothLocalPathGroup (T : ℝ) : NormedAddCommGroup (DeTurckPath T 𝔤) :=
  inferInstance
noncomputable local instance smoothLocalPathSpace (T : ℝ) : NormedSpace ℝ (DeTurckPath T 𝔤) :=
  inferInstance
noncomputable local instance smoothLocalFieldGroup : NormedAddCommGroup C(Torus2, OneFormVal 𝔤) :=
  inferInstance
noncomputable local instance smoothLocalFieldSpace : NormedSpace ℝ C(Torus2, OneFormVal 𝔤) :=
  inferInstance

private theorem exists_smooth_orbit_mild (S : YMHSetting n 𝔤 V) (M : ℝ) (hM : 0 ≤ M) :
    ∃ T : ℝ, ∃ hT : 0 < T, T ≤ 1 ∧ ∀ (A : torusC1Submodule (OneFormVal 𝔤)),
      ContDiff ℝ (⊤ : ℕ∞) (A.1.1 ∘ torusProj) → ‖A‖ ≤ M →
      ∃ u : DeTurckPath T 𝔤, ContDiff ℝ (⊤ : ℕ∞)
        (fun y => torusTranslatePath (torusProj y) T u) ∧
        u = freeHeatPath T A + duhamelTimeCLM hT.le (flatHeatSmoothing (OneFormVal 𝔤))
          (integrableOn_flatHeatSmoothing _ T) ((deturckForcingMap S).comp u) := by
  obtain ⟨T, hT, hT₁, hsmall, hlocal⟩ := exists_mildDeTurckPath S M hM
  refine ⟨T, hT, hT₁, fun A hA ha => ?_⟩
  obtain ⟨u, hu, hfixed⟩ := hlocal A ha
  have hR : 0 ≤ 2*(M+1) := by linarith only [hM]
  have hlt : ‖u‖ < 2*(M+1) := hu.trans_lt (by linarith only [hM])
  have hAt := contDiff_torusTranslateJet_orbit A hA
  exact ⟨u, contDiff_translated_mildPath S hT.le hR A u hlt hAt hfixed hsmall, hfixed⟩

private theorem classicalPath_on_slab (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    (u : DeTurckPath T 𝔤)
    (hu : ContDiff ℝ (⊤ : ℕ∞) (fun y => torusTranslatePath (torusProj y) T u))
    (hd : ∀ (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Torus2),
      HasDerivAt (fun s => (u (projIcc 0 T hT.le s)).1.1 x)
        (flatLap (u ⟨t, Ioo_subset_Icc_self ht⟩).1.1 x +
          deturckNonlinear S (u ⟨t, Ioo_subset_Icc_self ht⟩).1.1 x) t) :
    IsDeTurckOn S (Icc 0 T) (fun s => (u (projIcc 0 T hT.le s)).1.1) := by
  let U := mildSpatialCurve u
  let A (t : Icc 0 T) := ((u t).1.1 : Torus2 → OneFormVal 𝔤)
  have ha (t : Icc 0 T) (y) : U y t = A t (torusProj y) := mildSpatialCurve_apply u y t
  have hs : ContDiff ℝ (⊤ : ℕ∞) U := contDiff_mildSpatialCurve u hu
  have hj := Parabolic.classical_of_spatially_smooth_path S hT U A hs ha (fun y t ht => by
    simpa only [Parabolic.evalField, U, mildSpatialCurve_apply, A] using hd t ht (torusProj y))
  constructor
  · exact hj.congr fun z _ => (ha _ z.2).symm
  · intro t ht x
    rw [interior_Icc] at ht
    have ht' := Ioo_subset_Icc_self ht
    have hAt : ContDiff ℝ (⊤ : ℕ∞) (A ⟨t, ht'⟩ ∘ torusProj) := by
      have h := (ContinuousMap.evalCLM ℝ (M := OneFormVal 𝔤) (⟨t, ht'⟩ : Icc 0 T)).contDiff.comp hs
      have he : (fun y => U y ⟨t, ht'⟩) = A ⟨t, ht'⟩ ∘ torusProj := funext (ha _)
      rw [← he]
      exact h
    change HasDerivAt (fun s => (u (projIcc 0 T hT.le s)).1.1 x)
      (deturckRhs S (A (projIcc 0 T hT.le t)) x) t
    rw [projIcc_of_mem hT.le ht', deturckRhs_eq_flatLap_add_nonlinear S (hAt.of_le (by simp))]
    exact hd t ht x

/-- Smooth data in a bounded first-jet ball admit classical DeTurck flows for a common
positive time, with joint smoothness up to the initial and final faces. -/
theorem deTurckPicardSmooth (S : YMHSetting n 𝔤 V) (M : ℝ) (hM : 0 ≤ M) :
    ∃ T : ℝ, 0 < T ∧ T ≤ 1 ∧ ∀ (A : Torus2 → OneFormVal 𝔤),
      ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj) → ConnC1Bound M A →
      ∃ U, IsDeTurckOn S (Icc 0 T) U ∧ U 0 = A := by
  obtain ⟨T, hT, hT₁, hlocal⟩ := exists_smooth_orbit_mild S (2*M) (by positivity)
  refine ⟨T, hT, hT₁, fun A hA ha => ?_⟩
  let J := torusFirstJet A (hA.of_le (by simp))
  have hs : ContDiff ℝ (⊤ : ℕ∞) (J.1.1 ∘ torusProj) := hA
  obtain ⟨u, hu, hfixed⟩ := hlocal J hs (norm_torusFirstJet_le _ hM ha.1 ha.2)
  refine ⟨fun t => (u (projIcc 0 T hT.le t)).1.1, classicalPath_on_slab S hT u hu
    (fun _ ht x => hasDerivAt_mildDeTurckPath S hT J hs u hu hfixed ht x), ?_⟩
  change ⇑(u (projIcc 0 T hT.le 0)).1.1 = A
  rw [projIcc_of_mem hT.le (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT.le⟩)]
  exact funext fun x => congrArg (fun f : C(Torus2, OneFormVal 𝔤) => f x)
    (mildDeTurckPath_initial S hT.le J u hfixed)

end YangMillsGlobal

end
