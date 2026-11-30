/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.DeTurck.SpatialPersistence
public import YangMillsGlobal.YMFlow.FlatHeat.MildSolution

import Mathlib.Topology.Order.ProjIcc

/-! # The classical equation of the actual mild DeTurck path -/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace YangMillsGlobal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

local instance classicalMildJetGroup : NormedAddCommGroup (torusC1Submodule E) := inferInstance
local instance classicalMildJetSpace : NormedSpace ℝ (torusC1Submodule E) := instNormedSpaceTorusC1

private def classicalSwap {T : ℝ} (f : C(Icc 0 T, C(Torus2, E))) :
    C(Torus2, C(Icc 0 T, E)) :=
  ⟨fun x => ⟨fun t => f t x, (continuous_eval_const x).comp f.continuous⟩, by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (f.continuous.comp continuous_snd).eval continuous_fst⟩

private def classicalJetValue : torusC1Submodule E →L[ℝ] C(Torus2, E) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (torusC1Submodule E).subtypeL

private theorem classical_integrable_lag {T : ℝ} (hT : 0 ≤ T)
    (f : C(Icc 0 T, C(Torus2, E))) (t : Icc 0 T) :
    IntegrableOn (fun r => flatHeatSmoothing E r (f (projIcc 0 T hT (t.val - r))))
      (Ioc 0 t.val) := by
  have hk := integrableOn_flatHeatSmoothing E t.val
  have hm : AEStronglyMeasurable
      (fun r => flatHeatSmoothing E r (f (projIcc 0 T hT (t.val - r))))
      (volume.restrict (Ioc 0 t.val)) := by
    let app := ContinuousLinearMap.id ℝ (C(Torus2, E) →L[ℝ] torusC1Submodule E)
    apply app.aestronglyMeasurable_comp₂ hk.1
    exact (f.continuous.comp
      (continuous_projIcc.comp (continuous_sub_left t.val))).aestronglyMeasurable
  apply (hk.norm.mul_const ‖f‖).mono' hm
  exact Eventually.of_forall fun r => ((flatHeatSmoothing E r).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _))

/-- The value component of the singular C⁰-to-C¹ time convolution is exactly
the ordinary heat Duhamel integral. -/
theorem duhamelTimeCLM_value {T : ℝ} (hT : 0 ≤ T)
    (f : C(Icc 0 T, C(Torus2, E))) (t : Icc 0 T) :
    (duhamelTimeCLM hT (flatHeatSmoothing E) (integrableOn_flatHeatSmoothing E T) f t).1.1 =
      ∫ s in (0 : ℝ)..t.val,
        flatHeatOperator (t.val - s) (f (projIcc 0 T hT s)) := by
  rw [duhamelTimeCLM_apply, duhamelTimeConvolution_apply]
  change classicalJetValue
    (∫ r in Ioc 0 t.val, flatHeatSmoothing E r (f (projIcc 0 T hT (t.val - r)))) = _
  rw [← (classicalJetValue (E := E)).integral_comp_comm (classical_integrable_lag hT f t)]
  have heq : (∫ r in Ioc 0 t.val,
      classicalJetValue (flatHeatSmoothing E r (f (projIcc 0 T hT (t.val - r))))) =
      ∫ r in Ioc 0 t.val, flatHeatOperator r (f (projIcc 0 T hT (t.val - r))) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    exact flatHeatSmoothing_value hr.1 _
  rw [heq, ← intervalIntegral.integral_of_le t.property.1]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun s : ℝ => flatHeatOperator (t.val - s) (f (projIcc 0 T hT s)))
    (a := (0 : ℝ)) (b := t.val) t.val
  simpa only [sub_sub_cancel, sub_self, sub_zero] using hsub

omit [CompleteSpace E] in
private theorem classical_laplacian_add (f g : C(Torus2, E))
    (hf : ContDiff ℝ 2 (f ∘ torusProj)) (hg : ContDiff ℝ 2 (g ∘ torusProj)) (x : Torus2) :
    flatLap (fun y => f y + g y) x = flatLap f x + flatLap g x := by
  let p : Torus2 → E × E := fun y => (f y, g y)
  have hp : ContDiff ℝ 2 (p ∘ torusProj) := hf.prodMk hg
  let add : E × E →L[ℝ] E := ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E
  have h₀ := torusLaplacian_continuousLinearMap add hp x
  have h₁ := torusLaplacian_continuousLinearMap (ContinuousLinearMap.fst ℝ E E) hp x
  have h₂ := torusLaplacian_continuousLinearMap (ContinuousLinearMap.snd ℝ E E) hp x
  change flatLap (fun y => f y + g y) x = (flatLap p x).1 + (flatLap p x).2 at h₀
  change flatLap f x = (flatLap p x).1 at h₁
  change flatLap g x = (flatLap p x).2 at h₂
  rw [h₁, h₂]
  exact h₀

private theorem classical_heat_integrable (F : ℝ → C(Torus2, E)) (hF : Continuous F)
    {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => flatHeatOperator (t - s) (F s)) volume 0 t := by
  have hc := continuousOn_flatHeatOperator_apply_variable
    (I := Icc (0 : ℝ) t) (g := fun s => t - s)
    (continuous_const.sub continuous_id).continuousOn hF.continuousOn
  exact hc.intervalIntegrable_of_Icc ht

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private def classicalForcingSpatial (S : YMHSetting n 𝔤 V) {T : ℝ} (u : DeTurckPath T 𝔤) :
    C(Torus2, C(Icc 0 T, OneFormVal 𝔤)) :=
  classicalSwap (deturckPathNonlinear S T u)

private def classicalForcingExt (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 ≤ T)
    (u : DeTurckPath T 𝔤) (s : ℝ) : C(Torus2, OneFormVal 𝔤) :=
  torusTimeSlice (classicalForcingSpatial S u) (projIcc 0 T hT s)

private theorem classicalForcingExt_apply (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 ≤ T)
    (u : DeTurckPath T 𝔤) (s : ℝ) (x : Torus2) :
    classicalForcingExt S hT u s x = deturckNonlinearC1 S (u (projIcc 0 T hT s)) x := rfl

private def classicalForcingEvalZero (T : ℝ) :
    DeTurckForcingPath T 𝔤 →L[ℝ] C(Icc 0 T, OneFormVal 𝔤) :=
  (ContinuousMap.evalCLM ℝ (M := OneFormVal 𝔤) (0 : Torus2)).compLeftContinuous ℝ _

private theorem contDiff_classicalForcingSpatial (S : YMHSetting n 𝔤 V) {T : ℝ}
    (u : DeTurckPath T 𝔤)
    (hu : ContDiff ℝ (⊤ : ℕ∞) (fun y => torusTranslatePath (torusProj y) T u)) :
    ContDiff ℝ (⊤ : ℕ∞) (classicalForcingSpatial S u ∘ torusProj) := by
  have h := (classicalForcingEvalZero (𝔤 := 𝔤) T).contDiff.comp
    ((contDiff_deturckPathNonlinear S T).comp hu)
  have heq : classicalForcingSpatial S u ∘ torusProj =
      fun y => classicalForcingEvalZero T (deturckPathNonlinear S T
        (torusTranslatePath (torusProj y) T u)) := by
    funext y
    apply ContinuousMap.ext
    intro t
    change deturckNonlinearC1 S (u t) (torusProj y) =
      deturckNonlinearC1 S (torusTranslateJet (torusProj y) (u t)) 0
    rw [← torusTranslate_deturckNonlinearC1, torusTranslate_apply, zero_add]
  rw [heq]
  simpa only [Function.comp_def] using h

private theorem classical_mild_value (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 ≤ T)
    (A : torusC1Submodule (OneFormVal 𝔤)) (u : DeTurckPath T 𝔤)
    (hfixed : u = freeHeatPath T A + duhamelTimeCLM hT (flatHeatSmoothing (OneFormVal 𝔤))
      (integrableOn_flatHeatSmoothing _ T) ((deturckForcingMap S).comp u)) (t : Icc 0 T) :
    (u t).1.1 = flatHeatOperator t.val A.1.1 +
      ∫ s in (0 : ℝ)..t.val, flatHeatOperator (t.val - s) (classicalForcingExt S hT u s) := by
  have h := congrArg (fun p : DeTurckPath T 𝔤 => (p t).1.1) hfixed
  change (u t).1.1 = (freeHeatPath T A t).1.1 +
    (duhamelTimeCLM hT (flatHeatSmoothing (OneFormVal 𝔤))
      (integrableOn_flatHeatSmoothing _ T) ((deturckForcingMap S).comp u) t).1.1 at h
  rw [freeHeatPath_apply, flatHeatC1_value, duhamelTimeCLM_value] at h
  apply h.trans
  apply congrArg (fun q : C(Torus2, OneFormVal 𝔤) => flatHeatOperator t.val A.1.1 + q)
  apply intervalIntegral.integral_congr
  intro s _
  apply congrArg (flatHeatOperator (t.val - s))
  apply ContinuousMap.ext
  intro x
  simp only [ContinuousMap.comp_apply, deturckForcingMap_apply, classicalForcingExt_apply]

/-- The actual fixed point has the prescribed initial value. -/
theorem mildDeTurckPath_initial (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 ≤ T)
    (A : torusC1Submodule (OneFormVal 𝔤)) (u : DeTurckPath T 𝔤)
    (hfixed : u = freeHeatPath T A + duhamelTimeCLM hT (flatHeatSmoothing (OneFormVal 𝔤))
      (integrableOn_flatHeatSmoothing _ T) ((deturckForcingMap S).comp u)) :
    (u ⟨0, le_rfl, hT⟩).1.1 = A.1.1 := by
  have h := classical_mild_value S hT A u hfixed ⟨0, le_rfl, hT⟩
  simpa only [flatHeatOperator_zero, ContinuousLinearMap.id_apply,
    intervalIntegral.integral_same, add_zero] using h

/-- A spatially smooth actual mild fixed point satisfies the pointwise DeTurck
equation at every interior time. This requires no joint time/space smoothness. -/
theorem hasDerivAt_mildDeTurckPath (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    (A : torusC1Submodule (OneFormVal 𝔤))
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A.1.1 ∘ torusProj)) (u : DeTurckPath T 𝔤)
    (hu : ContDiff ℝ (⊤ : ℕ∞) (fun y => torusTranslatePath (torusProj y) T u))
    (hfixed : u = freeHeatPath T A + duhamelTimeCLM hT.le (flatHeatSmoothing (OneFormVal 𝔤))
      (integrableOn_flatHeatSmoothing _ T) ((deturckForcingMap S).comp u))
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Torus2) :
    HasDerivAt (fun s => (u (projIcc 0 T hT.le s)).1.1 x)
      (flatLap (u ⟨t, ht.1.le, ht.2.le⟩).1.1 x +
        deturckNonlinear S (u ⟨t, ht.1.le, ht.2.le⟩).1.1 x) t := by
  let G := classicalForcingSpatial S u
  let F := classicalForcingExt S hT.le u
  have hG : ContDiff ℝ (⊤ : ℕ∞) (G ∘ torusProj) := contDiff_classicalForcingSpatial S u hu
  have hFs (s : ℝ) : ContDiff ℝ 2 (F s ∘ torusProj) :=
    contDiff_torusTimeSlice G (hG.of_le (by simp)) (projIcc 0 T hT.le s)
  have hF : Continuous F := (continuous_torusTimeSlice G).comp continuous_projIcc
  have hLF : Continuous (fun s => flatLaplacianMap (F s) (hFs s)) :=
    (continuous_flatLaplacianMap_torusTimeSlice G (hG.of_le (by simp))).comp continuous_projIcc
  have hA₂ : ContDiff ℝ 2 (A.1.1 ∘ torusProj) := hA.of_le (by simp)
  have htclosed : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2.le⟩
  have hiF := classical_heat_integrable F hF ht.1.le
  have hiLF := classical_heat_integrable (fun s => flatLaplacianMap (F s) (hFs s)) hLF ht.1.le
  let W : C(Torus2, OneFormVal 𝔤) :=
    ∫ s in (0 : ℝ)..t, flatHeatOperator (t - s) (F s)
  have hWp : (W : Torus2 → OneFormVal 𝔤) = fun y =>
      ∫ s in (0 : ℝ)..t, flatHeatOperator (t - s) (F s) y := by
    funext y
    exact ((ContinuousMap.evalCLM ℝ (M := OneFormVal 𝔤) y).intervalIntegral_comp_comm hiF).symm
  have hW : ContDiff ℝ 2 (W ∘ torusProj) := by
    rw [hWp]
    exact (contDiff_heatDuhamel_integral hT.le G hG ht.1.le).of_le (by simp)
  have hHeat : ContDiff ℝ 2 (flatHeatOperator t A.1.1 ∘ torusProj) :=
    (contDiff_flatHeatOperator_apply ht.1 A.1.1).of_le (by simp)
  have hLW : flatLap W x = ∫ s in (0 : ℝ)..t,
      flatHeatOperator (t - s) (flatLaplacianMap (F s) (hFs s)) x := by
    rw [hWp]
    exact torusLaplacian_heatDuhamel hT.le G hG htclosed x
  have hvalue : (u ⟨t, htclosed⟩).1.1 = flatHeatOperator t A.1.1 + W :=
    classical_mild_value S hT.le A u hfixed ⟨t, htclosed⟩
  have hLap : flatLap (u ⟨t, htclosed⟩).1.1 x =
      flatHeatOperator t (flatLaplacianMap A.1.1 hA₂) x +
        ∫ s in (0 : ℝ)..t, flatHeatOperator (t - s) (flatLaplacianMap (F s) (hFs s)) x := by
    calc
      _ = flatLap (flatHeatOperator t A.1.1) x + flatLap W x := by
        rw [hvalue]
        exact classical_laplacian_add _ _ hHeat hW x
      _ = _ := congrArg₂ (· + ·) (torusLaplacian_flatHeatOperator A.1.1 hA₂ t x) hLW
  have hd := hasDerivAt_heatDuhamel T A.1.1 hA₂ F hFs hF.continuousOn hLF.continuousOn ht
  let ev := ContinuousMap.evalCLM ℝ (M := OneFormVal 𝔤) x
  have hp := ev.hasFDerivAt.comp_hasDerivAt t hd
  have hdvalue : ev (flatHeatOperator t (flatLaplacianMap A.1.1 hA₂) + F t +
      ∫ s in (0 : ℝ)..t, flatHeatOperator (t - s) (flatLaplacianMap (F s) (hFs s))) =
      flatLap (u ⟨t, htclosed⟩).1.1 x + deturckNonlinear S (u ⟨t, htclosed⟩).1.1 x := by
    change flatHeatOperator t (flatLaplacianMap A.1.1 hA₂) x + F t x +
      ev (∫ s in (0 : ℝ)..t, flatHeatOperator (t - s) (flatLaplacianMap (F s) (hFs s))) = _
    rw [← ev.intervalIntegral_comp_comm hiLF, hLap]
    change _ + classicalForcingExt S hT.le u t x + _ = _
    rw [classicalForcingExt_apply, projIcc_of_mem hT.le htclosed, deturckNonlinearC1_apply]
    abel
  rw [hdvalue] at hp
  apply hp.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  have hsclosed : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le⟩
  rw [projIcc_of_mem hT.le hsclosed]
  exact congrArg (fun q : C(Torus2, OneFormVal 𝔤) => q x)
    (classical_mild_value S hT.le A u hfixed ⟨s, hsclosed⟩)

end

end YangMillsGlobal

end
