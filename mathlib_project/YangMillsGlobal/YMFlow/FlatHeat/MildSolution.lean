/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.FlatHeat.FirstJet
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
import YangMillsGlobal.YMFlow.DeTurck.Orbit

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.ProjIcc

/-!
# The mild solution of the forced heat equation on the two-torus
-/

public section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace YangMillsGlobal

noncomputable local instance duhamelMapGroup {E : Type*} [NormedAddCommGroup E] :
    NormedAddCommGroup C(Torus2, E) := inferInstance

noncomputable local instance duhamelMapSpace {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] : NormedSpace ℝ C(Torus2, E) := inferInstance

/-- Strong continuity and the contraction bound give joint continuity with
a continuously varying datum, including elapsed time zero. -/
theorem continuousOn_flatHeatOperator_apply_variable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {X : Type*} [TopologicalSpace X]
    {I : Set X} {g : X → ℝ} {u : X → C(Torus2, E)}
    (hg : ContinuousOn g I) (hu : ContinuousOn u I) :
    ContinuousOn (fun s => flatHeatOperator (g s) (u s)) I :=
  continuous_flatHeatEvolution_apply.comp_continuousOn
    ((continuous_real_toNNReal.comp_continuousOn hg).prodMk hu)

private theorem duhamel_partial_clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {u : Torus2 → E}
    (hu : Differentiable ℝ (u ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => L (u y)) x = L (torusPartial j u x) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hd := L.hasFDerivAt.comp y (hu y).hasFDerivAt
  change HasFDerivAt ((fun y => L (u y)) ∘ torusProj) _ y at hd
  rw [torusPartial_torusProj hd.differentiableAt, torusPartial_torusProj (hu y), hd.fderiv]
  rfl

private theorem duhamel_partial_smooth {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Torus2 → E}
    (hu : ContDiff ℝ 2 (u ∘ torusProj)) (j : Fin 2) :
    ContDiff ℝ 1 (torusPartial j u ∘ torusProj) := by
  have heq : torusPartial j u ∘ torusProj =
      fun y => fderiv ℝ (u ∘ torusProj) y (Pi.single j 1) :=
    funext fun y => torusPartial_torusProj (hu.differentiable (by simp) y) j
  rw [heq]
  have hfd : ContDiff ℝ 1 (fderiv ℝ (u ∘ torusProj)) :=
    contDiff_iff_contDiffAt.mpr fun _ => hu.contDiffAt.fderiv_right_succ (n := 1)
  exact (ContinuousLinearMap.apply ℝ E (Pi.single j 1)).contDiff.comp hfd

/-- The flat Laplacian of a C² datum, bundled as a continuous field. -/
@[expose] noncomputable def flatLaplacianMap {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : C(Torus2, E)) (hu : ContDiff ℝ 2 (u ∘ torusProj)) : C(Torus2, E) :=
  ⟨fun y => ∑ j : Fin 2, torusPartial j (torusPartial j u) y, by
    simpa only [Fin.sum_univ_two, Pi.add_def] using
      (continuous_torusPartial (duhamel_partial_smooth hu 0) 0).add
        (continuous_torusPartial (duhamel_partial_smooth hu 1) 1)⟩

/-- The spatial Laplacian commutes with continuous linear maps. -/
theorem torusLaplacian_continuousLinearMap {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {u : Torus2 → E}
    (hu : ContDiff ℝ 2 (u ∘ torusProj)) (x : Torus2) :
    (∑ j : Fin 2, torusPartial j (torusPartial j (fun y => L (u y))) x) =
      L (∑ j : Fin 2, torusPartial j (torusPartial j u) x) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hfirst : torusPartial j (fun y => L (u y)) =
      fun y => L (torusPartial j u y) :=
    funext fun y => duhamel_partial_clm L (hu.differentiable (by norm_num)) j y
  rw [hfirst]
  exact duhamel_partial_clm L ((duhamel_partial_smooth hu j).differentiable (by norm_num)) j x

/-- A continuous time slice of a field valued in continuous paths. -/
@[expose] noncomputable def torusTimeSlice {E K : Type*}
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace E]
    (u : C(Torus2, C(K, E))) (t : K) : C(Torus2, E) :=
  ⟨fun x => u x t, (continuous_eval_const t).comp u.continuous⟩

theorem continuous_torusTimeSlice {E K : Type*}
    [TopologicalSpace K] [CompactSpace K] [LocallyCompactSpace K] [TopologicalSpace E]
    (u : C(Torus2, C(K, E))) : Continuous (torusTimeSlice u) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (u.continuous.comp continuous_snd).eval continuous_fst

theorem contDiff_torusTimeSlice {E K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace K] [CompactSpace K]
    (u : C(Torus2, C(K, E))) (hu : ContDiff ℝ 2 (u ∘ torusProj)) (t : K) :
    ContDiff ℝ 2 (torusTimeSlice u t ∘ torusProj) :=
  (ContinuousMap.evalCLM ℝ (M := E) t).contDiff.comp hu

/-- Spatial C² regularity into the continuous time path gives continuity of
the spatial Laplacian in the time variable. -/
theorem continuous_flatLaplacianMap_torusTimeSlice {E K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace K] [CompactSpace K] [LocallyCompactSpace K]
    (u : C(Torus2, C(K, E))) (hu : ContDiff ℝ 2 (u ∘ torusProj)) :
    Continuous (fun t => flatLaplacianMap (torusTimeSlice u t)
      (contDiff_torusTimeSlice u hu t)) := by
  have heq (t : K) : flatLaplacianMap (torusTimeSlice u t)
      (contDiff_torusTimeSlice u hu t) = torusTimeSlice (flatLaplacianMap u hu) t := by
    ext x
    exact torusLaplacian_continuousLinearMap (ContinuousMap.evalCLM ℝ (M := E) t) hu x
  simp_rw [heq]
  exact continuous_torusTimeSlice _

/-- Heat convolution commutes with bounded linear maps of the target space. -/
theorem flatHeatOperator_continuousLinearMap {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) (u : C(Torus2, E)) (t : ℝ) (x : Torus2) :
    L (flatHeatOperator t u x) = flatHeatOperator t
      ⟨fun y => L (u y), L.continuous.comp u.continuous⟩ x := by
  by_cases ht : 0 < t
  · rw [flatHeatOperator_apply_pos ht, flatHeatOperator_apply_pos ht]
    have hk : Continuous (torusHeatKernel t) := continuous_torusHeatKernel ht
    have hi : Integrable (fun y => torusHeatKernel t y • u (x - y)) :=
      (hk.smul
        (u.continuous.comp (continuous_const.sub continuous_id)))
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [← L.integral_comp_comm hi]
    apply integral_congr_ae
    exact Eventually.of_forall fun _ => L.map_smul _ _
  · simp only [flatHeatOperator_nonpos (le_of_not_gt ht), ContinuousLinearMap.id_apply,
      ContinuousMap.coe_mk]

/-- Each spatial derivative of a C¹ datum is transported by the actual heat
operator, including elapsed time zero. -/
theorem torusPartial_flatHeatOperator {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (u : C(Torus2, E)) (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (t : ℝ) (j : Fin 2) (x : Torus2) :
    torusPartial j (flatHeatOperator t u) x = flatHeatOperator t
      ⟨torusPartial j u, continuous_torusPartial hu j⟩ x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let f := torusFirstJet u hu
  have hd := (flatHeatC1 t f).2 y
  rw [flatHeatC1_value, flatHeatC1_derivative] at hd
  change HasFDerivAt (flatHeatOperator t u ∘ torusProj)
    (flatHeatOperator t f.1.2 (torusProj y)) y at hd
  rw [torusPartial_torusProj hd.differentiableAt, hd.fderiv]
  let L := ContinuousLinearMap.apply ℝ E (Pi.single j (1 : ℝ) : Fin 2 → ℝ)
  change L (flatHeatOperator t f.1.2 (torusProj y)) = _
  rw [flatHeatOperator_continuousLinearMap L]
  apply congrArg (fun g : C(Torus2, E) => flatHeatOperator t g (torusProj y))
  apply ContinuousMap.ext
  intro z
  obtain ⟨w, rfl⟩ := torusProj_surjective z
  change torusSpatialDerivative u (torusProj w) (Pi.single j (1 : ℝ)) = _
  rw [torusSpatialDerivative_proj (hu.differentiable (by norm_num) w)]
  exact (torusPartial_torusProj (hu.differentiable (by norm_num) w) j).symm

/-- The flat spatial Laplacian commutes with heat evolution of C² data. -/
theorem torusLaplacian_flatHeatOperator {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (u : C(Torus2, E)) (hu : ContDiff ℝ 2 (u ∘ torusProj))
    (t : ℝ) (x : Torus2) :
    (∑ j : Fin 2, torusPartial j (torusPartial j (flatHeatOperator t u)) x) =
      flatHeatOperator t (flatLaplacianMap u hu) x := by
  let d (j : Fin 2) : C(Torus2, E) :=
    ⟨torusPartial j u, continuous_torusPartial (hu.of_le (by norm_num)) j⟩
  let dd (j : Fin 2) : C(Torus2, E) :=
    ⟨torusPartial j (torusPartial j u),
      continuous_torusPartial (duhamel_partial_smooth hu j) j⟩
  have h₁ (j : Fin 2) : torusPartial j (flatHeatOperator t u) = flatHeatOperator t (d j) :=
    funext fun y => torusPartial_flatHeatOperator u (hu.of_le (by norm_num)) t j y
  have h₂ (j : Fin 2) : torusPartial j (torusPartial j (flatHeatOperator t u)) x =
      flatHeatOperator t (dd j) x := by
    rw [h₁ j]
    exact torusPartial_flatHeatOperator (d j) (duhamel_partial_smooth hu j) t j x
  simp_rw [h₂]
  have heq : (∑ j : Fin 2, dd j) = flatLaplacianMap u hu := by ext y; rfl
  rw [← heq, map_sum, ContinuousMap.sum_apply]

private theorem duhamel_slice_norm_le {E K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace K] [CompactSpace K]
    (f : C(Torus2, C(K, E))) (s : K) : ‖torusTimeSlice f s‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro x
  exact ((f x).norm_coe_le_norm s).trans (f.norm_coe_le_norm x)

private theorem duhamel_forcing_integrable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t)
    (f : C(Torus2, C(Icc (0 : ℝ) T, E))) :
    IntervalIntegrable (fun s => flatHeatOperator (t - s)
      (torusTimeSlice f (projIcc 0 T hT s)) (0 : Torus2)) volume 0 t := by
  have hc := continuousOn_flatHeatOperator_apply_variable
    (I := Icc (0 : ℝ) t) (g := fun s => t - s)
    (u := fun s : ℝ => torusTimeSlice f (projIcc 0 T hT s))
    (continuous_const.sub continuous_id).continuousOn
    (((continuous_torusTimeSlice f).comp (continuous_projIcc (h := hT))).continuousOn)
  exact ((ContinuousMap.evalCLM ℝ (M := E) (0 : Torus2)).continuous.comp_continuousOn hc)
    |>.intervalIntegrable_of_Icc ht

private theorem duhamelEval_norm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t)
    (f : C(Torus2, C(Icc (0 : ℝ) T, E))) :
    ‖∫ s in (0 : ℝ)..t, flatHeatOperator (t - s)
      (torusTimeSlice f (projIcc 0 T hT s)) (0 : Torus2)‖ ≤ t * ‖f‖ := by
  have hnorm (s : ℝ) : ‖flatHeatOperator (t - s)
      (torusTimeSlice f (projIcc 0 T hT s)) (0 : Torus2)‖ ≤ ‖f‖ := by
    let v := torusTimeSlice f (projIcc 0 T hT s)
    calc
      ‖flatHeatOperator (t - s) v (0 : Torus2)‖ ≤ ‖flatHeatOperator (t - s) v‖ :=
        (flatHeatOperator (t - s) v).norm_coe_le_norm 0
      _ ≤ ‖flatHeatOperator (E := E) (t - s)‖ * ‖v‖ :=
        (flatHeatOperator (t - s)).le_opNorm v
      _ ≤ ‖v‖ := mul_le_of_le_one_left (norm_nonneg v)
        (norm_flatHeatOperator_le_one (t - s))
      _ ≤ ‖f‖ := duhamel_slice_norm_le f _
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := t) (C := ‖f‖) (fun s _ => hnorm s)
  simpa only [sub_zero, abs_of_nonneg ht, mul_comm] using hh

private noncomputable def duhamelEvalCLM {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t) :
    C(Torus2, C(Icc (0 : ℝ) T, E)) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ s in (0 : ℝ)..t, flatHeatOperator (t - s)
        (torusTimeSlice f (projIcc 0 T hT s)) (0 : Torus2)
      map_add' := fun f g => by
        rw [← intervalIntegral.integral_add
          (duhamel_forcing_integrable hT ht f) (duhamel_forcing_integrable hT ht g)]
        apply intervalIntegral.integral_congr
        intro s _
        change flatHeatOperator (t - s) (torusTimeSlice (f + g) _) 0 = _
        rw [show torusTimeSlice (f + g) (projIcc 0 T hT s) =
          torusTimeSlice f (projIcc 0 T hT s) + torusTimeSlice g (projIcc 0 T hT s) by
            ext x; rfl, map_add]
        rfl
      map_smul' := fun r f => by
        rw [← intervalIntegral.integral_smul]
        apply intervalIntegral.integral_congr
        intro s _
        change flatHeatOperator (t - s) (torusTimeSlice (r • f) _) 0 = _
        rw [show torusTimeSlice (r • f) (projIcc 0 T hT s) =
          r • torusTimeSlice f (projIcc 0 T hT s) by ext x; rfl, map_smul]
        rfl }
    t (fun f => by
      change ‖∫ s in (0 : ℝ)..t, flatHeatOperator (t - s)
        (torusTimeSlice f (projIcc 0 T hT s)) (0 : Torus2)‖ ≤ t * ‖f‖
      exact duhamelEval_norm hT ht f)

private theorem duhamelEvalCLM_translate {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t)
    (f : C(Torus2, C(Icc (0 : ℝ) T, E))) (a : Torus2) :
    duhamelEvalCLM hT ht (torusTranslate a f) =
      ∫ s in (0 : ℝ)..t, flatHeatOperator (t - s)
        (torusTimeSlice f (projIcc 0 T hT s)) a := by
  change (∫ s in (0 : ℝ)..t, flatHeatOperator (t - s)
    (torusTimeSlice (torusTranslate a f) (projIcc 0 T hT s)) 0) = _
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  change flatHeatOperator (t - s)
    (torusTimeSlice (torusTranslate a f) (projIcc 0 T hT s)) 0 =
    flatHeatOperator (t - s) (torusTimeSlice f (projIcc 0 T hT s)) a
  by_cases hlag : 0 < t - s
  · rw [flatHeatOperator_apply_pos hlag, flatHeatOperator_apply_pos hlag]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      change torusHeatKernel (t - s) y • f (0 - y + a) _ =
        torusHeatKernel (t - s) y • f (a - y) _
      simp only [sub_eq_add_neg, zero_add, add_comm (-y) a]
  · have hz : t - s = 0 := le_antisymm (le_of_not_gt hlag) (sub_nonneg.mpr hs.2)
    simp only [hz, flatHeatOperator_zero, ContinuousLinearMap.id_apply, torusTimeSlice,
      ContinuousMap.coe_mk, torusTranslate_apply, zero_add]

/-- The Duhamel integral preserves spatial smoothness into continuous time
paths, without requiring any time derivative of the forcing. -/
theorem contDiff_heatDuhamel_integral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 ≤ T)
    (F : C(Torus2, C(Icc (0 : ℝ) T, E)))
    (hF : ContDiff ℝ (⊤ : ℕ∞) (F ∘ torusProj))
    {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ (⊤ : ℕ∞) ((fun y => ∫ s in (0 : ℝ)..t,
      flatHeatOperator (t - s) (torusTimeSlice F (projIcc 0 T hT s)) y) ∘ torusProj) := by
  have hh := (duhamelEvalCLM (E := E) hT ht).contDiff.comp
    (contDiff_torusTranslate_orbit F hF)
  simpa only [Function.comp_def, duhamelEvalCLM_translate] using hh

/-- The spatial Laplacian passes through the complete Duhamel time integral
when the forcing is smooth as a map into continuous time paths. -/
theorem torusLaplacian_heatDuhamel {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 ≤ T)
    (F : C(Torus2, C(Icc (0 : ℝ) T, E)))
    (hF : ContDiff ℝ (⊤ : ℕ∞) (F ∘ torusProj))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : Torus2) :
    (∑ j : Fin 2, torusPartial j (torusPartial j (fun y =>
      ∫ s in (0 : ℝ)..t, flatHeatOperator (t - s)
        (torusTimeSlice F (projIcc 0 T hT s)) y)) x) =
      ∫ s in (0 : ℝ)..t, flatHeatOperator (t - s)
        (flatLaplacianMap (torusTimeSlice F (projIcc 0 T hT s))
          (contDiff_torusTimeSlice F (hF.of_le (by simp)) _)) x := by
  let O (a : Torus2) := torusTranslate a F
  have hO : ContDiff ℝ (⊤ : ℕ∞) (O ∘ torusProj) := contDiff_torusTranslate_orbit F hF
  let LF := flatLaplacianMap F (hF.of_le (by simp))
  have hLO (a : Torus2) :
      (∑ j : Fin 2, torusPartial j (torusPartial j O) a) = torusTranslate a LF := by
    apply ContinuousMap.ext
    intro y
    have hh := torusLaplacian_continuousLinearMap
      (ContinuousMap.evalCLM ℝ (M := C(Icc (0 : ℝ) T, E)) y) (hO.of_le (by simp)) a
    change (∑ j : Fin 2, torusPartial j (torusPartial j (fun z => F (y + z))) a) =
      (∑ j : Fin 2, torusPartial j (torusPartial j O) a) y at hh
    rw [← hh]
    have hfirst (j : Fin 2) : torusPartial j (fun z => F (y + z)) =
        fun z => torusPartial j F (z + y) := by
      funext z
      simpa only [add_comm y] using torusPartial_translate F y z j
    simp_rw [hfirst, torusPartial_translate]
    change (∑ j : Fin 2, torusPartial j (torusPartial j F) (a + y)) =
      ∑ j : Fin 2, torusPartial j (torusPartial j F) (y + a)
    rw [add_comm a y]
  have hh := torusLaplacian_continuousLinearMap (duhamelEvalCLM hT ht.1)
    (hO.of_le (by simp)) x
  have heq : (fun y => duhamelEvalCLM hT ht.1 (O y)) =
      (fun y => ∫ s in (0 : ℝ)..t, flatHeatOperator (t - s)
        (torusTimeSlice F (projIcc 0 T hT s)) y) :=
    funext fun y => duhamelEvalCLM_translate hT ht.1 F y
  rw [heq, hLO, duhamelEvalCLM_translate] at hh
  rw [hh]
  apply intervalIntegral.integral_congr
  intro s _
  apply congrArg (fun f : C(Torus2, E) => flatHeatOperator (t - s) f x)
  apply ContinuousMap.ext
  intro y
  exact (torusLaplacian_continuousLinearMap
    (ContinuousMap.evalCLM ℝ (M := E) (projIcc 0 T hT s)) (hF.of_le (by simp)) y).symm

/-- The generator of the flat heat evolution on spatially twice differentiable data. -/
theorem hasDerivAt_flatHeatOperator_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (u : C(Torus2, E)) (hu : ContDiff ℝ 2 (u ∘ torusProj)) {t : ℝ} (ht : 0 < t)
    (x : Torus2) : HasDerivAt (fun s => flatHeatOperator s u x)
      (flatHeatOperator t (flatLaplacianMap u hu) x) t := by
  have hpos : (0 : ℝ) < Real.toNNReal t := by simpa [Real.coe_toNNReal _ ht.le] using ht
  have heq : flatHeatOperator t (flatLaplacianMap u hu) x =
      ∫ y, torusHeatKernel t (x - y) •
        ∑ j : Fin 2, torusPartial j (torusPartial j u) y := by
    dsimp only [flatHeatOperator]
    rw [flatHeatEvolution_apply_pos_kernel_sub hpos, Real.coe_toNNReal _ ht.le]
    rfl
  rw [heq]
  exact hasDerivAt_flatHeatEvolution_time_eq_integral_laplacian ht u x hu

/-- The generator identity integrated through elapsed time zero. -/
theorem flatHeatOperator_eq_add_integral_laplacian {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (u : C(Torus2, E)) (hu : ContDiff ℝ 2 (u ∘ torusProj))
    {t : ℝ} (ht : 0 ≤ t) :
    flatHeatOperator t u = u +
      ∫ s in (0 : ℝ)..t, flatHeatOperator s (flatLaplacianMap u hu) := by
  have hc := (continuousOn_flatHeatOperator_apply u).mono
    (show Icc (0 : ℝ) t ⊆ Ici 0 from fun _ hs => hs.1)
  have hd := (continuousOn_flatHeatOperator_apply (flatLaplacianMap u hu)).mono
    (show Icc (0 : ℝ) t ⊆ Ici 0 from fun _ hs => hs.1)
  have hi : IntervalIntegrable (fun s => flatHeatOperator s (flatLaplacianMap u hu))
      volume 0 t := hd.intervalIntegrable_of_Icc ht
  ext x
  let ev := ContinuousMap.evalCLM ℝ (M := E) x
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (ev.continuous.comp_continuousOn hc)
    (fun s hs => hasDerivAt_flatHeatOperator_apply u hu hs.1 x)
    (ev.continuous.comp_continuousOn hd |>.intervalIntegrable_of_Icc ht)
  change (∫ s in (0 : ℝ)..t, flatHeatOperator s (flatLaplacianMap u hu) x) =
    flatHeatOperator t u x - flatHeatOperator 0 u x at hh
  simp only [flatHeatOperator_zero, ContinuousLinearMap.id_apply] at hh
  change flatHeatOperator t u x = u x + ev (∫ s in (0 : ℝ)..t,
    flatHeatOperator s (flatLaplacianMap u hu))
  rw [← ev.intervalIntegral_comp_comm hi]
  change flatHeatOperator t u x = u x + ∫ s in (0 : ℝ)..t,
    flatHeatOperator s (flatLaplacianMap u hu) x
  rw [hh]
  abel

private theorem duhamel_triangle_integral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {G : ℝ → ℝ → E} (hG : Continuous (Function.uncurry G)) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, ∫ r in s..t, G r s) =
      ∫ r in (0 : ℝ)..t, ∫ s in (0 : ℝ)..r, G r s := by
  let μ := volume.restrict (Icc (0 : ℝ) t)
  let K (z : ℝ × ℝ) := if z.2 ≤ z.1 then G z.1 z.2 else 0
  have hK : Integrable K (μ.prod μ) := by
    have hGI : Integrable (Function.uncurry G) (μ.prod μ) := by
      rw [Measure.prod_restrict (Icc (0 : ℝ) t) (Icc (0 : ℝ) t)]
      exact hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact hGI.indicator (isClosed_le continuous_snd continuous_fst).measurableSet
  have hswap := integral_integral_swap (f := fun r s => K (r, s)) hK
  have hleft (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
      (∫ r, K (r, s) ∂μ) = ∫ r in s..t, G r s := by
    change (∫ r in Icc (0 : ℝ) t, (Ici s).indicator (fun r => G r s) r) = _
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
    have heq : Ici s ∩ Icc (0 : ℝ) t = Icc s t := by
      ext r
      simp only [mem_inter_iff, mem_Ici, mem_Icc]
      constructor
      · exact fun h => ⟨h.1, h.2.2⟩
      · exact fun h => ⟨h.1, hs.1.trans h.1, h.2⟩
    rw [heq, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hs.2]
  have hright (r : ℝ) (hr : r ∈ Icc (0 : ℝ) t) :
      (∫ s, K (r, s) ∂μ) = ∫ s in (0 : ℝ)..r, G r s := by
    change (∫ s in Icc (0 : ℝ) t, (Iic r).indicator (G r) s) = _
    rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have heq : Iic r ∩ Icc (0 : ℝ) t = Icc 0 r := by
      ext s
      simp only [mem_inter_iff, mem_Iic, mem_Icc]
      constructor
      · exact fun h => ⟨h.2.1, h.1⟩
      · exact fun h => ⟨h.2, h.1, h.2.trans hr.2⟩
    rw [heq, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hr.1]
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  change (∫ s, (∫ r in s..t, G r s) ∂μ) = ∫ r, (∫ s in (0 : ℝ)..r, G r s) ∂μ
  calc
    _ = ∫ s, ∫ r, K (r, s) ∂μ ∂μ :=
      setIntegral_congr_fun measurableSet_Icc fun s hs => (hleft s hs).symm
    _ = ∫ r, ∫ s, K (r, s) ∂μ ∂μ := hswap.symm
    _ = _ := setIntegral_congr_fun measurableSet_Icc hright

/-- Differentiating the inhomogeneous term requires continuity of the forcing
and of its spatial Laplacian, with no time derivative of the forcing. -/
theorem hasDerivAt_heatDuhamel_integral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℝ → C(Torus2, E))
    (hFs : ∀ s, ContDiff ℝ 2 (F s ∘ torusProj))
    (hF : Continuous F)
    (hLF : Continuous (fun s => flatLaplacianMap (F s) (hFs s)))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, flatHeatOperator (r - s) (F s))
      (F t + ∫ s in (0 : ℝ)..t,
        flatHeatOperator (t - s) (flatLaplacianMap (F s) (hFs s))) t := by
  let L (s : ℝ) := flatLaplacianMap (F s) (hFs s)
  let G (r s : ℝ) := flatHeatOperator (max 0 (r - s)) (L s)
  have hGc : Continuous (Function.uncurry G) := by
    apply continuousOn_univ.mp
    exact continuousOn_flatHeatOperator_apply_variable
      ((continuous_const.max (continuous_fst.sub continuous_snd)).continuousOn)
      ((hLF.comp continuous_snd).continuousOn)
  have hRc : Continuous (fun r => ∫ s in (0 : ℝ)..r, G r s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hGc continuous_id
  have hrep (r : ℝ) (hr : 0 ≤ r) :
      (∫ s in (0 : ℝ)..r, flatHeatOperator (r - s) (F s)) =
        (∫ s in (0 : ℝ)..r, F s) +
          ∫ a in (0 : ℝ)..r, ∫ s in (0 : ℝ)..a, G a s := by
    have hinner (s : ℝ) (hs : s ∈ Icc (0 : ℝ) r) :
        flatHeatOperator (r - s) (F s) = F s + ∫ a in s..r, G a s := by
      rw [flatHeatOperator_eq_add_integral_laplacian (F s) (hFs s)
        (sub_nonneg.mpr hs.2)]
      congr 1
      change (∫ a in (0 : ℝ)..r - s, flatHeatOperator a (L s)) = _
      have hshift := intervalIntegral.integral_comp_sub_right
        (fun a => flatHeatOperator a (L s)) (a := s) (b := r) s
      simp only [sub_self] at hshift
      rw [← hshift]
      apply intervalIntegral.integral_congr
      intro a ha
      rw [uIcc_of_le hs.2] at ha
      simp only [G, max_eq_right (sub_nonneg.mpr ha.1)]
    have hJc : Continuous (fun s => ∫ a in s..r, G a s) := by
      have hc : Continuous (fun z : ℝ × ℝ => G z.2 z.1) := hGc.comp continuous_swap
      have h₁ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) (f := fun s a => G a s) hc (0 : ℝ) r
      have h₂ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (μ := volume) (f := fun s a => G a s) (a₀ := (0 : ℝ)) hc continuous_id
      apply (h₁.sub h₂).congr
      intro s
      have ha : Continuous (fun a : ℝ => G a s) :=
        hGc.comp (continuous_id.prodMk continuous_const)
      exact intervalIntegral.integral_interval_sub_left
        (ha.intervalIntegrable (μ := volume) 0 r) (ha.intervalIntegrable (μ := volume) 0 s)
    calc
      _ = ∫ s in (0 : ℝ)..r, (F s + ∫ a in s..r, G a s) :=
        intervalIntegral.integral_congr fun s hs => hinner s (by rwa [uIcc_of_le hr] at hs)
      _ = _ := by
        rw [intervalIntegral.integral_add (hF.intervalIntegrable _ _)
          (hJc.intervalIntegrable _ _), duhamel_triangle_integral hGc hr]
  have hd := ((hF.integral_hasStrictDerivAt 0 t).hasDerivAt).add
    ((hRc.integral_hasStrictDerivAt 0 t).hasDerivAt)
  have hvalue : F t + (∫ s in (0 : ℝ)..t, G t s) = F t +
      ∫ s in (0 : ℝ)..t, flatHeatOperator (t - s) (L s) := by
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.le] at hs
    simp only [G, max_eq_right (sub_nonneg.mpr hs.2)]
  rw [hvalue] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with r hr
  exact hrep r hr.le

/-- The heat generator also holds in the sup norm on smooth data. -/
theorem hasDerivAt_flatHeatOperator {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (u : C(Torus2, E)) (hu : ContDiff ℝ 2 (u ∘ torusProj))
    {t : ℝ} (ht : 0 < t) : HasDerivAt (fun r => flatHeatOperator r u)
      (flatHeatOperator t (flatLaplacianMap u hu)) t := by
  have hc := continuousOn_flatHeatOperator_apply (flatLaplacianMap u hu)
  have hi : IntervalIntegrable (fun r => flatHeatOperator r (flatLaplacianMap u hu))
      volume 0 t := (hc.mono fun _ (hr : _ ∈ Icc (0 : ℝ) t) => hr.1)
        |>.intervalIntegrable_of_Icc ht.le
  have hct := hc.continuousAt (Ici_mem_nhds ht)
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
      (hc.mono Ioi_subset_Ici_self) t ht) hct
  have hh := (hasDerivAt_const t u).add hd
  have hevent : ∀ᶠ r in 𝓝 t, 0 < r := Ioi_mem_nhds ht
  simpa only [zero_add] using hh.congr_of_eventuallyEq
    (hevent.mono fun r hr =>
      flatHeatOperator_eq_add_integral_laplacian u hu hr.le)

/-- The time derivative of the actual mild solution on an open time slab.
The forcing has two spatial derivatives; both it and its spatial Laplacian
are continuous in the sup norm. No time differentiability is imposed on it. -/
theorem hasDerivAt_heatDuhamel {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (b : ℝ) (A : C(Torus2, E)) (hA : ContDiff ℝ 2 (A ∘ torusProj))
    (F : ℝ → C(Torus2, E))
    (hFs : ∀ s, ContDiff ℝ 2 (F s ∘ torusProj))
    (hF : ContinuousOn F (Icc 0 b))
    (hLF : ContinuousOn (fun s => flatLaplacianMap (F s) (hFs s)) (Icc 0 b))
    {t : ℝ} (ht : t ∈ Ioo 0 b) :
    HasDerivAt (fun r => flatHeatOperator r A +
      ∫ s in (0 : ℝ)..r, flatHeatOperator (r - s) (F s))
      (flatHeatOperator t (flatLaplacianMap A hA) + F t +
        ∫ s in (0 : ℝ)..t,
          flatHeatOperator (t - s) (flatLaplacianMap (F s) (hFs s))) t := by
  have hb : 0 ≤ b := ht.1.le.trans ht.2.le
  let c := projIcc (0 : ℝ) b hb
  let Fe (s : ℝ) := F (c s)
  have hFe : Continuous Fe := hF.domRestrict.comp continuous_projIcc
  have hFes (s : ℝ) : ContDiff ℝ 2 (Fe s ∘ torusProj) := hFs (c s)
  have hLFe : Continuous (fun s => flatLaplacianMap (Fe s) (hFes s)) :=
    hLF.domRestrict.comp continuous_projIcc
  have heq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) b) : Fe s = F s := by
    simp only [Fe, c, projIcc_of_mem hb hs]
  have hLeq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) b) :
      flatLaplacianMap (Fe s) (hFes s) = flatLaplacianMap (F s) (hFs s) := by
    ext x
    change (∑ j : Fin 2, torusPartial j (torusPartial j (Fe s)) x) = _
    rw [heq s hs]
    rfl
  have hd := hasDerivAt_heatDuhamel_integral Fe hFes hFe hLFe ht.1
  have hv : Fe t + (∫ s in (0 : ℝ)..t,
      flatHeatOperator (t - s) (flatLaplacianMap (Fe s) (hFes s))) =
      F t + ∫ s in (0 : ℝ)..t,
        flatHeatOperator (t - s) (flatLaplacianMap (F s) (hFs s)) := by
    rw [heq t ⟨ht.1.le, ht.2.le⟩]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1.le] at hs
    exact congrArg (fun f => flatHeatOperator (t - s) f)
      (hLeq s ⟨hs.1, hs.2.trans ht.2.le⟩)
  rw [hv] at hd
  have hdF : HasDerivAt (fun r => ∫ s in (0 : ℝ)..r,
      flatHeatOperator (r - s) (F s))
      (F t + ∫ s in (0 : ℝ)..t,
        flatHeatOperator (t - s) (flatLaplacianMap (F s) (hFs s))) t := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hr.1.le] at hs
    exact congrArg (fun f => flatHeatOperator (r - s) f)
      (heq s ⟨hs.1, hs.2.trans hr.2.le⟩).symm
  convert (hasDerivAt_flatHeatOperator A hA ht.1).add hdF using 1
  simp only [add_assoc]

end YangMillsGlobal

end
