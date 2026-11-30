/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Analysis.TorusC1
public import YangMillsGlobal.Heat.TorusConvolution
public import YangMillsGlobal.YMFlow.FlatHeat.TorusJet
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Convolution on periodic continuously differentiable fields -/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable local instance convC1MapGroup : NormedAddCommGroup C(Torus2, E) := inferInstance
noncomputable local instance convC1MapSpace : NormedSpace ℝ C(Torus2, E) := inferInstance
noncomputable local instance convC1JetGroup :
    NormedAddCommGroup (torusC1Submodule E) := inferInstance
noncomputable local instance convC1JetSpace :
    NormedSpace ℝ (torusC1Submodule E) := instNormedSpaceTorusC1

omit [CompleteSpace E] in
private theorem hasFDerivAt_sub_torus (f : torusC1Submodule E) (x : Fin 2 → ℝ) (z : Torus2) :
    HasFDerivAt (fun v => f.1.1 (torusProj v - z)) (f.1.2 (torusProj x - z)) x := by
  obtain ⟨w, rfl⟩ := torusProj_surjective z
  have proj_sub (v : Fin 2 → ℝ) : torusProj (v - w) = torusProj v - torusProj w := rfl
  have hf : HasFDerivAt (f.1.1 ∘ torusProj) (f.1.2 (torusProj (x - w))) (x - w) := f.2 _
  simpa only [Function.comp_def, id_eq, proj_sub, ContinuousLinearMap.comp_id] using
    hf.comp x ((hasFDerivAt_id x).sub_const w)

omit [CompleteSpace E] in
/-- Spatial differentiation commutes with convolution of a C¹ field by a continuous kernel. -/
theorem hasFDerivAt_torusConvolution (k : C(Torus2, ℝ)) (f : torusC1Submodule E)
    (x : Fin 2 → ℝ) :
    HasFDerivAt ((torusConvolution k f.1.1) ∘ torusProj)
      (torusConvolution k f.1.2 (torusProj x)) x := by
  let F (v : Fin 2 → ℝ) (y : Torus2) := k y • f.1.1 (torusProj v - y)
  let D (v : Fin 2 → ℝ) (y : Torus2) := k y • f.1.2 (torusProj v - y)
  have hshift (v : Fin 2 → ℝ) : Continuous (fun y : Torus2 => torusProj v - y) :=
    continuous_sub_left (torusProj v)
  have hF (v : Fin 2 → ℝ) : Continuous (F v) :=
    k.continuous.smul (f.1.1.continuous.comp (hshift v))
  have hD (v : Fin 2 → ℝ) : Continuous (D v) :=
    k.continuous.smul (f.1.2.continuous.comp (hshift v))
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume) (F := F) (F' := D)
    (bound := fun _ => ‖k‖ * ‖f.1.2‖) (s := univ) Filter.univ_mem
  · exact Filter.Eventually.of_forall fun v => (hF v).aestronglyMeasurable
  · exact (hF x).integrable_of_hasCompactSupport (.of_compactSpace _)
  · exact (hD x).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y v _ => (norm_smul_le _ _).trans
      (mul_le_mul (k.norm_coe_le_norm y) (f.1.2.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun y v _ => (hasFDerivAt_sub_torus f v y).const_smul (k y)

/-- Convolution on the closed graph of the periodic derivative. -/
noncomputable def torusC1Convolution (k : C(Torus2, ℝ)) (f : torusC1Submodule E) :
    torusC1Submodule E :=
  ⟨(torusConvolutionCLM k f.1.1, torusConvolutionCLM k f.1.2), fun x => by
    simpa only [Function.comp_def, torusConvolutionCLM_apply] using
      hasFDerivAt_torusConvolution k f x⟩

private theorem norm_convolution_apply_le (k : C(Torus2, ℝ)) (g : C(Torus2, E)) :
    ‖torusConvolutionCLM k g‖ ≤ (∫ y, ‖k y‖) * ‖g‖ :=
  ((torusConvolutionCLM k).le_opNorm g).trans
    (mul_le_mul_of_nonneg_right (norm_torusConvolutionCLM_le k) (norm_nonneg _))

theorem norm_torusC1Convolution_le (k : C(Torus2, ℝ)) (f : torusC1Submodule E) :
    ‖torusC1Convolution k f‖ ≤ (∫ y, ‖k y‖) * ‖f‖ := by
  change max ‖torusConvolutionCLM k f.1.1‖ ‖torusConvolutionCLM k f.1.2‖ ≤
    (∫ y, ‖k y‖) * max ‖f.1.1‖ ‖f.1.2‖
  have hmass : 0 ≤ ∫ y, ‖k y‖ := integral_nonneg fun _ => norm_nonneg _
  exact max_le ((norm_convolution_apply_le k f.1.1).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hmass))
    ((norm_convolution_apply_le k f.1.2).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hmass))

omit [CompleteSpace E] in
/-- Move the translation to the kernel so we can differentiate without differentiating the data. -/
theorem torusConvolution_eq_integral_sub (k : C(Torus2, ℝ)) (f : C(Torus2, E)) (x : Torus2) :
    torusConvolution k f x = ∫ y, k (x - y) • f y := by
  simpa [torusConvolution] using
    (integral_sub_left_eq_self (fun y => k (x - y) • f y) volume x)

private noncomputable def kernelDerivativeIntegrand (k : torusC1Submodule ℝ) (f : C(Torus2, E))
    (x y : Torus2) : (Fin 2 → ℝ) →L[ℝ] E := (k.1.2 (x - y)).smulRight (f y)

omit [CompleteSpace E] in
private theorem continuous_kernelDerivativeIntegrand (k : torusC1Submodule ℝ) (f : C(Torus2, E)) :
    Continuous (fun p : Torus2 × Torus2 => kernelDerivativeIntegrand k f p.1 p.2) := by
  exact (ContinuousLinearMap.smulRightL ℝ (Fin 2 → ℝ) E).continuous₂.comp₂
    (k.1.2.continuous.comp (continuous_fst.sub continuous_snd)) (f.continuous.comp continuous_snd)

omit [CompleteSpace E] in
/-- A C¹ scalar kernel sends continuous data into the graph of the periodic derivative. -/
theorem hasFDerivAt_torusConvolution_kernel (k : torusC1Submodule ℝ) (f : C(Torus2, E))
    (x : Fin 2 → ℝ) :
    HasFDerivAt (torusConvolution k.1.1 f ∘ torusProj)
      (∫ y, (k.1.2 (torusProj x - y)).smulRight (f y)) x := by
  simp_rw [Function.comp_def, torusConvolution_eq_integral_sub]
  let F (v : Fin 2 → ℝ) (y : Torus2) := k.1.1 (torusProj v - y) • f y
  have hF (v : Fin 2 → ℝ) : Continuous (F v) :=
    (k.1.1.continuous.comp (continuous_sub_left (torusProj v))).smul f.continuous
  have hD := (continuous_kernelDerivativeIntegrand k f).comp
    (continuous_const (y := torusProj x) |>.prodMk continuous_id)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume) (F := F)
    (F' := fun v y => kernelDerivativeIntegrand k f (torusProj v) y)
    (bound := fun _ => ‖k.1.2‖ * ‖f‖) (s := univ) Filter.univ_mem
  · exact Filter.Eventually.of_forall fun v => (hF v).aestronglyMeasurable
  · exact (hF x).integrable_of_hasCompactSupport (.of_compactSpace _)
  · exact hD.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y v _ => ?_
    rw [kernelDerivativeIntegrand, ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul (k.1.2.norm_coe_le_norm _) (f.norm_coe_le_norm _)
      (norm_nonneg _) (norm_nonneg _)
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun y v _ => (hasFDerivAt_sub_torus k v y).smul_const (f y)

noncomputable def torusConvolutionToC1 (k : torusC1Submodule ℝ) (f : C(Torus2, E)) :
    torusC1Submodule E :=
  ⟨(torusConvolutionCLM k.1.1 f,
    ⟨fun x => ∫ y, kernelDerivativeIntegrand k f x y, by
      simpa only [Measure.restrict_univ] using
        (continuous_parametric_integral_of_continuous (μ := volume)
          (f := kernelDerivativeIntegrand k f)
          (continuous_kernelDerivativeIntegrand k f) isCompact_univ)⟩),
    fun x => by simpa only [Function.comp_def, torusConvolutionCLM_apply,
      ContinuousMap.coe_mk, kernelDerivativeIntegrand] using
      hasFDerivAt_torusConvolution_kernel k f x⟩

theorem norm_torusConvolutionToC1_le (k : torusC1Submodule ℝ) (f : C(Torus2, E)) :
    ‖torusConvolutionToC1 k f‖ ≤ max (∫ y, ‖k.1.1 y‖) (∫ y, ‖k.1.2 y‖) * ‖f‖ := by
  rw [max_mul_of_nonneg _ _ (norm_nonneg f)]
  apply max_le
  · exact (norm_convolution_apply_le _ _).trans (le_max_left _ _)
  · apply le_trans ?_ (le_max_right _ _)
    apply (ContinuousMap.norm_le _ (mul_nonneg (integral_nonneg fun _ => norm_nonneg _)
      (norm_nonneg _))).2
    intro x
    let g := kernelDerivativeIntegrand k f x
    have hg : Continuous g := (continuous_kernelDerivativeIntegrand k f).comp
      (continuous_const (y := x) |>.prodMk continuous_id)
    have hk : Continuous (fun y => ‖k.1.2 (x - y)‖) :=
      (k.1.2.continuous.comp (continuous_sub_left x)).norm
    calc
      ‖∫ y, g y‖ ≤ ∫ y, ‖g y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, ‖k.1.2 (x - y)‖ * ‖f‖ := by
        apply integral_mono (hg.norm.integrable_of_hasCompactSupport (.of_compactSpace _))
          ((hk.mul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _))
        intro y
        change ‖g y‖ ≤ ‖k.1.2 (x - y)‖ * ‖f‖
        rw [show ‖g y‖ = ‖k.1.2 (x - y)‖ * ‖f y‖ from ContinuousLinearMap.norm_smulRight_apply ..]
        exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)
      _ = (∫ y, ‖k.1.2 y‖) * ‖f‖ := by
        rw [integral_mul_const, integral_sub_left_eq_self (fun y => ‖k.1.2 y‖) volume x]

private noncomputable def torusConvolutionToC1Linear (k : torusC1Submodule ℝ) :
    C(Torus2, E) →ₗ[ℝ] torusC1Submodule E where
  toFun := torusConvolutionToC1 k
  map_add' f g := torusC1_ext_value (fun x => by
    change torusConvolutionCLM k.1.1 (f + g) x =
      (torusConvolutionCLM k.1.1 f + torusConvolutionCLM k.1.1 g) x
    rw [map_add])
  map_smul' r f := torusC1_ext_value (fun x => by
    change torusConvolutionCLM k.1.1 (r • f) x = (r • torusConvolutionCLM k.1.1 f) x
    rw [map_smul])

/-- The spatial smoothing operator needed in the time convolution. -/
noncomputable def torusConvolutionToC1CLM (k : torusC1Submodule ℝ) :
    C(Torus2, E) →L[ℝ] torusC1Submodule E :=
  (torusConvolutionToC1Linear k).mkContinuous _ (norm_torusConvolutionToC1_le k)

theorem torusConvolutionToC1CLM_value (k : torusC1Submodule ℝ) (f : C(Torus2, E)) (x : Torus2) :
    (torusConvolutionToC1CLM k f).1.1 x = torusConvolution k.1.1 f x := by
  exact torusConvolutionCLM_apply _ _ _

theorem norm_torusConvolutionToC1CLM_le (k : torusC1Submodule ℝ) :
    ‖torusConvolutionToC1CLM (E := E) k‖ ≤ max (∫ y, ‖k.1.1 y‖) (∫ y, ‖k.1.2 y‖) := by
  apply ContinuousLinearMap.opNorm_le_bound
  · exact (integral_nonneg fun y => norm_nonneg (k.1.1 y)).trans (le_max_left _ _)
  · exact norm_torusConvolutionToC1_le k

private theorem norm_torusConvolutionToC1CLM_le_volume (k : torusC1Submodule ℝ) :
    ‖torusConvolutionToC1CLM (E := E) k‖ ≤ volume.real (univ : Set Torus2) * ‖k‖ := by
  refine (norm_torusConvolutionToC1CLM_le k).trans (max_le ?_ ?_)
  all_goals
    have hconst : (∫ _ : Torus2, ‖k‖) = volume.real (univ : Set Torus2) * ‖k‖ :=
      integral_const _
    rw [← hconst]
    apply integral_mono
    · exact (ContinuousMap.continuous _).norm.integrable_of_hasCompactSupport (.of_compactSpace _)
    · exact integrable_const _
  · exact fun y => (k.1.1.norm_coe_le_norm y).trans (le_max_left _ _)
  · exact fun y => (k.1.2.norm_coe_le_norm y).trans (le_max_right _ _)

theorem continuous_torusConvolutionToC1CLM :
    Continuous (torusConvolutionToC1CLM (E := E)) := by
  let L : torusC1Submodule ℝ →ₗ[ℝ] (C(Torus2, E) →L[ℝ] torusC1Submodule E) :=
    { toFun := torusConvolutionToC1CLM
      map_add' := fun k l => by
        ext f : 1
        apply torusC1_ext_value
        intro x
        change (torusConvolutionToC1CLM (k+l) f).1.1 x =
          (torusConvolutionToC1CLM k f).1.1 x + (torusConvolutionToC1CLM l f).1.1 x
        simp only [torusConvolutionToC1CLM_value, torusConvolution]
        have hi (p : torusC1Submodule ℝ) : Integrable (fun y => p.1.1 y • f (x - y)) :=
          (p.1.1.continuous.smul (f.continuous.comp (continuous_sub_left x)))
            |>.integrable_of_hasCompactSupport (.of_compactSpace _)
        rw [← integral_add (hi k) (hi l)]
        exact integral_congr_ae (Eventually.of_forall fun y => add_smul _ _ _)
      map_smul' := fun r k => by
        ext f : 1
        apply torusC1_ext_value
        intro x
        change (torusConvolutionToC1CLM (r • k) f).1.1 x =
          r • (torusConvolutionToC1CLM k f).1.1 x
        simp only [torusConvolutionToC1CLM_value, torusConvolution, ← integral_smul]
        exact integral_congr_ae (Eventually.of_forall fun y => mul_smul _ _ _) }
  let C := (volume (univ : Set Torus2)).toNNReal
  suffices h : LipschitzWith C (fun k => L k) from h.continuous
  apply LipschitzWith.of_dist_le_mul
  intro k l
  change dist (L k) (L l) ≤ (C : ℝ) * dist k l
  rw [dist_eq_norm, dist_eq_norm, ← L.map_sub]
  exact norm_torusConvolutionToC1CLM_le_volume (E := E) (k-l)

end YangMillsGlobal

end
