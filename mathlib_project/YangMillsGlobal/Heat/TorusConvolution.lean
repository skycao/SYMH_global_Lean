/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Setting.Torus2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Convolution on continuous functions on the two-torus -/

public section

open MeasureTheory

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convolution with a scalar kernel, using the unnormalized torus volume. -/
@[expose] noncomputable def torusConvolution (k : C(Torus2, ℝ))
    (f : C(Torus2, E)) (x : Torus2) : E :=
  ∫ y, k y • f (x - y)

theorem continuous_torusConvolution (k : C(Torus2, ℝ)) (f : C(Torus2, E)) :
    Continuous (torusConvolution k f) := by
  have h : Continuous (fun z : Torus2 × Torus2 => k z.2 • f (z.1 - z.2)) :=
    (k.continuous.comp continuous_snd).smul
      (f.continuous.comp (continuous_fst.sub continuous_snd))
  unfold torusConvolution
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := volume)
      (f := fun x y => k y • f (x - y)) h isCompact_univ)

private theorem integrable_torusConvolutionIntegrand (k : C(Torus2, ℝ))
    (f : C(Torus2, E)) (x : Torus2) : Integrable (fun y => k y • f (x - y)) := by
  have h : Continuous (fun y => k y • f (x - y)) :=
    k.continuous.smul (f.continuous.comp (continuous_const.sub continuous_id))
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem norm_torusConvolution_le (k : C(Torus2, ℝ)) (f : C(Torus2, E))
    (x : Torus2) : ‖torusConvolution k f x‖ ≤ (∫ y, ‖k y‖) * ‖f‖ := by
  have hk : Integrable (fun y => ‖k y‖) :=
    k.continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ y, ‖k y • f (x - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖k y‖ * ‖f‖ :=
      integral_mono (integrable_torusConvolutionIntegrand k f x).norm (hk.mul_const _) fun y => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm (x - y)) (norm_nonneg _)
    _ = _ := integral_mul_const _ _

private noncomputable def torusConvolutionLinear (k : C(Torus2, ℝ)) :
    C(Torus2, E) →ₗ[ℝ] C(Torus2, E) where
  toFun f := ⟨torusConvolution k f, continuous_torusConvolution k f⟩
  map_add' f g := by
    ext x
    change torusConvolution k (f + g) x = torusConvolution k f x + torusConvolution k g x
    simp only [torusConvolution, ContinuousMap.add_apply, smul_add]
    exact integral_add (integrable_torusConvolutionIntegrand k f x)
      (integrable_torusConvolutionIntegrand k g x)
  map_smul' c f := by
    ext x
    change torusConvolution k (c • f) x = c • torusConvolution k f x
    simp only [torusConvolution, ContinuousMap.smul_apply, smul_comm (k _) c, integral_smul]

private theorem norm_torusConvolutionLinear_le (k : C(Torus2, ℝ)) (f : C(Torus2, E)) :
    ‖torusConvolutionLinear k f‖ ≤ (∫ y, ‖k y‖) * ‖f‖ :=
  (ContinuousMap.norm_le _ (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (norm_nonneg _))).2
    (norm_torusConvolution_le k f)

noncomputable def torusConvolutionCLM [CompleteSpace E] (k : C(Torus2, ℝ)) :
    C(Torus2, E) →L[ℝ] C(Torus2, E) :=
  (torusConvolutionLinear k).mkContinuous (∫ y, ‖k y‖) (norm_torusConvolutionLinear_le k)

theorem torusConvolutionCLM_apply [CompleteSpace E] (k : C(Torus2, ℝ))
    (f : C(Torus2, E)) (x : Torus2) :
    torusConvolutionCLM k f x = torusConvolution k f x := by
  unfold torusConvolutionCLM torusConvolutionLinear
  rfl

theorem norm_torusConvolutionCLM_le [CompleteSpace E] (k : C(Torus2, ℝ)) :
    ‖torusConvolutionCLM (E := E) k‖ ≤ ∫ y, ‖k y‖ := by
  unfold torusConvolutionCLM
  exact (torusConvolutionLinear (E := E) k).mkContinuous_norm_le
    (integral_nonneg fun y => norm_nonneg (k y)) (norm_torusConvolutionLinear_le k)

theorem norm_torusConvolutionCLM_le_one [CompleteSpace E] (k : C(Torus2, ℝ))
    (hk : ∀ y, 0 ≤ k y) (hmass : (∫ y, k y) = 1) :
    ‖torusConvolutionCLM (E := E) k‖ ≤ 1 := by
  simpa only [Real.norm_of_nonneg (hk _), hmass] using norm_torusConvolutionCLM_le (E := E) k

theorem torusConvolutionCLM_const [CompleteSpace E] (k : C(Torus2, ℝ)) (e : E) :
    torusConvolutionCLM k (ContinuousMap.const Torus2 e) =
      ContinuousMap.const Torus2 ((∫ y, k y) • e) := by
  ext x
  rw [torusConvolutionCLM_apply]
  exact integral_smul_const (fun y => k y) e

end YangMillsGlobal

end
