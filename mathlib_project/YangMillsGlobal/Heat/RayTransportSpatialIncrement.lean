/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.RayTransport

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import YangMillsGlobal.Heat.TransportInverse

/-! # Increments in the spatial ray frame -/

public section

open MeasureTheory Set

namespace YangMillsGlobal

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The change after parallel transport at a fixed time is bounded by the
integral of a majorant of the covariant derivative along the spatial ray. -/
theorem norm_sub_transportAlongRay_zero_apply_le_integral
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (hsT : s ≤ T) (y δ : Fin 2 → ℝ)
    {f f' : ℝ → E} {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hf : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' r) (Icc 0 1) r)
    (hbound : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖f' r + act (connectionAlongRay B s y 0 δ r) (f r)‖ ≤ φ r) :
    ‖f 1 - transportAlongRay act hSkew hB y 0 δ 1 (f 0)‖ ≤ ∫ r in (0 : ℝ)..1, φ r := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hLag : (0 : ℝ) ∈ Icc 0 (T - s) := ⟨le_rfl, sub_nonneg.mpr hsT⟩
  let A (r : ℝ) := act.toContinuousBilinearMap (connectionAlongRay B s y 0 δ r)
  let P := transportAlongRay act hSkew hB y 0 δ
  let g (r : ℝ) := (P r).adjoint (f r) - f 0
  let g' (r : ℝ) := (P r).adjoint (f' r + A r (f r))
  obtain ⟨hP₀, hP', -, -⟩ := transportAlongRay_spec act hSkew hB y δ hLag
  have hA (r : ℝ) : (A r).adjoint = -(A r) := by
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left]
    calc
      inner ℝ u (A r v) = inner ℝ (A r v) u := real_inner_comm _ _
      _ = -inner ℝ v (A r u) := hSkew (connectionAlongRay B s y 0 δ r) v u
      _ = -inner ℝ (A r u) v := congrArg Neg.neg (real_inner_comm _ _)
  have hInv (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (v : E) : P r ((P r).adjoint v) = v :=
    DFunLike.congr_fun (transportAlongRay_adjoint_inverse act hSkew hB y δ hLag hr).2 v
  have hAdjNorm (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (v : E) : ‖(P r).adjoint v‖ = ‖v‖ := by
    rw [← norm_transportAlongRay_apply act hSkew hB y δ hLag hr ((P r).adjoint v)]
    change ‖P r ((P r).adjoint v)‖ = ‖v‖
    rw [hInv r hr]
  let adj : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  have hDeriv (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt g (g' r) (Icc 0 1) r := by
    have hAdj : HasDerivWithinAt (fun u => (P u).adjoint) ((P r).adjoint.comp (A r))
        (Icc 0 1) r := by
      refine (adj.hasFDerivAt.comp_hasDerivWithinAt r (hP' r hr)).congr_deriv ?_
      change ((-(A r)).comp (P r)).adjoint = (P r).adjoint.comp (A r)
      rw [ContinuousLinearMap.adjoint_comp, map_neg, hA, neg_neg]
    refine ((hAdj.clm_apply (hf r hr)).sub_const (f 0)).congr_deriv ?_
    simp only [g', ContinuousLinearMap.comp_apply, map_add, add_comm]
  have hZero : g 0 = 0 := by
    change P 0 = ContinuousLinearMap.id ℝ E at hP₀
    simp [g, hP₀, ContinuousLinearMap.adjoint_id]
  have hG : ‖g 1‖ ≤ ∫ r in (0 : ℝ)..1, φ r := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := g) (f' := g')
      (fun r hr => (hDeriv r hr).continuousWithinAt) (fun r hr => ?_) ?_
      (fun r => (hφ.integral_hasStrictDerivAt 0 r).hasDerivAt) (fun r hr => ?_)
      ⟨zero_le_one, le_rfl⟩
    · exact (hDeriv r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hr)
    · simp [hZero]
    · have hr' := Ico_subset_Icc_self hr
      dsimp only [g']
      rw [hAdjNorm r hr']
      exact hbound r hr'
  have hOne : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  calc
    _ = ‖P 1 (g 1)‖ := by simp only [g, map_sub, hInv 1 hOne]; rfl
    _ = ‖g 1‖ := norm_transportAlongRay_apply act hSkew hB y δ hLag hOne (g 1)
    _ ≤ _ := hG

end YangMillsGlobal

end
