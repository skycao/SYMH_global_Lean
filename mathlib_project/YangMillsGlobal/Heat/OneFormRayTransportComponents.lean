/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.RayTransport
public import YangMillsGlobal.YMFlow.RoughBackgroundCovariantGradientEnergy

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Componentwise ray transport on one-forms -/

public section

open Set

namespace YangMillsGlobal

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable def diagonalOperator :
    (E →L[ℝ] E) →L[ℝ] (OneFormVal E →L[ℝ] OneFormVal E) :=
  (LinearMap.mk₂ ℝ (fun (A : E →L[ℝ] E) (u : OneFormVal E) =>
    WithLp.toLp 2 (fun j => A (u j)))
    (fun A B u => by
      apply PiLp.ext
      intro j
      change (A + B) (u j) = A (u j) + B (u j)
      exact add_apply A B (u j))
    (fun r A u => by
      apply PiLp.ext
      intro j
      change (r • A) (u j) = r • A (u j)
      rfl)
    (fun A u v => by
      apply PiLp.ext
      intro j
      change A (u j + v j) = A (u j) + A (v j)
      exact map_add A _ _)
    (fun r A u => by
      apply PiLp.ext
      intro j
      change A (r • u j) = r • A (u j)
      exact map_smul A _ _)).toContinuousBilinearMap

private theorem diagonalOperator_apply (A : E →L[ℝ] E) (u : OneFormVal E) (j : Fin 2) :
    diagonalOperator A u j = A (u j) := rfl

/-- Ray transport for the diagonal one-form action computes ordinary ray
transport in each fiber component. -/
theorem transportAlongRay_oneFormDiagonalAction_apply
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T lag : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (y δ : Fin 2 → ℝ) (hlag : lag ∈ Icc 0 (T - s)) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (u : OneFormVal E) (j : Fin 2) :
    transportAlongRay (oneFormDiagonalAction act) (oneFormDiagonalAction_inner_skew act hSkew)
        hB y lag δ r u j = transportAlongRay act hSkew hB y lag δ r (u j) := by
  let P := transportAlongRay act hSkew hB y lag δ
  let Q := transportAlongRay (oneFormDiagonalAction act)
    (oneFormDiagonalAction_inner_skew act hSkew) hB y lag δ
  obtain ⟨h₀, hP, -, -⟩ := transportAlongRay_spec act hSkew hB y δ hlag
  have hUnique := (transportAlongRay_spec (oneFormDiagonalAction act)
    (oneFormDiagonalAction_inner_skew act hSkew) hB y δ hlag).2.2.2
  have hId : diagonalOperator (P 0) = ContinuousLinearMap.id ℝ (OneFormVal E) := by
    change P 0 = ContinuousLinearMap.id ℝ E at h₀
    rw [h₀]
    apply ContinuousLinearMap.ext
    intro v
    apply PiLp.ext
    intro i
    rfl
  have hSolve (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun t => diagonalOperator (P t))
        (ContinuousLinearMap.comp
          (-(oneFormDiagonalAction act).toContinuousBilinearMap (connectionAlongRay B s y lag δ a))
          (diagonalOperator (P a))) (Icc 0 1) a := by
    have h := diagonalOperator.hasFDerivAt.comp_hasDerivWithinAt a (hP a ha)
    refine h.congr_deriv ?_
    apply ContinuousLinearMap.ext
    intro v
    apply PiLp.ext
    intro i
    change diagonalOperator (ContinuousLinearMap.comp
      (-act.toContinuousBilinearMap (connectionAlongRay B s y lag δ a)) (P a)) v i = _
    simp only [diagonalOperator_apply, ContinuousLinearMap.comp_apply, neg_apply]
    rfl
  have hEq : Q r = diagonalOperator (P r) :=
    hUnique (fun t => diagonalOperator (P t)) hId hSolve hr
  exact (congrArg (fun A : OneFormVal E →L[ℝ] OneFormVal E => A u j) hEq).trans
    (diagonalOperator_apply (P r) u j)

/-- The adjoint of diagonal one-form ray transport also acts componentwise. -/
theorem adjoint_transportAlongRay_oneFormDiagonalAction_apply [CompleteSpace E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T lag : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (y δ : Fin 2 → ℝ) (hlag : lag ∈ Icc 0 (T - s)) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (u : OneFormVal E) (j : Fin 2) :
    (transportAlongRay (oneFormDiagonalAction act) (oneFormDiagonalAction_inner_skew act hSkew)
        hB y lag δ r).adjoint u j = (transportAlongRay act hSkew hB y lag δ r).adjoint (u j) := by
  let P := transportAlongRay act hSkew hB y lag δ r
  let Q := transportAlongRay (oneFormDiagonalAction act)
    (oneFormDiagonalAction_inner_skew act hSkew) hB y lag δ r
  have hVec : Q.adjoint u = WithLp.toLp 2 (fun i => P.adjoint (u i)) := by
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change inner ℝ (u i) (Q v i) = inner ℝ (P.adjoint (u i)) (v i)
    have hi : Q v i = P (v i) :=
      transportAlongRay_oneFormDiagonalAction_apply act hSkew hB y δ hlag hr v i
    rw [hi, ContinuousLinearMap.adjoint_inner_left]
  exact congrArg (fun v : OneFormVal E => v j) hVec

end YangMillsGlobal

end
