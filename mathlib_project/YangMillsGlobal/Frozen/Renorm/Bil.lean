/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `bil_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Setting.YMHSetting
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# The map 𝐁 : V ⊗ V → 𝔤 (frozen)

Source: `Yang-Mills_Global.tex` L1108–1110 (`intro:eq-bil`); R-027 Q6. The import list is the
approved candidate's (audit F8: the `simp` proofs inside the definition are elaborated with it).
Approval: `formalization/RULINGS.md#A-012`.
-/

@[expose] public section

open scoped TensorProduct

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The linear map 𝐁 : V ⊗ V → 𝔤 (`intro:eq-bil`, L1108–1110; R-027 Q6), uniquely determined by
⟨𝐁(u ⊗ v), h⟩_𝔤 = ⟨u, ρ_*(h) v⟩_V for all h ∈ 𝔤: the trilinear form (u, v, h) ↦ ⟨u, ρ_*(h) v⟩_V
is lifted to V ⊗ V and composed with the Riesz isomorphism (𝔤 → ℝ) ≃ 𝔤. -/
noncomputable def bil (S : YMHSetting n 𝔤 V) : V ⊗[ℝ] V →ₗ[ℝ] 𝔤 :=
  ((InnerProductSpace.toDual ℝ 𝔤).symm.toLinearEquiv.toLinearMap.comp
      (LinearMap.toContinuousLinearMap : (𝔤 →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (𝔤 →L[ℝ] ℝ)).toLinearMap).comp
    (TensorProduct.lift
      (LinearMap.mk₂ ℝ
        (fun u v => (innerₛₗ ℝ u).comp
          ((ContinuousLinearMap.apply ℝ V v : (V →L[ℝ] V) →L[ℝ] V).toLinearMap.comp S.ρStar))
        (by intros; ext; simp)
        (by intros; ext; simp)
        (by intros; ext; simp [inner_add_right])
        (by intros; ext; simp [inner_smul_right])))

end YangMillsGlobal

end
