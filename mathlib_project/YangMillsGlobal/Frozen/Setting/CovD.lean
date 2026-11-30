/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `covD_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import YangMillsGlobal.Frozen.Setting.OneFormVal
public import YangMillsGlobal.Frozen.Setting.Torus2
public import YangMillsGlobal.Frozen.Setting.TorusPartial

/-!
# Covariant derivative (frozen)

Source: `Yang-Mills_Global.tex` L1050–1056 (`e:defDA`). Approval: `formalization/RULINGS.md#A-003`.
-/

@[expose] public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Covariant derivative ∇_{A,j} φ = ∂_j φ + act(A_j) φ (L1055). `act` is the derivative of an
orthogonal representation on the target: `S.bracket` (ad) on 𝔤-valued maps, `S.ρStar` on
V-valued maps. Meaningful for differentiable φ. -/
noncomputable def covD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤) (j : Fin 2) (φ : Torus2 → E)
    (x : Torus2) : E :=
  torusPartial j φ x + act (A x j) (φ x)

end YangMillsGlobal

end
