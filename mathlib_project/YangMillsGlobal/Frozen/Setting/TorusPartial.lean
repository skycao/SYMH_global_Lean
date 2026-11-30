/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `torusPartial_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import YangMillsGlobal.Frozen.Setting.Torus2

/-!
# Partial derivatives on 𝕋² (frozen)

Source: `Yang-Mills_Global.tex` L1052–1056 (∂_j in ∇_{A,j}), R-013.
Approval: `formalization/RULINGS.md#A-003`.
-/

@[expose] public section

namespace YangMillsGlobal

/-- Partial derivative ∂_j on 𝕋²: the derivative at 0 of `t ↦ f (x + t e_j)`. Meaningful only
where this map is differentiable (otherwise Mathlib's `deriv` returns 0). -/
noncomputable def torusPartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin 2) (f : Torus2 → E) (x : Torus2) : E :=
  deriv (fun t : ℝ => f (x + Pi.single j (t : AddCircle (2 * Real.pi)))) 0

end YangMillsGlobal

end
