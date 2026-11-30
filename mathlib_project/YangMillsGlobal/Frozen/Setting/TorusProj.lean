/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `torusProj_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import YangMillsGlobal.Frozen.Setting.Torus2

/-!
# The covering map ℝ² → 𝕋² (frozen)

Source: `Yang-Mills_Global.tex` L985 (R-013). Approval: `formalization/RULINGS.md#A-003`.
-/

@[expose] public section

namespace YangMillsGlobal

/-- The covering map ℝ² → 𝕋². -/
noncomputable def torusProj (x : Fin 2 → ℝ) : Torus2 := fun i => (x i : AddCircle (2 * Real.pi))

end YangMillsGlobal

end
