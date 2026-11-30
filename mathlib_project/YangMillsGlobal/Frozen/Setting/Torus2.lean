/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `torus2_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The torus 𝕋² (frozen)

`Torus2` = (ℝ/2πℤ)² as its own type (R-013), with its companion instance `fact_two_pi_pos`.
Source: `Yang-Mills_Global.tex` L985. Approval: `formalization/RULINGS.md#A-003`.
-/

@[expose] public section

namespace YangMillsGlobal

instance fact_two_pi_pos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The torus 𝕋² = (ℝ/2πℤ)² (L985). Its `volume` is the product Haar (Lebesgue) measure, of
total mass (2π)². -/
abbrev Torus2 : Type := Fin 2 → AddCircle (2 * Real.pi)

end YangMillsGlobal

end
