/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `freqAngle_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import YangMillsGlobal.Frozen.Setting.Torus2

/-!
# The angle k·x on 𝕋² (frozen)

Source: `Yang-Mills_Global.tex` L3413–3415 (`def:Holder-space`; Fourier modes for the norm).
Approval: `formalization/RULINGS.md#A-004`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

/-- The angle k·x = k₁x₁ + k₂x₂ ∈ ℝ/2πℤ for a frequency k ∈ ℤ² and x ∈ 𝕋². -/
noncomputable def freqAngle (k : Fin 2 → ℤ) (x : Torus2) : Real.Angle :=
  k 0 • x 0 + k 1 • x 1

end YangMillsGlobal

end
