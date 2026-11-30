/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `circleHeatKernel_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import YangMillsGlobal.Frozen.Setting.Torus2

/-! # Periodic Gaussian on the circle (frozen)

Source: `Yang-Mills_Global.tex` L2579–2586. Approval: `formalization/RULINGS.md#A-022`.
 -/

@[expose] public section

namespace YangMillsGlobal

noncomputable def circleHeatKernel (t : ℝ) : AddCircle (2 * Real.pi) → ℝ :=
  AddCircle.liftIoc (2 * Real.pi) 0 fun x =>
    (Real.sqrt (4 * Real.pi * t))⁻¹ *
      ∑' n : ℤ, Real.exp (-((x + (n : ℝ) * (2 * Real.pi)) ^ 2) / (4 * t))

end YangMillsGlobal

end
