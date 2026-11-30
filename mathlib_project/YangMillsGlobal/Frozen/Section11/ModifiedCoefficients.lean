/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- Frozen definition anchor `Modified_Coefficients_v1`.
-- See frozen-anchors.json. Do not edit.

public import Mathlib.Basic.Real.Basic

/-! # Coefficients -/

@[expose] public section

namespace YangMillsGlobal.Modified

/-- Internal (#98; L14124–14150, L14521–14533, L14908–14935).
One set of coefficients for the ordinary and modified rows. -/
structure Coefficients where
  γ₁ : ℝ
  c₄ : ℝ
  cᵣ : ℝ
  Kmid : ℝ
  Cchange : ℝ

end YangMillsGlobal.Modified

end
