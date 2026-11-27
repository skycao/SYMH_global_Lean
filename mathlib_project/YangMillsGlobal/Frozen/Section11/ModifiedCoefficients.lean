module

-- Frozen definition anchor `Modified_Coefficients_v1`.
-- See frozen-anchors.json. Do not edit.

public import Mathlib.Data.Real.Basic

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
