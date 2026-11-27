module

-- Frozen definition anchor `Modified_halfDelay_v1`.
-- See frozen-anchors.json. Do not edit.

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # halfDelay -/

public section

open scoped NNReal

namespace YangMillsGlobal.Modified

/-- Internal (#98; L14139–14145). The predictable connection window offset. -/
@[expose] noncomputable def halfDelay (ε δ Cchange Dec : ℝ) (T : ℝ≥0) : ℝ≥0 :=
  if Dec ≤ (16 * Cchange + 1) * (T : ℝ)⁻¹ ∧ (T : ℝ) < min δ ε then T / 2 else 0

end YangMillsGlobal.Modified

end
