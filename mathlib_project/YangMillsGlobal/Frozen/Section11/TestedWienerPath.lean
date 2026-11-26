-- Frozen definition anchor `TestedWienerPath_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import YangMillsGlobal.Frozen.Analysis.TestFunctions

/-! # TestedWienerPath -/

public section

open scoped NNReal

namespace YangMillsGlobal

@[expose] section

/-- The scalar cylindrical evaluations used by `testedWienerPath`. -/
abbrev TestedWienerPath (Y : Type*) := (ℝ≥0 × testFunctions × Y) → ℝ

end

end YangMillsGlobal

end
