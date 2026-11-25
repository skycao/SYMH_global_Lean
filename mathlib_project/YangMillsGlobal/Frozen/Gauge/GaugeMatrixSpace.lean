-- Frozen definition anchor `GaugeMatrixSpace_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

/-! # GaugeMatrixSpace -/

public section

namespace YangMillsGlobal

/-- Real square matrices carrying the entrywise gauge norm. -/
abbrev GaugeMatrixSpace (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

end YangMillsGlobal

end
