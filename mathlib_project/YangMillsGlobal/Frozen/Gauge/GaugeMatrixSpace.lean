/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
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
