/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `LocalUnknowns.zero_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Section8.LocalUnknowns

/-! # LocalUnknowns.zero -/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The five zero block sequences. -/
@[expose] def LocalUnknowns.zero : LocalUnknowns 𝔤 V := ⟨0, 0, 0, 0, 0⟩

end YangMillsGlobal

end
