/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `diagBlock_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Setting.OneFormVal

/-! # diagBlock -/

public section

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- X acting diagonally on E² (L5392). -/
@[expose] noncomputable def diagBlock (T : E →ₗ[ℝ] E) (w : OneFormVal E) : OneFormVal E :=
  WithLp.toLp 2 fun i => T (w i)

end YangMillsGlobal

end
