/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `plannedSplit_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Section11.Prepared
public import YangMillsGlobal.Frozen.Section11.Split

/-! # plannedSplit -/

public section

open scoped NNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The deterministic split at the planned cap. -/
@[expose] noncomputable def plannedSplit (d : Prepared (n := n) (𝔤 := 𝔤) (V := V) S)
    (T : ℝ≥0) : Split 𝔤 V :=
  ⟨d.B T + d.C T, d.H T, 0, 0⟩

end YangMillsGlobal

end
