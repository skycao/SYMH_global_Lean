/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `Split_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Analysis.TestDual
public import YangMillsGlobal.Frozen.Setting.OneFormVal

/-! # Split -/

public section

open scoped NNReal

namespace YangMillsGlobal

@[expose] section

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A restart state split into a smooth part and a rough part. -/
structure Split (𝔤 V : Type*) [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  Aplus : Torus2 → OneFormVal 𝔤
  Hplus : Torus2 → V
  Aminus : TestDual (OneFormVal 𝔤)
  Hminus : TestDual V

end

end YangMillsGlobal

end
