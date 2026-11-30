/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `TransferRows_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Setting.OneFormVal
public import YangMillsGlobal.Frozen.Setting.Torus2

/-! # TransferRows -/

public section

open scoped NNReal

namespace YangMillsGlobal

@[expose] section

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The three homogeneous propagation rows in the energy
expansion. -/
structure TransferRows (𝔤 V : Type*) [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] where
  a : ℝ → Torus2 → OneFormVal 𝔤
  hplus : ℝ → Torus2 → V
  hminus : ℝ → Torus2 → V

end

end YangMillsGlobal

end
