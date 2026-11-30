/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `StepPath_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Section11.Split
public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-! # StepPath -/

public section

open scoped NNReal

namespace YangMillsGlobal

@[expose] section

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- The solution, linear limit and restart state of a closed step. -/
structure StepPath (S : YMHSetting n 𝔤 V) where
  A : ℝ → TestDual Conn
  H : ℝ → TestDual V
  U : ℝ → TestDual Conn
  Z : ℝ → TestDual V
  state : ℝ → Split 𝔤 V

end

end YangMillsGlobal

end
