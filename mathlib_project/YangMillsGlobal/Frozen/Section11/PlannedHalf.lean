/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- Frozen definition anchor `Modified_plannedHalf_v1`.
-- See frozen-anchors.json. Do not edit.

public import YangMillsGlobal.Frozen.Section11.ModifiedDecrease
public import YangMillsGlobal.Frozen.Section11.HalfDelay
public import YangMillsGlobal.Frozen.Section11.StateCap

/-! # plannedHalf -/

public section

open scoped NNReal

namespace YangMillsGlobal.Modified

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}

local notation "State" => RestartState

/-- Internal (#98; L14139–14145). The planned half delay of the selected incoming state. -/
@[expose] noncomputable def plannedHalf (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients)
    (b : State S ϰ a ε δ γ₀) : ℝ≥0 :=
  let T := stateCap S ϰ a ε δ γ₀ b
  halfDelay ε δ k.Cchange (decrease D k b T) T

end YangMillsGlobal.Modified

end
