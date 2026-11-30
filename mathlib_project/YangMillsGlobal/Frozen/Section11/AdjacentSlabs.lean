/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `AdjacentSlabs_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Section11.RestartState
public import YangMillsGlobal.Frozen.Section11.TestedWienerPath

/-! # AdjacentSlabs -/

public section

open scoped NNReal

namespace YangMillsGlobal

@[expose] section

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Noise" => NoiseSpace 𝔤 V

/-- Two adjacent applications used for the expansion and its
forecast. -/
structure AdjacentSlabs (S : YMHSetting n 𝔤 V) (ϰ a ε δ γ₀ : ℝ) where
  first : RestartState S ϰ a ε δ γ₀ × TestedWienerPath Noise
  second : RestartState S ϰ a ε δ γ₀ × TestedWienerPath Noise

end

end YangMillsGlobal

end
