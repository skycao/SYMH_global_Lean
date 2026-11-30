/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `RestartMaps_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Section11.Prepared
public import YangMillsGlobal.Frozen.Section11.RestartState
public import YangMillsGlobal.Frozen.Section11.StepPath
public import YangMillsGlobal.Frozen.Section11.TestedWienerPath

/-! # RestartMaps -/

public section

open scoped NNReal

namespace YangMillsGlobal

@[expose] section

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

/-- A single preparation and causal response can be used at
successive stops. -/
structure RestartMaps (S : YMHSetting n 𝔤 V) (ϰ a ε δ γ₀ : ℝ) where
  plan : RestartState S ϰ a ε δ γ₀ → Prepared S
  continuation : RestartState S ϰ a ε δ γ₀ → ℝ → Torus2 → Conn
  duration : RestartState S ϰ a ε δ γ₀ × TestedWienerPath Noise → ℝ≥0
  path : RestartState S ϰ a ε δ γ₀ × TestedWienerPath Noise → StepPath S
  next : RestartState S ϰ a ε δ γ₀ × TestedWienerPath Noise → RestartState S ϰ a ε δ γ₀

end

end YangMillsGlobal

end
