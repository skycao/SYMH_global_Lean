/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `restartEnd_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Section11.RestartInput
public import YangMillsGlobal.Frozen.Section11.RestartMaps

/-! # restartEnd -/

public section

open scoped NNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Noise" => NoiseSpace 𝔤 V

/-- The physical endpoint of the chosen restart duration. -/
@[expose] noncomputable def restartEnd {Ω : Type*} {S : YMHSetting n 𝔤 V}
    {ϰ a ε δ γ₀ : ℝ} (M : RestartMaps S ϰ a ε δ γ₀)
    (W : Ω → ℝ → TestDual Noise) (σ : Ω → WithTop ℝ≥0)
    (b : Ω → RestartState S ϰ a ε δ γ₀) (sample : Ω) : WithTop ℝ≥0 :=
  σ sample + (M.duration (restartInput W σ b sample) : WithTop ℝ≥0)

end YangMillsGlobal

end
