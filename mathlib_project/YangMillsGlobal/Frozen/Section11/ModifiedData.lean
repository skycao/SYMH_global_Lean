/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- Frozen definition anchor `Modified_ModifiedData_v1`.
-- See frozen-anchors.json. Do not edit.

public import YangMillsGlobal.Frozen.Section11.ModifiedInput
public import YangMillsGlobal.Frozen.Section11.RestartMaps
public import Mathlib.Topology.ContinuousMap.Algebra

/-! # ModifiedData -/

@[expose] public section

namespace YangMillsGlobal.Modified

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "HField" => (Torus2 → V)
local notation "State" => RestartState

/-- Internal (#98; L14134–14234). One ordinary preparation and response, with the modified
endpoint selector and the planned linear fields through the full cap. `transfer` uses the first
connection window even when the actual lifetime will shorten. -/
structure ModifiedData (S : YMHSetting n 𝔤 V) (ϰ a ε δ γ₀ : ℝ) where
  base : RestartMaps S ϰ a ε δ γ₀
  large : State S ϰ a ε δ γ₀ → ℝ → HField
  fullA : Input S ϰ a ε δ γ₀ → ℝ → TestDual Conn
  fullH : Input S ϰ a ε δ γ₀ → ℝ → TestDual V
  afterHalf : Input S ϰ a ε δ γ₀ → ℝ → TestDual Conn
  transfer : Input S ϰ a ε δ γ₀ → C(Torus2, Conn)
  next : Input S ϰ a ε δ γ₀ → State S ϰ a ε δ γ₀

end YangMillsGlobal.Modified

end
