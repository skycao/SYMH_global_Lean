/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- Frozen definition anchor `Modified_WindowData_v1`.
-- See frozen-anchors.json. Do not edit.

public import YangMillsGlobal.Frozen.Section11.WindowConn
public import YangMillsGlobal.Frozen.Section11.ModWindowData

/-! # WindowData -/

public section

namespace YangMillsGlobal.Modified

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}

local notation "Noise" => NoiseSpace 𝔤 V

/-- Internal (#98; L14209–14222). Planned whole-window limits, translated connection window,
and first-half transfer along the time-dependent rough YM flow. -/
@[expose] def WindowData (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients)
    (χ ρ : ℝ → ℝ) (i : Input S ϰ a ε δ γ₀) (w : ℝ → TestDual Noise) : Prop :=
  ModWindowData S ϰ (stateCap S ϰ a ε δ γ₀ i.1) (plannedHalf D k i.1) χ ρ (D.base.plan i.1) w
    (D.fullA i) (D.fullH i) (windowConn D k i) (D.transfer i)

end YangMillsGlobal.Modified

end
