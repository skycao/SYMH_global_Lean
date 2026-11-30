/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- Frozen definition anchor `Modified_endpointLinear_v1`.
-- See frozen-anchors.json. Do not edit.

public import YangMillsGlobal.Frozen.Section11.WindowConn

/-! # endpointLinear -/

public section

namespace YangMillsGlobal.Modified

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}

local notation "Conn" => OneFormVal 𝔤

/-- Internal (#98; L14242–14248). The actual connection input for the next transfer. -/
@[expose] noncomputable def endpointLinear (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients)
    (i : Input S ϰ a ε δ γ₀) : TestDual Conn :=
  let T := stateCap S ϰ a ε δ γ₀ i.1
  let h := plannedHalf D k i.1
  let τ := D.base.duration i
  if h ≠ 0 ∧ τ = T then windowConn D k i ((T : ℝ) - h) else (D.base.path i).U τ

end YangMillsGlobal.Modified

end
