/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- Frozen definition anchor `Modified_windowConn_v1`.
-- See frozen-anchors.json. Do not edit.

public import YangMillsGlobal.Frozen.Section11.PlannedHalf

/-! # windowConn -/

public section

namespace YangMillsGlobal.Modified

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}

local notation "Conn" => OneFormVal 𝔤

/-- Internal (#98; L14209–14218, L15106–15112). Connection field in window time, with the
zero-offset window definitionally using the whole connection field. -/
@[expose] noncomputable def windowConn (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients)
    (i : Input S ϰ a ε δ γ₀) : ℝ → TestDual Conn :=
  if plannedHalf D k i.1 = 0 then D.fullA i else D.afterHalf i

end YangMillsGlobal.Modified

end
