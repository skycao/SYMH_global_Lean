/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- Frozen definition anchor `Modified_decrease_v1`.
-- See frozen-anchors.json. Do not edit.

public import YangMillsGlobal.Frozen.Section11.ModifiedData
public import YangMillsGlobal.Frozen.Section11.ModifiedCoefficients
public import YangMillsGlobal.Frozen.Section5.DeterministicDecrease
public import YangMillsGlobal.Frozen.Params.ROf

/-! # decrease -/

public section

namespace YangMillsGlobal.Modified

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}

local notation "State" => RestartState

/-- Internal (#98; L14141, L14908–14916). The same deterministic decrease evaluated at either
elapsed time, using the same full-slab large-Higgs selection. -/
@[expose] noncomputable def decrease (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients)
    (b : State S ϰ a ε δ γ₀) (s : ℝ) : ℝ :=
  let d := D.base.plan b
  deterministicDecrease S (rOf ϰ) k.γ₁ k.c₄ k.cᵣ s d.Bplus (d.B + d.C)
    b.val.1.Hplus (D.large b)

end YangMillsGlobal.Modified

end
