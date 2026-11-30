/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `stateCap_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Section11.CapOf
public import YangMillsGlobal.Frozen.Section11.RestartState

/-! # stateCap -/

public section

open scoped NNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The cap attached to an admissible indexed split. -/
@[expose] noncomputable def stateCap (S : YMHSetting n 𝔤 V) (ϰ a ε δ γ₀ : ℝ)
    (b : RestartState S ϰ a ε δ γ₀) : ℝ≥0 :=
  capOf S ε δ (rOf ϰ) γ₀ b.val.1.Aplus b.val.1.Hplus b.val.2

end YangMillsGlobal

end
