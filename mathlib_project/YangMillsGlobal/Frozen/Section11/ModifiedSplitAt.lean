/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- Frozen definition anchor `Modified_modifiedSplitAt_v1`.
-- See frozen-anchors.json. Do not edit.

public import YangMillsGlobal.Frozen.Section11.PlannedHalf
public import YangMillsGlobal.Frozen.Section11.TorusContinuousTestDual

/-! # modifiedSplitAt -/

public section

open scoped NNReal

namespace YangMillsGlobal.Modified

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}

/-- Internal (#98; L14148–14157). Move the transfer between the two connection summands on an
active completion, preserving the total field and the two Higgs summands. -/
@[expose] noncomputable def modifiedSplitAt (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients)
    (i : Input S ϰ a ε δ γ₀) (s : ℝ≥0) : Split 𝔤 V :=
  let T := stateCap S ϰ a ε δ γ₀ i.1
  let z := (D.base.path i).state s
  let v := D.transfer i
  if plannedHalf D k i.1 ≠ 0 ∧ s = T ∧ D.base.duration i = T then
    { z with Aplus := z.Aplus + v, Aminus := z.Aminus - torusContinuousTestDual v }
  else z

end YangMillsGlobal.Modified

end
