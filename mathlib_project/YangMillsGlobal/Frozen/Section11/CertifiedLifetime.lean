-- Frozen definition anchor `certifiedLifetime_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Basic.NNReal.Defs

/-! # certifiedLifetime -/

public section

open scoped NNReal

namespace YangMillsGlobal

variable {Ω : Type*}

/-- The supremum of the positive certified lengths not exceeding the planned cap.
It is zero when no positive length up to the cap is certified. -/
@[expose] noncomputable def certifiedLifetime (cap : ℝ≥0) (good : ℝ≥0 → Set Ω)
    (ω : Ω) : ℝ≥0 :=
  sSup {S : ℝ≥0 | 0 < S ∧ S ≤ cap ∧ ω ∈ good S}

end YangMillsGlobal

end
