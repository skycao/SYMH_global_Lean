-- Frozen definition anchor `agreement_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Basic.NNReal.Defs

/-! # agreement -/

public section

open scoped NNReal

namespace YangMillsGlobal

/-- The three ordinary equalities defining the agreement event.
-/
@[expose] def agreement {Ω : Type*} (τ T θ θstar : Ω → ℝ≥0)
    (L Lstar : Ω → ℕ) : Set Ω :=
  {sample | τ sample = T sample ∧ L sample = Lstar sample ∧ θ sample = θstar sample}

end YangMillsGlobal

end
