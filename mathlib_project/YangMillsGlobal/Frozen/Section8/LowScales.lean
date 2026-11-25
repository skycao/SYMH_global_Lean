-- Frozen definition anchor `lowScales_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Local.LowDyadicScale

/-! # lowScales -/

public section

namespace YangMillsGlobal

/-- The low-frequency indices `l ≤ k` at admissible scales with `2^l ≪_θ 2^k` (L7939–7941 and L7948). -/
@[expose] noncomputable def lowScales (T θ : ℝ) (k : ℕ) : Finset ℕ :=
  (Finset.range (k + 1)).filter fun l =>
    lowDyadicScale T ≤ (2 : ℝ) ^ l ∧ (2 : ℝ) ^ l ≤ ((2 : ℝ) ^ k) ^ (1 - θ)

end YangMillsGlobal

end
