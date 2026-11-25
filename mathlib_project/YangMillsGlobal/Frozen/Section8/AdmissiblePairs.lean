-- Frozen definition anchor `AdmissiblePairs_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Local.LowDyadicScale

/-! # AdmissiblePairs -/

public section

namespace YangMillsGlobal

@[expose] section

/-- All pairs of admissible dyadic scales, used in the full product `Q` (L7952–7954). -/
abbrev AdmissiblePairs (T : ℝ) : Type :=
  {v : ℕ × ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ v.1 ∧ lowDyadicScale T ≤ (2 : ℝ) ^ v.2}

end

end YangMillsGlobal

end
