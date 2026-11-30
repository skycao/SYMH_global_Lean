/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `ResonantPairs_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Local.LowDyadicScale

/-! # ResonantPairs -/

public section

namespace YangMillsGlobal

@[expose] section

/-- Admissible resonant pairs `M ∼_θ N`, with neither low-high ordering (L7942 and L7950–7951). -/
abbrev ResonantPairs (T θ : ℝ) : Type :=
  {v : ℕ × ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ v.1 ∧ lowDyadicScale T ≤ (2 : ℝ) ^ v.2 ∧
    ¬ ((2 : ℝ) ^ v.1 ≤ ((2 : ℝ) ^ v.2) ^ (1 - θ)) ∧
    ¬ ((2 : ℝ) ^ v.2 ≤ ((2 : ℝ) ^ v.1) ^ (1 - θ))}

end

end YangMillsGlobal

end
