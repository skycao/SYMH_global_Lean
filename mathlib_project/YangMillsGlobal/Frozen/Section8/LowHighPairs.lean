/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `LowHighPairs_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Local.LowDyadicScale

/-! # LowHighPairs -/

public section

namespace YangMillsGlobal

@[expose] section

/-- Admissible dyadic pairs `(M,N)` with `M ≪_θ N`, meaning `M ≤ N^{1−θ}` (L7939–7941 and L7946–7951).
The opposite sector interchanges the roles of the two factors. -/
abbrev LowHighPairs (T θ : ℝ) : Type :=
  {v : ℕ × ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ v.1 ∧ lowDyadicScale T ≤ (2 : ℝ) ^ v.2 ∧
    (2 : ℝ) ^ v.1 ≤ ((2 : ℝ) ^ v.2) ^ (1 - θ)}

end

end YangMillsGlobal

end
