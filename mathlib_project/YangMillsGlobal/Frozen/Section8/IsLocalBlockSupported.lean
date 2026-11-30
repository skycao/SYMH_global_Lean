/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `IsLocalBlockSupported_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Setting.Torus2

/-! # IsLocalBlockSupported -/

public section

namespace YangMillsGlobal

/-- A block sequence is zero at inadmissible scales, on the closed early strip
`t ≤ c/N²` and after `T` (L10586 and R-046 (3)). This extends the blocks by zero outside
the domain measured by `solNorm` and makes `localUnknownsDist` separating. -/
@[expose] def IsLocalBlockSupported {E : Type*} [Zero E] (T c : ℝ)
    (φ : ℕ → ℝ → Torus2 → E) : Prop :=
  ∀ j t, (¬ lowDyadicScale T ≤ (2 : ℝ) ^ j ∨ t ≤ c / ((2 : ℝ) ^ j) ^ 2 ∨ T < t) → φ j t = 0

end YangMillsGlobal

end
