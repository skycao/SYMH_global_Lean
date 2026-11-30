/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `localBlockGuard_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Setting.Torus2

/-! # localBlockGuard -/

public section

namespace YangMillsGlobal

/-- Restrict a block sequence to admissible scales and times `c/N² < t ≤ T`, as in L10586
and R-046 (3), extending it by zero on the complement. -/
@[expose] noncomputable def localBlockGuard {E : Type*} [Zero E] (T c : ℝ)
    (φ : ℕ → ℝ → Torus2 → E) : ℕ → ℝ → Torus2 → E :=
  fun j t x =>
    if lowDyadicScale T ≤ (2 : ℝ) ^ j ∧ c / ((2 : ℝ) ^ j) ^ 2 < t ∧ t ≤ T then φ j t x else 0

end YangMillsGlobal

end
