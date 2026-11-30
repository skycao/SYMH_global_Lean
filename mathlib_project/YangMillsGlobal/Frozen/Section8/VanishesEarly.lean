/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `VanishesEarly_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Order.Interval.Set.Defs
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Setting.Torus2

/-! # VanishesEarly -/

public section

namespace YangMillsGlobal

open Set

/-- The early-time support property for dyadic inputs (R-039, R-046 (4)). Each admissible
block vanishes on the strip `t ∈ [0,T]` with `t < c/N²`. -/
@[expose] def VanishesEarly {E : Type*} [Zero E] (T c : ℝ) (φ : ℕ → ℝ → Torus2 → E) : Prop :=
  ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Icc (0 : ℝ) T,
    t < c / ((2 : ℝ) ^ j) ^ 2 → φ j t = 0

end YangMillsGlobal

end
