/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `dyadicJetBound_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import YangMillsGlobal.Frozen.Setting.Torus2

/-! # dyadicJetBound -/

public section

open scoped ENNReal

namespace YangMillsGlobal

/-- The supremum of the two weighted initial
jet sizes over the dyadic tail (L13574–13577). -/
@[expose] noncomputable def dyadicJetBound {E : Type*} [NormedAddCommGroup E]
    (D : Fin 2 → (Torus2 → E) → Torus2 → E) (J : ℕ) (ν : ℝ)
    (f : ℕ → Torus2 → E) : ℝ≥0∞ :=
  ⨆ j : ℕ, max (ENNReal.ofReal ((2 : ℝ) ^ ((J + j : ℕ) * ν)) *
      (⨆ x, ‖f (J + j) x‖ₑ))
    (ENNReal.ofReal ((2 : ℝ) ^ ((J + j : ℕ) * (ν - 1))) *
      ∑ i : Fin 2, ⨆ x, ‖D i (f (J + j)) x‖ₑ)

end YangMillsGlobal

end
