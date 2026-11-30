/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `isLocBddNegHolder_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import YangMillsGlobal.Frozen.Analysis.NegHolderNorm
public import YangMillsGlobal.Frozen.Analysis.NegHolderSpace
public import YangMillsGlobal.Frozen.Analysis.TestDual

/-!
# L^∞_{t,loc} 𝒞^α_x, read pointwise (frozen)

Source: `Yang-Mills_Global.tex` L1941 (`thm:global_soft`), L2230 (`thm:global_hard`).
Approval: `formalization/RULINGS.md#A-004`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

/-- `u ∈ L^∞_{t,loc} 𝒞^α_x([0, ∞) × 𝕋², E)` (α < 0), read pointwise: u(t) ∈ 𝒞^α_x for every
t ≥ 0, and sup_{t ∈ [0,T]} ‖u(t)‖_{𝒞^α} < ∞ for every T. This everywhere bound is stronger than
an essential bound; time measurability is not included. -/
def IsLocBddNegHolder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (α : ℝ)
    (u : ℝ → TestDual E) : Prop :=
  (∀ t, 0 ≤ t → u t ∈ negHolderSpace α) ∧
    ∀ T : ℝ, ⨆ t ∈ Set.Icc (0 : ℝ) T, negHolderNorm α (u t) < ⊤

end YangMillsGlobal

end
