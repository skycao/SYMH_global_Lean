/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `isContNegHolderOn_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import YangMillsGlobal.Frozen.Analysis.NegHolderNorm
public import YangMillsGlobal.Frozen.Analysis.NegHolderSpace
public import YangMillsGlobal.Frozen.Analysis.TestDual

/-!
# C⁰_t 𝒞^α_x (frozen)

Source: `Yang-Mills_Global.tex` L1943 (item (i) of `thm:global_soft`), L1652 (initial class).
Approval: `formalization/RULINGS.md#A-004`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

/-- `u ∈ C⁰_t 𝒞^α_x(I × 𝕋², E)` (α < 0, `I` an interval of times): u(t) ∈ 𝒞^α_x for t ∈ I,
continuous in the 𝒞^α norm on I. -/
def IsContNegHolderOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (α : ℝ) (I : Set ℝ)
    (u : ℝ → TestDual E) : Prop :=
  (∀ t ∈ I, u t ∈ negHolderSpace α) ∧
    ∀ t ∈ I, Filter.Tendsto (fun s => negHolderNorm α (u s - u t)) (𝓝[I] t) (𝓝 0)

end YangMillsGlobal

end
