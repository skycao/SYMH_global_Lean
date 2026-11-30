/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `isRightLimitNegHolder_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import YangMillsGlobal.Frozen.Analysis.NegHolderNorm
public import YangMillsGlobal.Frozen.Analysis.NegHolderSpace
public import YangMillsGlobal.Frozen.Analysis.TestDual

/-!
# Right limits in 𝒞^α_x (frozen)

Source: `Yang-Mills_Global.tex` L1944 (item (ii) of `thm:global_soft`).
Approval: `formalization/RULINGS.md#A-004`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

/-- `v` is the right limit u(t+) of `u` at `t` in 𝒞^α_x (α < 0). -/
def IsRightLimitNegHolder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (α : ℝ)
    (u : ℝ → TestDual E) (t : ℝ) (v : TestDual E) : Prop :=
  v ∈ negHolderSpace α ∧ Filter.Tendsto (fun s => negHolderNorm α (u s - v)) (𝓝[>] t) (𝓝 0)

end YangMillsGlobal

end
