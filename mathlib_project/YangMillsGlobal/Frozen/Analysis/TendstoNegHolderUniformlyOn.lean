/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `tendstoNegHolderUniformlyOn_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import YangMillsGlobal.Frozen.Analysis.NegHolderNorm
public import YangMillsGlobal.Frozen.Analysis.TestDual

/-!
# Convergence in C⁰_t 𝒞^α_x (frozen)

Source: `Yang-Mills_Global.tex` L1943 (item (i) of `thm:global_soft`).
Approval: `formalization/RULINGS.md#A-004`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

/-- `F i → u` in C⁰_t 𝒞^α_x(I × 𝕋², E) (α < 0) along the filter `l`:
sup_{t ∈ I} ‖F i t − u t‖_{𝒞^α} → 0. -/
def TendstoNegHolderUniformlyOn {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (α : ℝ)
    (I : Set ℝ) (F : ι → ℝ → TestDual E) (u : ℝ → TestDual E) (l : Filter ι) : Prop :=
  Filter.Tendsto (fun i => ⨆ t ∈ I, negHolderNorm α (F i t - u t)) l (𝓝 0)

end YangMillsGlobal

end
