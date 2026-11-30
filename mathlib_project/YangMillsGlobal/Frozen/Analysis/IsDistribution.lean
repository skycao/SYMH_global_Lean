/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `isDistribution_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import YangMillsGlobal.Frozen.Analysis.CNorm
public import YangMillsGlobal.Frozen.Analysis.TestDual
public import YangMillsGlobal.Frozen.Analysis.TestFunctions

/-!
# Periodic distributions on 𝕋² (frozen)

Source: `Yang-Mills_Global.tex` L3413–3415 (`def:Holder-space`; distributions of finite order).
Approval: `formalization/RULINGS.md#A-004`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

/-- `u` is an E-valued periodic distribution on 𝕋²: it is bounded by a C^k norm. -/
def IsDistribution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : TestDual E) :
    Prop :=
  ∃ (k : ℕ) (C : ℝ), ∀ φ : testFunctions, ‖u φ‖ ≤ C * cNorm k φ

end YangMillsGlobal

end
