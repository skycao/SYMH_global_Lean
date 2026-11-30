/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `testDual_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import YangMillsGlobal.Frozen.Analysis.TestFunctions

/-!
# Linear functionals on test functions (frozen)

Source: `Yang-Mills_Global.tex` L3413–3415 (`def:Holder-space`; distributions).
Approval: `formalization/RULINGS.md#A-004`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

/-- E-valued linear functionals on test functions. Distributions are those of finite order
(`IsDistribution`); every element of the Hölder spaces below is one. -/
abbrev TestDual (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Type _ :=
  testFunctions →ₗ[ℝ] E

end YangMillsGlobal

end
