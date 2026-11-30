/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `isRepresentedBy_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import YangMillsGlobal.Frozen.Analysis.TestDual
public import YangMillsGlobal.Frozen.Analysis.TestFunctions
public import YangMillsGlobal.Frozen.Setting.Torus2

/-!
# Distributions given by functions (frozen)

Source: `Yang-Mills_Global.tex` L3413–3415 (`def:Holder-space`; C^∞_x ⊂ distributions).
Approval: `formalization/RULINGS.md#A-004`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

/-- `u` is the distribution given by integration against `f`: u(φ) = ∫_{𝕋²} φ f dx. Used with
continuous (in practice smooth) `f`; for non-integrable `f` the integral has the junk value 0. -/
def IsRepresentedBy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : TestDual E)
    (f : Torus2 → E) : Prop :=
  ∀ φ : testFunctions, u φ = ∫ x, (φ : Torus2 → ℝ) x • f x

end YangMillsGlobal

end
