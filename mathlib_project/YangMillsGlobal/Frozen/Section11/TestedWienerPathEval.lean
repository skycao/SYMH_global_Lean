/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `testedWienerPath_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Analysis.TestDual

/-! # testedWienerPath -/

public section

open scoped NNReal

namespace YangMillsGlobal

variable {Ω Y : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The full collection of scalar evaluations of cylindrical noise, equipped with the product
σ-algebra. -/
@[expose] noncomputable def testedWienerPath (W : Ω → ℝ → TestDual Y)
    (ω : Ω) (i : ℝ≥0 × testFunctions × Y) : ℝ :=
  inner ℝ (W ω i.1 i.2.1) i.2.2

end YangMillsGlobal

end
