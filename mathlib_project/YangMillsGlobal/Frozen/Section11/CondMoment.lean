/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- Frozen definition anchor `condMoment_v1`.
-- See frozen-anchors.json. Do not edit.

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # condMoment -/

public section

open MeasureTheory
open scoped ENNReal

namespace YangMillsGlobal

/-- Internal (#98; TeX L14335–14362). Conditional moment of a real function. -/
@[expose] noncomputable def condMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : MeasurableSpace Ω) (p : ℝ) (f : Ω → ℝ) : Ω → ℝ≥0∞ :=
  condLExp G P (fun x => ENNReal.ofReal (f x) ^ p)

end YangMillsGlobal

end
