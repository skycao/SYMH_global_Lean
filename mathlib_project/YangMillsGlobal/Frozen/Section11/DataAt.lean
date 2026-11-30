/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `dataAt_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Section11.Prepared
public import YangMillsGlobal.Frozen.Section8.CutoffEnhancedAnsatz
public import YangMillsGlobal.Frozen.Section8.MakeEnhancedData

/-! # dataAt -/

public section

open scoped NNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Noise" => NoiseSpace 𝔤 V

/-- The enhanced data of one cutoff on the given slab. -/
@[expose] noncomputable def dataAt (S : YMHSetting n 𝔤 V) (ϰ T : ℝ) (χ ρ : ℝ → ℝ)
    (d : Prepared S) (w : ℝ → TestDual Noise) (m : ℕ) : EnhancedData 𝔤 V :=
  makeEnhancedData S d.B ϰ T (yKernel d.p' d.p) χ ρ m
    (cutoffEnhancedAnsatz S d.B T χ ρ d.q d.p w m)

end YangMillsGlobal

end
