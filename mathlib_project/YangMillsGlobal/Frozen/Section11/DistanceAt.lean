/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `distanceAt_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Section11.DataAt
public import YangMillsGlobal.Frozen.Section8.EnhancedDataDistance

/-! # distanceAt -/

public section

open scoped ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Noise" => NoiseSpace 𝔤 V

/-- The distance between two cutoff enhancements on the given slab. -/
@[expose] noncomputable def distanceAt (S : YMHSetting n 𝔤 V) (ϰ T : ℝ) (χ ρ : ℝ → ℝ)
    (d : Prepared S) (w : ℝ → TestDual Noise) (mm : ℕ × ℕ) : ℝ≥0∞ :=
  enhancedDataDistance S d.B ϰ T
    (dataAt S ϰ T χ ρ d w mm.1) (dataAt S ϰ T χ ρ d w mm.2)

end YangMillsGlobal

end
