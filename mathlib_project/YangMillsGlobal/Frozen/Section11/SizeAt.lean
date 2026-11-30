/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `sizeAt_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Section11.DataAt
public import YangMillsGlobal.Frozen.Section8.EnhancedDataSize

/-! # sizeAt -/

public section

open scoped ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Noise" => NoiseSpace 𝔤 V

/-- The supremum of the sizes of the cutoff enhancements. -/
@[expose] noncomputable def sizeAt (S : YMHSetting n 𝔤 V) (ϰ T : ℝ) (χ ρ : ℝ → ℝ)
    (d : Prepared S) (w : ℝ → TestDual Noise) : ℝ≥0∞ :=
  ⨆ m, enhancedDataSize S d.B ϰ T (dataAt S ϰ T χ ρ d w m)

end YangMillsGlobal

end
