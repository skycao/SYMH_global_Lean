/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `certifiedAt_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Section11.ExplicitLocalEvent
public import YangMillsGlobal.Frozen.Section11.LinearConnTest
public import YangMillsGlobal.Frozen.Section11.LinearHiggsTest

/-! # certifiedAt -/

public section

open scoped NNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

/-- The local event and the fixed-reference linear smallness test. -/
@[expose] def certifiedAt (S : YMHSetting n 𝔤 V) (ϰ : ℝ) (cap T : ℝ≥0) (χ ρ : ℝ → ℝ)
    (d : Prepared S) (Bext : ℝ → Torus2 → Conn) (w : ℝ → TestDual Noise) : Prop :=
  explicitLocalEvent S ϰ T χ ρ d w ∧
    ∃ U Z, IsLinearLimit ϰ T χ ρ d.q d.p w U Z ∧
      max (linearConnTest S ϰ cap T Bext U) (linearHiggsTest S ϰ cap T Bext Z) ≤
        ENNReal.ofReal (((T : ℝ) ^ (-lambda1Of ϰ)) / 2)

end YangMillsGlobal

end
