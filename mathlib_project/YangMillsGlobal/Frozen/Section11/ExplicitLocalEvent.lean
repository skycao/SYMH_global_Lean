/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `explicitLocalEvent_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Section11.DistanceAt
public import YangMillsGlobal.Frozen.Section11.IsLinearLimit
public import YangMillsGlobal.Frozen.Section11.SizeAt

/-! # explicitLocalEvent -/

public section

open Filter
open scoped Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Noise" => NoiseSpace 𝔤 V

/-- The three pathwise tests of the local event. -/
@[expose] def explicitLocalEvent (S : YMHSetting n 𝔤 V) (ϰ T : ℝ) (χ ρ : ℝ → ℝ)
    (d : Prepared S) (w : ℝ → TestDual Noise) : Prop :=
  sizeAt S ϰ T χ ρ d w ≤ ENNReal.ofReal (T ^ (-lambda1Of ϰ)) ∧
  Tendsto (distanceAt S ϰ T χ ρ d w) atTop (𝓝 0) ∧
  ∃ U Z, IsLinearLimit ϰ T χ ρ d.q d.p w U Z

end YangMillsGlobal

end
