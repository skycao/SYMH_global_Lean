/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `IsCapPreparation_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Section11.IsPrepared

/-! # IsCapPreparation -/

public section

open Set
open scoped NNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- The pointwise cap geometry of the preparation named in the
lifetime definition. -/
@[expose] def IsCapPreparation (S : YMHSetting n 𝔤 V) (C₀ ϰ : ℝ) (cap : ℝ≥0)
    (z : Split 𝔤 V) (d : Prepared S) (Bext : ℝ → Torus2 → Conn) : Prop :=
  IsPrepared S ϰ cap z d ∧ EqOn Bext d.B (Ioc 0 (cap : ℝ)) ∧
  IsInitialClassFlow S (kappaOf ϰ) (2 * (cap : ℝ)) d.A₀ Bext ∧
  lossFactor S C₀ ϰ cap d.B ≤ ENNReal.ofReal ((cap : ℝ) ^ (-deltaLossOf ϰ))

end YangMillsGlobal

end
