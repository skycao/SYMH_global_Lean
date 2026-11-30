/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `IsTransfer_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagationCurv
public import YangMillsGlobal.Frozen.Section11.TransferRows
public import YangMillsGlobal.Frozen.Section5.HiggsAct

/-! # IsTransfer -/

public section

open scoped NNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- The heat propagation equations for the three transfer rows.
-/
@[expose] def IsTransfer (S : YMHSetting n 𝔤 V) (κ T : ℝ)
    (Bplus : ℝ → Torus2 → Conn) (Hplus : TestDual V)
    (Aminus : TestDual Conn) (Hminus : TestDual V) (v : TransferRows 𝔤 V) : Prop :=
  IsCovHeatPropagationCurv S S.bracket κ T Bplus Aminus v.a ∧
  IsCovHeatPropagation (higgsAct S) κ T Bplus Hplus v.hplus ∧
  IsCovHeatPropagation (higgsAct S) κ T Bplus Hminus v.hminus

end YangMillsGlobal

end
