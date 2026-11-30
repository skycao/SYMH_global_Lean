/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `IsStepEnergyTransfer_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Section11.IsTransfer
public import YangMillsGlobal.Frozen.Section11.Prepared
public import YangMillsGlobal.Frozen.Section11.Split
public import YangMillsGlobal.Frozen.Section5.IsLargeHiggs

/-! # IsStepEnergyTransfer -/

public section

open scoped NNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- The large Higgs and the actual and linear-noise transfer
rows of one expansion. -/
@[expose] def IsStepEnergyTransfer (S : YMHSetting n 𝔤 V) (ϰ t : ℝ)
    (d : Prepared S) (z : Split 𝔤 V) (U : TestDual Conn) (Z : TestDual V)
    (h : ℝ → Torus2 → V) (Hplus : TestDual V) (v vlin : TransferRows 𝔤 V) : Prop :=
  IsLargeHiggs S (rOf ϰ) t d.B d.C (fun x => S.ρ (d.g 0 x) (z.Hplus x)) h ∧
  IsRepresentedBy Hplus z.Hplus ∧
  IsTransfer S (kappaOf ϰ) t d.Bplus Hplus z.Aminus z.Hminus v ∧
  IsTransfer S (kappaOf ϰ) t d.Bplus Hplus U Z vlin

end YangMillsGlobal

end
