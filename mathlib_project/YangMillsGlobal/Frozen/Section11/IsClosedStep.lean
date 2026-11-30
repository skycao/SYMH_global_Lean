/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `IsClosedStep_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Initial.InitialClass
public import YangMillsGlobal.Frozen.Main.IsSYMHLimitOn
public import YangMillsGlobal.Frozen.Section11.IsLinearLimit
public import YangMillsGlobal.Frozen.Section11.Prepared
public import YangMillsGlobal.Frozen.Section11.StepPath

/-! # IsClosedStep -/

public section

open Set

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Noise" => NoiseSpace 𝔤 V

/-- The closed-cylinder limit and its positive-time restart split. -/
@[expose] def IsClosedStep (S : YMHSetting n 𝔤 V) (ϰ T : ℝ) (χ ρ : ℝ → ℝ) (d : Prepared S)
    (w : ℝ → TestDual Noise) (u : StepPath S) : Prop :=
  InitialClass S (kappaOf ϰ) T d.A₀ d.H₀ ∧
  u.A 0 = d.A₀ ∧ u.H 0 = d.H₀ ∧
  IsContNegHolderOn (-kappaOf ϰ) (Icc 0 T) u.A ∧
  IsContNegHolderOn (-kappaOf ϰ) (Icc 0 T) u.H ∧
  IsSYMHLimitOn S (kappaOf ϰ) ρ T d.A₀ d.H₀ w u.A u.H ∧
  IsLinearLimit ϰ T χ ρ d.q d.p w u.U u.Z ∧
  ∀ t ∈ Ioc 0 T,
    (u.state t).Aplus = d.B t + d.C t ∧ (u.state t).Hplus = d.H t ∧
    IsRepresentedBy (u.A t - (u.state t).Aminus) (u.state t).Aplus ∧
    IsRepresentedBy (u.H t - (u.state t).Hminus) (u.state t).Hplus

end YangMillsGlobal

end
