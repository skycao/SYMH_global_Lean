/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `StepEnergyBounds_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Section11.EndpointIndices
public import YangMillsGlobal.Frozen.Section11.IsStepEnergyTransfer
public import YangMillsGlobal.Frozen.Section11.IterationTerms
public import YangMillsGlobal.Frozen.Section5.DeterministicDecrease

/-! # StepEnergyBounds -/

public section

open scoped NNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- C6 energy rows for every choice of transfer satisfying the
defining equations. -/
@[expose] def StepEnergyBounds (S : YMHSetting n 𝔤 V) (ϰ γ₁ c₄ cᵣ Kmid C t : ℝ)
    (d : Prepared S) (z zd : Split 𝔤 V) (U : TestDual Conn) (Z : TestDual V) : Prop :=
  4 < γ₁ →
  let E := fun u : Split 𝔤 V => covEnergy S (rOf ϰ) γ₁ 3 u.Aplus u.Hplus
  E z < ⊤ ∧ E zd < ⊤ ∧
  (∃ h Hplus v vlin, IsStepEnergyTransfer S ϰ t d z U Z h Hplus v vlin) ∧
  ∀ h Hplus v vlin, IsStepEnergyTransfer S ϰ t d z U Z h Hplus v vlin →
    let D := deterministicDecrease S (rOf ϰ) γ₁ c₄ cᵣ t d.Bplus (d.B + d.C) z.Hplus h
    let b := C * t ^ (-1 + kappaOf ϰ)
    let obj := iterationTerms S γ₁ Kmid t d.Bplus z.Hplus
    (E zd).toReal ≤ (E z).toReal - D / 2 + b + obj v ∧
    |obj v - obj vlin| ≤ D / 4 + b ∧
    (E zd).toReal ≤ (E z).toReal - D / 4 + 2 * b + obj vlin

end YangMillsGlobal

end
