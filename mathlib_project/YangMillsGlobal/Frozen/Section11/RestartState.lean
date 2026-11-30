/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `RestartState_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Section11.IsLAdmissible

/-! # RestartState -/

public section

open MeasureTheory

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- Admissible split and its positive integer index. -/
@[expose] def RestartState (S : YMHSetting n 𝔤 V) (ϰ a ε δ γ₀ : ℝ) :=
  {b : Split 𝔤 V × ℕ // IsLAdmissible S ϰ a ε δ γ₀ b.2 b.1}

/-- The measurable space induced by the index and split
evaluations. -/
@[expose] instance instMeasurableSpaceRestartState (S : YMHSetting n 𝔤 V)
    (ϰ a ε δ γ₀ : ℝ) : MeasurableSpace (RestartState S ϰ a ε δ γ₀) :=
  letI : MeasurableSpace Conn := borel Conn
  letI : MeasurableSpace V := borel V
  MeasurableSpace.comap
    (fun b : RestartState S ϰ a ε δ γ₀ =>
      (b.val.2, b.val.1.Aplus, b.val.1.Hplus,
        (fun φ : testFunctions => b.val.1.Aminus φ),
        (fun φ : testFunctions => b.val.1.Hminus φ))) inferInstance

end YangMillsGlobal

end
