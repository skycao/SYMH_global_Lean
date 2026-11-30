/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- Frozen definition anchor `ModifiedPublicRun_runInput_v1`.
-- See frozen-anchors.json. Do not edit.

public import YangMillsGlobal.Frozen.Section11.ModifiedPublicRunT
public import YangMillsGlobal.Frozen.Section11.ModifiedInput
public import YangMillsGlobal.Frozen.Section11.RestartInput

/-! # runInput -/

public section

open MeasureTheory

open scoped NNReal

namespace YangMillsGlobal.ModifiedPublicRun

open Modified

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  (R : ModifiedPublicRun S ϰ a ε δ γ₀ 𝓕)

/-- TeX L14224–14240. Slab input at `t_m`, for the slab ending at `t_{m+1}`. -/
@[expose] protected noncomputable def runInput (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)) (m : ℕ) :
    Ω → Input S ϰ a ε δ γ₀ :=
  restartInput W (R.t m) (R.state m)

end YangMillsGlobal.ModifiedPublicRun

end
