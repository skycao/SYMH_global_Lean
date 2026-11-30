/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- Frozen definition anchor `ModifiedPublicRun_tauNN_v1`.
-- See frozen-anchors.json. Do not edit.

public import YangMillsGlobal.Frozen.Section11.ModifiedPublicRunInput
public import YangMillsGlobal.Frozen.Section11.ModifiedData

/-! # tauNN -/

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
  (D : ModifiedData S ϰ a ε δ γ₀)

/-- TeX L14232–14240. Actual duration `τ_j` in nonnegative reals. -/
@[expose] protected noncomputable def tauNN (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)) : ℕ → Ω → ℝ≥0
  | 0 => fun _ => 0
  | m+1 => D.base.duration ∘ R.runInput W m

end YangMillsGlobal.ModifiedPublicRun

end
