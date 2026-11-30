/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- Frozen definition anchor `ModifiedPublicRun_midpoint_v1`.
-- See frozen-anchors.json. Do not edit.

public import YangMillsGlobal.Frozen.Section11.ModifiedPublicRunTauNN
public import YangMillsGlobal.Frozen.Section11.PlannedHalf

/-! # midpoint -/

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
  (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients)

/-- TeX L14227–14233. The actual intermediate stopping clock at `t_{m+1/2}`. -/
@[expose] protected noncomputable def midpoint (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)) (m : ℕ)
    (x : Ω) : WithTop ℝ≥0 :=
  R.t m x + (min (plannedHalf D k (R.state m x)) (R.tauNN D W (m+1) x) : ℝ≥0)

end YangMillsGlobal.ModifiedPublicRun

end
