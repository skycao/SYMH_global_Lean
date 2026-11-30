/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- Frozen definition anchor `ModifiedPublicRun_tau_v1`.
-- See frozen-anchors.json. Do not edit.

public import YangMillsGlobal.Frozen.Section11.ModifiedPublicRunTauNN

/-! # tau -/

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

/-- TeX L14232–14240, L15298–15344. Real duration `τ_j`. -/
@[expose] protected noncomputable def tau (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V))
    (j : ℕ) (x : Ω) : ℝ :=
  R.tauNN D W j x

end YangMillsGlobal.ModifiedPublicRun

end
