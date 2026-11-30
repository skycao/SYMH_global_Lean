/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- Frozen definition anchor `ModifiedPublicRun_G_v1`.
-- See frozen-anchors.json. Do not edit.

public import YangMillsGlobal.Frozen.Section11.ModifiedPublicRun

/-! # G -/

public section

open MeasureTheory

open scoped NNReal

namespace YangMillsGlobal.ModifiedPublicRun

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  (R : ModifiedPublicRun S ϰ a ε δ γ₀ 𝓕)

/-- TeX L14169–14258, L15298–15344. Discrete filtration `G_m = F_{t_m}`. -/
@[expose] protected def G : Filtration ℕ mΩ where
  seq m := (R.stop m).measurableSpace
  mono' _ _ h := (R.stop _).measurableSpace_mono (R.stop _) (R.mono h)
  le' m := (R.stop m).measurableSpace_le

end YangMillsGlobal.ModifiedPublicRun

end
