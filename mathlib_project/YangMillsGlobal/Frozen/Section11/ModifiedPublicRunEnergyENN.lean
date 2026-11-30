/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- Frozen definition anchor `ModifiedPublicRun_XENN_v1`.
-- See frozen-anchors.json. Do not edit.

public import YangMillsGlobal.Frozen.Section11.ModifiedPublicRun
public import YangMillsGlobal.Frozen.Section11.ModifiedCoefficients
public import YangMillsGlobal.Frozen.SmoothData.CovEnergy
public import YangMillsGlobal.Frozen.Params.ROf
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # XENN -/

public section

open MeasureTheory

open scoped NNReal ENNReal

namespace YangMillsGlobal.ModifiedPublicRun

open Modified

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  (R : ModifiedPublicRun S ϰ a ε δ γ₀ 𝓕)
  (k : Coefficients)

/-- TeX L14250–14255, L14886–14950. Actual energy in extended reals. -/
@[expose] protected noncomputable def XENN (m : ℕ) (x : Ω) : ℝ≥0∞ :=
  let z := (R.state m x).val.1
  covEnergy S (rOf ϰ) k.γ₁ 3 z.Aplus z.Hplus

end YangMillsGlobal.ModifiedPublicRun

end
