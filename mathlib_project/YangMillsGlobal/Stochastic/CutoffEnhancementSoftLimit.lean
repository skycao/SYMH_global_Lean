/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffEnhancementDefs
public import YangMillsGlobal.Stochastic.CutoffEnhancementRealizations

import YangMillsGlobal.Stochastic.CutoffLinearLimit

/-! The closed negative Hölder limits of the exact cutoff fields. -/

public section

open MeasureTheory Set

namespace YangMillsGlobal.Proofs.CutoffEnhancement

variable {n : ℕ} {𝔤 V Ω : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace Ω]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

theorem ae_cutoffSoftLimit (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (_hχ : χ ∈ dyadicCutoffClass) (_hT₀ : T₀ ≤ 1 / 128)
    (_hκ : 0 < kappaOf ϰ) (_hκ₁ : kappaOf ϰ < 1)
    (_hI : I.Admissible C₀ ϰ T₀) :
    ∀ᵐ ω ∂I.P, SoftLimit I ϰ ω := by
  obtain ⟨hProb, hW, ⟨hT, hTT₀⟩, hρ, hB, _, hq, _, hp⟩ := _hI
  let : IsProbabilityMeasure I.P := hProb
  have hLimit := ae_cutoffLinearSum_closed_negHolderLimit S hW _hκ _hκ₁ hT
    (hTT₀.trans _hT₀) hB hq hp _hχ hρ
  filter_upwards [hLimit] with ω hω
  obtain ⟨A, H, ALim, HLim, hInitial, hRep, hA, _, hH, _, hAConv, hHConv⟩ := hω
  refine ⟨A, H, ALim, HLim, ?_, hA, hH, hAConv, hHConv⟩
  intro m t ht
  rcases ht.1.eq_or_lt with rfl | ht₀
  · have hL (x : Torus2) : I.L ω m 0 x = 0 := by
      simp [Inputs.L, cutoffLinearSum, linSum, cutoffLinearConn, cutoffLinearHiggs,
        cutoffLinearBlock, pathwiseResponse]
    rw [(hInitial m).2.1, (hInitial m).2.2.2]
    constructor <;> intro φ <;> simp [hL]
  · exact hRep m t ⟨ht₀, ht.2⟩

end YangMillsGlobal.Proofs.CutoffEnhancement

end
