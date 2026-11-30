/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Section11.ModifiedIterationUniformBoundsStatement

import YangMillsGlobal.Frozen.Section11.ModifiedIterationConsumerEstimates

/-! # Proof of `modifiedIterationUniformBounds` -/

public section

open MeasureTheory
open scoped NNReal

namespace YangMillsGlobal.Proofs.Section11

open Modified

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (#98; TeX L14169–14258 and L14299–14310). Map the bound witness and
weaken the conclusion on each lawful run for the same selected maps. -/
theorem modifiedIterationStatement_mono (S : YMHSetting n 𝔤 V) {B B' : Type*}
    {Q Q' : _} (f : B → B')
    (hf : ∀ C₀ b L₀ z {ϰ a ε δ γ₀ : ℝ} {Ω : Type uLaw} [mΩ : MeasurableSpace Ω]
      (𝓕 : Filtration ℝ≥0 mΩ) (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients)
      (R : ModifiedPublicRun S ϰ a ε δ γ₀ 𝓕) (P : Measure Ω) (W : Ω → ℝ →
        TestDual (NoiseSpace 𝔤 V)),
      Q C₀ b L₀ z 𝓕 D k R P W → Q' C₀ (f b) L₀ z 𝓕 D k R P W)
    (h : modifiedIterationStatement.{uLaw} S B Q) : modifiedIterationStatement.{uLaw} S B' Q' := by
  intro χ hχ
  filter_upwards [h χ hχ] with C₀ h
  filter_upwards [h] with γ₀ h
  filter_upwards [h] with γ₁ h
  filter_upwards [h] with a h
  filter_upwards [h] with ϰ h
  obtain ⟨ε₀, hε₀, h⟩ := h
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε
  obtain ⟨k, hγ, h₄, hᵣ, hmid, hchange, Krough, hKr, δ₀, hδ₀, h⟩ := h ε hε
  refine ⟨k, hγ, h₄, hᵣ, hmid, hchange, Krough, hKr, δ₀, hδ₀, ?_⟩
  intro δ hδ
  obtain ⟨b, h⟩ := h δ hδ
  refine ⟨f b, ?_⟩
  intro ρ hρ
  obtain ⟨D, h⟩ := h ρ hρ
  refine ⟨D, ?_⟩
  intro Ω mΩ P hP 𝓕 h𝓕 W hW hnull L₀ z hz hA hH
  obtain ⟨b₀, heq, hExists, hAll⟩ := h P 𝓕 W hW hnull L₀ z hz hA hH
  exact ⟨b₀, heq, hExists, fun R hRun => hf C₀ b L₀ z 𝓕 D k R P W (hAll R hRun)⟩

/-- Uniform moments of the modified stopped scheme
(`prop:modified-iteration-uniform-bounds`, L14299–14310, L15305–15342), with
the ordinary coefficient bounds on the same preparation. -/
theorem modifiedIterationUniformBounds (S : YMHSetting n 𝔤 V) :
    modifiedIterationUniformBoundsStatement.{uLaw} S :=
  modifiedIterationStatement_mono S (fun b => (b.ordinaryStep, b.uniform))
    (fun _ _ _ _ {_ _ _ _ _ _} [_] _ _ _ _ _ _ hRows => ⟨hRows.1, hRows.2.1⟩)
    (YangMillsGlobal.modifiedIterationConsumerEstimates S)

end YangMillsGlobal.Proofs.Section11

end
