/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `ordinaryRestartAt_candidates_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Noise.IsCylindricalWiener
public import YangMillsGlobal.Frozen.Section11.LifetimeAtConclusion
public import YangMillsGlobal.Frozen.Section11.MeasurablePreparation
public import YangMillsGlobal.Frozen.Section11.OrdinaryStepEstimatesAtCandidate
public import YangMillsGlobal.Frozen.Section11.RemainderAtCandidate
public import YangMillsGlobal.Frozen.Section11.RestartEndpointAt
public import YangMillsGlobal.Frozen.Section11.RestartMapsIsCausal
public import YangMillsGlobal.Frozen.Section11.RestartMapsIsPathMeasurable

/-! # ordinaryRestartAt_candidates -/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Noise" => NoiseSpace 𝔤 V

/-- Source-facing packet (L13451–13965). The selected C3 clause and C4, C6 and C7 share all
restart data. -/
@[expose] def ordinaryRestartAt_candidates (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ χ ∈ dyadicCutoffClass, ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2,
    ∀ᶠ γ₁ : ℝ in 𝓝[>] 4, 4 < γ₁ ∧
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ ε ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)), ∃ c > (0 : ℝ),
    ∃ c₄ > (0 : ℝ), ∃ cᵣ > (0 : ℝ), ∃ Kmid > (0 : ℝ), ∃ C > (0 : ℝ), ∃ δ₀ > (0 : ℝ),
    ∃ Krem : ℝ → ℝ, (∀ β, 0 < Krem β) ∧
    ∃ Cchange : ℝ → ℝ, (∀ K > (0 : ℝ), 0 < Cchange K) ∧
    ∀ δ ∈ Ioc 0 δ₀, ∀ ρ ∈ mollifierClass,
    ∃ M : RestartMaps S ϰ a ε δ γ₀,
      (∀ b, IsCapPreparation S C₀ ϰ (stateCap S ϰ a ε δ γ₀ b)
        b.val.1 (M.plan b) (M.continuation b)) ∧
      MeasurablePreparation S M.plan M.continuation ∧
      M.IsCausal ∧ M.IsPathMeasurable ∧
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous] (W : Ω → ℝ → TestDual Noise),
        IsCylindricalWiener 𝓕 P W → (∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N) →
        (∀ (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime 𝓕 σ),
          (∀ᵐ x ∂P, σ x ≠ ⊤) →
          ∀ b : Ω → RestartState S ϰ a ε δ γ₀, Measurable[hσ.measurableSpace] b →
          LifetimeAtConclusion χ ρ c P W σ hσ b (M.plan ∘ b) (M.continuation ∘ b)) ∧
        RestartEndpointAt γ₁ P 𝓕 W M ∧
        remainderAt_candidate χ ρ Krem P 𝓕 W M ∧
        ordinaryStepEstimatesAt_candidate C₀ γ₁ c₄ cᵣ Kmid C P 𝓕 W M ∧
        ∀ K > (0 : ℝ), expectationOneStepAt_candidate γ₁ K (Cchange K) P 𝓕 W M

end YangMillsGlobal

end
