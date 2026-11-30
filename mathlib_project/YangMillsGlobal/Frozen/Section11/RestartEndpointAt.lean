/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `RestartEndpointAt_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Section11.EndpointIndices
public import YangMillsGlobal.Frozen.Section11.ExpectationOneStepAtCandidate

/-! # RestartEndpointAt -/

public section

open MeasureTheory
open scoped NNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Noise" => NoiseSpace 𝔤 V

/-- The next-state identification for the ordinary restart (`defn:time_steps`, L13671–13678). -/
@[expose] def RestartEndpointAt {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ} (γ₁ : ℝ)
    (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Noise)
    (M : RestartMaps S ϰ a ε δ γ₀) : Prop :=
  4 < γ₁ →
  ∀ (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime 𝓕 σ),
    (∀ᵐ x ∂P, σ x ≠ ⊤) →
    ∀ b : Ω → RestartState S ϰ a ε δ γ₀, Measurable[hσ.measurableSpace] b →
    ∃ hπ : IsStoppingTime 𝓕 (restartEnd M W σ b),
      Measurable[hπ.measurableSpace] (fun x => M.next (restartInput W σ b x)) ∧
      (∀ᵐ x ∂P,
        let i := restartInput W σ b x
        (M.next i).val.1 = (M.path i).state (M.duration i) ∧
          IsLeast (endpointIndices S ϰ a ε δ γ₀ γ₁ (M.next i).val.1) (M.next i).val.2)

end YangMillsGlobal

end
