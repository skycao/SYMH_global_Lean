/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `remainderAt_candidate_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Process.Stopping
public import YangMillsGlobal.Frozen.Section11.IsClosedStep
public import YangMillsGlobal.Frozen.Section11.OrdinaryLifetime
public import YangMillsGlobal.Frozen.Section11.RemainderBounds
public import YangMillsGlobal.Frozen.Section11.RestartInput
public import YangMillsGlobal.Frozen.Section11.RestartMaps
public import YangMillsGlobal.Frozen.Section11.StateCap

/-! # remainderAt_candidate -/

public section

open MeasureTheory
open scoped NNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Noise" => NoiseSpace 𝔤 V

/-- C4 (`defn:one_step_iteration_scheme`, `pr:remainder_estimate`, L13496–13541). The chosen
maps use the ordinary closed slab and give one common remainder version. -/
@[expose] def remainderAt_candidate {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ} (χ ρ : ℝ → ℝ) (Krem : ℝ → ℝ)
    (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Noise)
    (M : RestartMaps S ϰ a ε δ γ₀) : Prop :=
  ∀ (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime 𝓕 σ),
    (∀ᵐ x ∂P, σ x ≠ ⊤) →
    ∀ b : Ω → RestartState S ϰ a ε δ γ₀, Measurable[hσ.measurableSpace] b →
    ∀ᵐ x ∂P,
      let i := restartInput W σ b x
      let T := stateCap S ϰ a ε δ γ₀ (b x)
      let d := M.plan (b x)
      let Bext := M.continuation (b x)
      let w := shiftNoise W σ x
      let τ := M.duration i
      let u := M.path i
      0 < τ ∧ τ ≤ T ∧ τ = ordinaryLifetime S ϰ T χ ρ d Bext w ∧
      certifiedAt S ϰ T τ χ ρ d Bext w ∧ IsClosedStep S ϰ τ χ ρ d w u ∧
      ∀ β, 2 * deltaLossOf ϰ ≤ β → β < 1 - lambdaOf ϰ →
        RemainderBounds S ϰ ε δ γ₀ (Krem β) τ β u

end YangMillsGlobal

end
