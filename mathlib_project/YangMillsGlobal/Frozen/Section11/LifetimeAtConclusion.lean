/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `LifetimeAtConclusion_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.Process.Stopping
public import YangMillsGlobal.Frozen.Noise.ShiftNoise
public import YangMillsGlobal.Frozen.Section11.OrdinaryLifetime
public import YangMillsGlobal.Frozen.Section11.StateCap

/-! # LifetimeAtConclusion -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

/-- C3 conclusion at one stopped state with the indicated preparation. The stopped
σ-algebra lies in the ambient one and the restricted measure is σ-finite (R-056). -/
@[expose] def LifetimeAtConclusion {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ} (χ ρ : ℝ → ℝ) (c : ℝ)
    (P : Measure Ω) {𝓕 : Filtration ℝ≥0 mΩ} (W : Ω → ℝ → TestDual Noise)
    (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime 𝓕 σ)
    (b : Ω → RestartState S ϰ a ε δ γ₀)
    (d : Ω → Prepared S) (Bext : Ω → ℝ → Torus2 → Conn) : Prop :=
  let T := stateCap S ϰ a ε δ γ₀ ∘ b
  let τ := fun x => ordinaryLifetime S ϰ (T x) χ ρ (d x) (Bext x) (shiftNoise W σ x)
  (∃ hm : hσ.measurableSpace ≤ mΩ, SigmaFinite (P.trim hm)) ∧
  Measurable[hσ.measurableSpace] T ∧
  IsStoppingTime 𝓕 (fun x => σ x + (τ x : WithTop ℝ≥0)) ∧
  (∀ᵐ x ∂P, 0 < τ x ∧ τ x ≤ T x ∧
    certifiedAt S ϰ (T x) (τ x) χ ρ (d x) (Bext x) (shiftNoise W σ x)) ∧
  ∀ K : Ω → ℝ, Measurable[hσ.measurableSpace, borel ℝ] K →
    (∀ᵐ x ∂P, (T x : ℝ)⁻¹ ≤ K x) →
    condLExp hσ.measurableSpace P
        ({x | τ x < Real.toNNReal (K x)⁻¹}.indicator (1 : Ω → ℝ≥0∞)) ≤ᵐ[P]
      fun x => ENNReal.ofReal (c⁻¹ * Real.exp (-c * (K x) ^ lambda1Of ϰ))

end YangMillsGlobal

end
