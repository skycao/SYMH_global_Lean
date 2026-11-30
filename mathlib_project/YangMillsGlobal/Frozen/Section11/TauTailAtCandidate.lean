/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `tauTailAt_candidate_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Noise.IsCylindricalWiener
public import YangMillsGlobal.Frozen.Section11.IsCapPreparation
public import YangMillsGlobal.Frozen.Section11.LifetimeAtConclusion
public import YangMillsGlobal.Frozen.Section11.MeasurablePreparation

/-! # tauTailAt_candidate -/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

/-- C3 (`defn:tau_L`, `le:tau_tail_bound`, L13451–13492). The lifetime and its conditional
strict lower tail for every prepared family. -/
@[expose] def tauTailAt_candidate (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ χ ∈ dyadicCutoffClass, ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2,
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ ε ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)), ∃ δ₀ > (0 : ℝ), ∃ c > (0 : ℝ),
    ∀ δ ∈ Ioc 0 δ₀, ∀ ρ ∈ mollifierClass,
    ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous]
      (W : Ω → ℝ → TestDual Noise), IsCylindricalWiener 𝓕 P W →
      (∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N) →
      ∀ (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime 𝓕 σ),
        (∀ᵐ x ∂P, σ x ≠ ⊤) →
        ∀ b : Ω → RestartState S ϰ a ε δ γ₀, Measurable[hσ.measurableSpace] b →
        let T := stateCap S ϰ a ε δ γ₀ ∘ b
        ∀ (d : Ω → Prepared S) (Bext : Ω → ℝ → Torus2 → Conn),
          (∀ x, IsCapPreparation S C₀ ϰ (T x) (b x).val.1 (d x) (Bext x)) →
          (letI : MeasurableSpace Ω := hσ.measurableSpace
           MeasurablePreparation S d Bext) →
          LifetimeAtConclusion χ ρ c P W σ hσ b d Bext

end YangMillsGlobal

end
