/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffEnhancementDefs

import YangMillsGlobal.Stochastic.CutoffEnhancedDataEvent
import YangMillsGlobal.Stochastic.CutoffEnhancedDataTailTwo

/-! # Measurable events for cutoff enhanced data -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

universe u

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (#106). Job 16 gives the measurable events for the cutoff enhanced data. -/
theorem exists_cutoffEnhancedData_event (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (_hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128), ∃ c > (0 : ℝ),
        ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω),
          I.Admissible C₀ ϰ T₀ →
          let U := fun ω => ⨆ m, enhancedDataSize S I.B ϰ I.T (I.D ϰ ω m)
          ∃ E₀ E : Set Ω,
            MeasurableSet E₀ ∧ I.P E₀ = 1 ∧
            MeasurableSet E ∧ E ⊆ E₀ ∧
            ENNReal.ofReal (1 - c⁻¹ * Real.exp (-c * I.T ^ (-c))) ≤ I.P E ∧
            (∀ ω ∈ E₀, U ω < ⊤ ∧ I.LinearFacts ϰ ω ∧ SoftLimit I ϰ ω ∧
              Tendsto (fun mm : ℕ × ℕ =>
                enhancedDataDistance S I.B ϰ I.T (I.D ϰ ω mm.1) (I.D ϰ ω mm.2))
                atTop (𝓝 0)) ∧
            (∀ ω ∈ E, U ω ≤ ENNReal.ofReal (I.T ^ (-lambda1Of ϰ))) :=
  exists_cutoffEnhancedData_event_of_tail S _hχ (cutoffEnhancedData_size_tail_and_cauchy S _hχ)

end YangMillsGlobal.Proofs.CutoffEnhancement

end
