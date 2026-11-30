/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffEnhancementDefs

import YangMillsGlobal.Stochastic.CutoffDerivativeEntriesTwo
import YangMillsGlobal.Stochastic.CutoffEnhancedDataTail
import YangMillsGlobal.Stochastic.CutoffQuadraticFieldsAssembly

/-! # Size tail and Cauchy limit for cutoff enhanced data -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

universe u

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (#106). Job 15 gives the cutoff enhanced-data size tail and Cauchy limit. -/
theorem cutoffEnhancedData_size_tail_and_cauchy (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (_hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128), ∃ c > (0 : ℝ),
        ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω),
          I.Admissible C₀ ϰ T₀ →
          let U := fun ω => ⨆ m, enhancedDataSize S I.B ϰ I.T (I.D ϰ ω m)
          AEMeasurable U I.P ∧
          (∀ R ≥ (1 : ℝ),
            I.P {ω | ENNReal.ofReal (I.T ^ (-lambda1Of ϰ / 2) * R) ≤ U ω} ≤
              ENNReal.ofReal (c⁻¹ * Real.exp (-c * R ^ 2))) ∧
          (∀ᵐ ω ∂I.P, Tendsto (fun mm : ℕ × ℕ =>
            enhancedDataDistance S I.B ϰ I.T (I.D ϰ ω mm.1) (I.D ϰ ω mm.2)) atTop (𝓝 0)) :=
  cutoffEnhancedData_size_tail_and_cauchy_of_components S _hχ
    (cutoffQuadraticSolNorms_control S _hχ) (cutoffDerivativeEntries_control S _hχ)

end YangMillsGlobal.Proofs.CutoffEnhancement

end
