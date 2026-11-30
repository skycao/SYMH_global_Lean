/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- Frozen definition anchor `modifiedOrdinaryCoefficientRows_v1`.
-- See frozen-anchors.json. Do not edit.

public import YangMillsGlobal.Frozen.Section11.ModifiedData
public import YangMillsGlobal.Frozen.Section11.ModifiedCoefficients
public import YangMillsGlobal.Frozen.Section11.OrdinaryStepEstimatesAtCandidate
public import YangMillsGlobal.Frozen.Section11.ExpectationOneStepAtCandidate

/-! # modifiedOrdinaryCoefficientRows -/

public section

open MeasureTheory
open scoped NNReal

namespace YangMillsGlobal

open Modified

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}
  {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The same ordinary step-energy and signed mean rows on the selected base
(`e:shiggsdet_decrease`, L7269ff., `e:one_step_change`, L13958–13965,
and the trigger L14139–14146). The predicates are the frozen A-036 vocabulary.
The same `k.Cchange` is used in the trigger and the ordinary mean row. -/
@[expose] def modifiedOrdinaryCoefficientRows (C₀ Cstep : ℝ) (D : ModifiedData S ϰ a ε δ γ₀)
    (k : Coefficients) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ)
    (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)) : Prop :=
  0 < Cstep ∧
  ordinaryStepEstimatesAt_candidate C₀ k.γ₁ k.c₄ k.cᵣ k.Kmid Cstep P 𝓕 W D.base ∧
  expectationOneStepAt_candidate k.γ₁ k.Kmid k.Cchange P 𝓕 W D.base

end YangMillsGlobal

end
