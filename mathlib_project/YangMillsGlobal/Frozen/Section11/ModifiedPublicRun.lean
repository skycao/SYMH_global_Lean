module

-- Frozen definition anchor `ModifiedPublicRun_v1`.
-- See frozen-anchors.json. Do not edit.

public import YangMillsGlobal.Frozen.Section11.RestartState
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # ModifiedPublicRun -/

public section

open MeasureTheory
open scoped NNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : Type*} [mΩ : MeasurableSpace Ω]

@[expose] section

/-- Clock, stopped admissible state, and stopping laws of the modified scheme
(`defn:time_steps_mod`, L14169–14258). -/
structure ModifiedPublicRun (S : YMHSetting n 𝔤 V) (ϰ a ε δ γ₀ : ℝ)
    (𝓕 : Filtration ℝ≥0 mΩ) where
  clock : ℕ → Ω → WithTop ℝ≥0
  state : ℕ → Ω → RestartState S ϰ a ε δ γ₀
  stop : ∀ m, IsStoppingTime 𝓕 (clock m)
  mono : Monotone clock

end

end YangMillsGlobal

end
