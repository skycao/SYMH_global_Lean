/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- Frozen definition anchor `modifiedRunData_v1`.
-- See frozen-anchors.json. Do not edit.

public import YangMillsGlobal.Frozen.Section11.ModifiedRunStepData
public import YangMillsGlobal.Frozen.Section11.ModifiedPublicRunHistory
public import YangMillsGlobal.Frozen.Section11.ModifiedPublicRunMidpoint
public import YangMillsGlobal.Frozen.Section11.ModifiedPublicRunActualDecrease
public import YangMillsGlobal.Frozen.Section11.ModifiedPublicRunPlannedDecrease

/-! # modifiedRunData -/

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

/-- TeX L14146–14258. The actual chain, with `m+1` the source index of the slab
out of `t_m`. Its almost-sure step laws come from the common Wiener events. -/
@[expose] def modifiedRunData (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients) (χ ρ : ℝ → ℝ)
    (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V))
    (b₀ : Ω → RestartState S ϰ a ε δ γ₀) (R : ModifiedPublicRun S ϰ a ε δ γ₀ 𝓕) : Prop :=
  R.t 0 = (fun _ => 0) ∧ R.state 0 = b₀ ∧
  (∀ m x, R.t (m+1) x = R.t m x + (R.tauNN D W (m+1) x : WithTop ℝ≥0)) ∧
  (∀ m : ℕ, Measurable[R.G m] (R.state m) ∧ Measurable[R.G m] (R.TNN (m+1)) ∧
    Measurable[R.G m] (plannedHalf D k ∘ R.state m) ∧
    Measurable[R.G (m+1)] (R.tauNN D W (m+1)) ∧ IsStoppingTime 𝓕 (R.midpoint D k W m) ∧
    Measurable[R.G m, borel ℝ] (R.decPlanned D k (m+1)) ∧
    Measurable[R.G (m+1), borel ℝ] (R.decActual D k W (m+1))) ∧
  ∀ m, ∀ᵐ x ∂P, modifiedRunStepData D k χ ρ W R m x

end YangMillsGlobal

end
