/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- Frozen definition anchor `modifiedRunStepData_v1`.
-- See frozen-anchors.json. Do not edit.

public import YangMillsGlobal.Frozen.Section11.ModifiedPublicRunInput
public import YangMillsGlobal.Frozen.Section11.ModifiedPublicRunTauNN
public import YangMillsGlobal.Frozen.Section11.ModifiedPublicRunCapNN
public import YangMillsGlobal.Frozen.Section11.WindowData
public import YangMillsGlobal.Frozen.Section11.ModifiedSplitAt
public import YangMillsGlobal.Frozen.Section11.CertifiedAt
public import YangMillsGlobal.Frozen.Section11.OrdinaryLifetime
public import YangMillsGlobal.Frozen.Section11.IsClosedStep
public import YangMillsGlobal.Frozen.Section11.EndpointIndices
public import YangMillsGlobal.Frozen.Noise.ShiftNoise

/-! # modifiedRunStepData -/

public section

open MeasureTheory

open Set
open scoped NNReal

namespace YangMillsGlobal

open Modified

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}
  {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- TeX L14146–14258. The ordinary and modified laws at one actual stopped input. -/
@[expose] def modifiedRunStepData (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients) (χ ρ : ℝ → ℝ)
    {𝓕 : Filtration ℝ≥0 mΩ} (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V))
    (R : ModifiedPublicRun S ϰ a ε δ γ₀ 𝓕) (m : ℕ) (x : Ω) : Prop :=
  let i := R.runInput W m x
  let τ := R.tauNN D W (m+1) x
  let T := R.TNN (m+1) x
  let d := D.base.plan i.1
  let w := shiftNoise W (R.t m) x
  let u := D.base.path i
  0 < τ ∧ τ ≤ T ∧ τ = ordinaryLifetime S ϰ T χ ρ d (D.base.continuation i.1) w ∧
  certifiedAt S ϰ T τ χ ρ d (D.base.continuation i.1) w ∧ IsClosedStep S ϰ τ χ ρ d w u ∧
  WindowData D k χ ρ i w ∧ EqOn u.U (D.fullA i) (Icc 0 (τ : ℝ)) ∧
  EqOn u.Z (D.fullH i) (Icc 0 (τ : ℝ)) ∧ R.state (m+1) x = D.next i ∧
  (D.next i).val.1 = modifiedSplitAt D k i τ ∧
  IsLeast (endpointIndices S ϰ a ε δ γ₀ k.γ₁ (D.next i).val.1) (D.next i).val.2 ∧
  (0 < plannedHalf D k i.1 → τ = T →
    D.fullA i T = torusContinuousTestDual (D.transfer i) +
      windowConn D k i ((T : ℝ) - plannedHalf D k i.1))

end YangMillsGlobal

end
