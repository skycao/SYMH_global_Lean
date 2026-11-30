/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `expectationOneStepAt_candidate_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Process.Stopping
public import YangMillsGlobal.Frozen.Section11.AdjacentSlabsOf
public import YangMillsGlobal.Frozen.Section11.Agreement
public import YangMillsGlobal.Frozen.Section11.ForecastCap
public import YangMillsGlobal.Frozen.Section11.IsStepEnergyTransfer
public import YangMillsGlobal.Frozen.Section11.IterationTerms
public import YangMillsGlobal.Frozen.Section11.PlannedSplit
public import YangMillsGlobal.Frozen.Section11.SignedConditionalBound
public import YangMillsGlobal.Frozen.Section11.StateCap

/-! # expectationOneStepAt_candidate -/

public section

open MeasureTheory Set
open scoped NNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Noise" => NoiseSpace 𝔤 V

/-- C7 (`pr:expectation_one_step`, L13958–13965). The four actual terms restricted to
agreement, conditioned at the forecast base. -/
@[expose] def expectationOneStepAt_candidate {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ} (γ₁ K Cchange : ℝ)
    (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Noise)
    (M : RestartMaps S ϰ a ε δ γ₀) : Prop :=
  4 < γ₁ →
  ∀ (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime 𝓕 σ),
    (∀ᵐ x ∂P, σ x ≠ ⊤) →
    ∀ b : Ω → RestartState S ϰ a ε δ γ₀, Measurable[hσ.measurableSpace] b →
    let T := stateCap S ϰ a ε δ γ₀ ∘ b
    let zstar := fun x => plannedSplit (M.plan (b x)) (T x)
    let Lstar := fun x => forecastIndex S ϰ γ₁ (zstar x).Aplus (zstar x).Hplus
    let tstar := fun x => forecastCap S ϰ ε δ γ₀ γ₁ (zstar x).Aplus (zstar x).Hplus
    let p := adjacentSlabs W σ b M
    let G := agreement (fun x => M.duration (p x).first) T
      (fun x => M.duration (p x).second) tstar (fun x => (p x).second.1.val.2) Lstar
    MeasurableSet G ∧ (∀ᵐ x ∂P, 0 < tstar x) ∧
    ∃ X : Ω → ℝ, AEMeasurable X P ∧
      (∀ᵐ x ∂P,
        let j := p x
        let z := j.second.1.val.1
        let d := M.plan j.second.1
        let τ := M.duration j.first
        let t := M.duration j.second
        let u := M.path j.first
        let Row := IsStepEnergyTransfer S ϰ t d z (u.U τ) (u.Z τ)
        (∃ h Hplus v vlin, Row h Hplus v vlin) ∧
        ∀ h Hplus v vlin, Row h Hplus v vlin →
          X x = iterationTerms S γ₁ K t d.Bplus z.Hplus vlin) ∧
      SignedConditionalBound P hσ.measurableSpace (G.indicator X)
        (fun x => Cchange * (tstar x : ℝ)⁻¹)

end YangMillsGlobal

end
