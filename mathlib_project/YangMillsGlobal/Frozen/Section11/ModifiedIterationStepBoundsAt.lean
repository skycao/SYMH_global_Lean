/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- Frozen definition anchor `modifiedIterationStepBoundsAt_v1`.
-- See frozen-anchors.json. Do not edit.

public import YangMillsGlobal.Frozen.Section11.ModifiedPublicRunHistory
public import YangMillsGlobal.Frozen.Section11.ModifiedPublicRunTau
public import YangMillsGlobal.Frozen.Section11.ModifiedPublicRunCap
public import YangMillsGlobal.Frozen.Section11.ModifiedPublicRunEnergy
public import YangMillsGlobal.Frozen.Section11.ModifiedPublicRunLevel
public import YangMillsGlobal.Frozen.Section11.EndpointLinear
public import YangMillsGlobal.Frozen.Section11.CondMoment
public import YangMillsGlobal.Frozen.Params.Lambda1Of
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Section11.OrdinaryBasicBounds
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # modifiedIterationStepBoundsAt -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace YangMillsGlobal

open Modified

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}

/-- The #98 step estimates used in §11.4 (`lemma:time-step-cond-exp-bd`, L14335–14347;
`lemma:taumod-star-det-bound`, L14363–14370; `le:iteration_basic_bounds_mod`, L14449–14474;
`le:linear_mod_conditional_moments`, L14713–14719; `e:Lmod_expectation_bound`, L14990–14994).
The adjacent-slab row uses the frozen `OrdinaryBasicBounds` with the modified data. -/
@[expose] def modifiedIterationStepBoundsAt (D : ModifiedData S ϰ a ε δ γ₀)
    (k : Coefficients) (R : ModifiedPublicRun S ϰ a ε δ γ₀ 𝓕)
    (P : Measure Ω) (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V))
    (c Cbasic : ℝ) (Clinear Clevel : ℝ → ℝ) : Prop :=
  0 < c ∧ 0 < Cbasic ∧
  (∀ m x, (R.T (m + 1) x)⁻¹ ≤ 2 / ε * R.X k m x + δ⁻¹ + ε⁻¹ + R.L m x) ∧
  (∀ p ≥ 1, ∀ m,
    let ℓ := lambda1Of ϰ
    let Cp := p / (ℓ * c ^ (1 + p / ℓ)) * Real.Gamma (p / ℓ)
    Measurable (R.tauNN D W (m + 1)) ∧
    condLExp (R.G m) P (fun x => ENNReal.ofReal (R.tau D W (m + 1) x ^ (-p))) ≤ᵐ[P]
      fun x => ENNReal.ofReal (R.T (m + 1) x ^ (-p) + Cp)) ∧
  (∀ m, ∀ᵐ x ∂P,
    let j := m + 1
    let b := R.state j x
    let i := R.runInput W m x
    let τ := R.tauNN D W j x
    OrdinaryBasicBounds S ϰ a ε δ γ₀ Cbasic (R.TNN (j + 1) x) τ b.val.2
      (D.base.plan b) b.val.1 (endpointLinear D k i) ((D.base.path i).Z τ)) ∧
  (∀ p ≥ 1, 0 < Clinear p ∧ ∀ m,
    let F := fun x =>
      let j := m + 1
      let i := R.runInput W m x
      let z := (R.state j x).val.1
      let κ := kappaOf ϰ
      let r := rOf ϰ
      globalCovHolderNormCurv S S.bracket κ (-κ) ε δ r γ₀ z.Aplus (endpointLinear D k i) ^ p +
      globalCovHolderNorm S (higgsAct S) κ (-κ) ε δ r γ₀ z.Aplus
        ((D.base.path i).Z (R.tau D W j x)) ^ p
    AEMeasurable F P ∧ condLExp (R.G m) P F ≤ᵐ[P] fun _ => ENNReal.ofReal (Clinear p)) ∧
  ∀ p > 0, 0 < Clevel p ∧ ∀ m,
    condMoment P (R.G m) p (R.L (m + 1)) ≤ᵐ[P] fun x =>
      ENNReal.ofReal (Clevel p) * condMoment P (R.G m) (p / 10) (R.X k (m + 1)) x +
        ENNReal.ofReal (Clevel p)

end YangMillsGlobal

end
