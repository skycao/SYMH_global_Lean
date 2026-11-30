/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `ordinaryStepEstimatesAt_candidate_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Process.Stopping
public import YangMillsGlobal.Frozen.Section11.AdjacentSlabsOf
public import YangMillsGlobal.Frozen.Section11.OrdinaryBasicBounds
public import YangMillsGlobal.Frozen.Section11.PreparedSlabBounds
public import YangMillsGlobal.Frozen.Section11.StateCap
public import YangMillsGlobal.Frozen.Section11.StepEnergyBounds

/-! # ordinaryStepEstimatesAt_candidate -/

public section

open MeasureTheory
open scoped NNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Noise" => NoiseSpace 𝔤 V

/-- C6 (`le:iteration_basic_bounds`, `le:iteration_deterministic_bounds_mid_iteration`,
`pr:expansion_iteration`, L13719–13850). The estimates for one expansion with the preceding
accepted slab computed at the base. -/
@[expose] def ordinaryStepEstimatesAt_candidate {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ} (C₀ γ₁ c₄ cᵣ Kmid C : ℝ)
    (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Noise)
    (M : RestartMaps S ϰ a ε δ γ₀) : Prop :=
  4 < γ₁ →
  ∀ (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime 𝓕 σ),
    (∀ᵐ x ∂P, σ x ≠ ⊤) →
    ∀ b : Ω → RestartState S ϰ a ε δ γ₀, Measurable[hσ.measurableSpace] b →
    ∀ᵐ x ∂P,
      let p := adjacentSlabs W σ b M x
      let z := p.second.1.val.1
      let L := p.second.1.val.2
      let d := M.plan p.second.1
      let T := stateCap S ϰ a ε δ γ₀ p.second.1
      let τ := M.duration p.first
      let t := M.duration p.second
      let zd := (M.path p.second).state t
      let U := (M.path p.first).U τ
      let Z := (M.path p.first).Z τ
      PreparedSlabBounds S C₀ ϰ a γ₀ (stateCap S ϰ a ε δ γ₀ p.first.1)
        p.first.1.val.1 (M.plan p.first.1) ∧
      PreparedSlabBounds S C₀ ϰ a γ₀ T z d ∧
      OrdinaryBasicBounds S ϰ a ε δ γ₀ C T τ L d z U Z ∧
      StepEnergyBounds S ϰ γ₁ c₄ cᵣ Kmid C t d z zd U Z

end YangMillsGlobal

end
