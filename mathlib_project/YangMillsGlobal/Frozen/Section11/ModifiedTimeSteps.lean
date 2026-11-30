/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- Frozen definition anchor `modifiedTimeSteps_v1`.
-- See frozen-anchors.json. Do not edit.

public import YangMillsGlobal.Frozen.Section11.ModifiedRunData
public import YangMillsGlobal.Frozen.Section11.HasIterationWitness
public import YangMillsGlobal.Frozen.Section11.RestartMapsIsCausal
public import YangMillsGlobal.Frozen.Section11.RestartMapsIsPathMeasurable
public import YangMillsGlobal.Frozen.Section11.MeasurablePreparation
public import YangMillsGlobal.Frozen.Section11.IsCapPreparation
public import YangMillsGlobal.Frozen.Section11.PreparedSlabBounds
public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.Frozen.Section5.IsLargeHiggs
public import YangMillsGlobal.Frozen.Params.ROf

/-! # modifiedTimeSteps -/

public section

open MeasureTheory
open scoped NNReal

namespace YangMillsGlobal

open Modified

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}

/-- The modified whole and intermediate steps, predictable preparation, actual stopped
recursion and selected next states (`defn:time_steps_mod`, L14169–14258, using
`defn:final_timestep`, L14134–14162). The initial state's natural level is fixed by R-058
in the existence statement. The relative split is read on each closed-right slab.
The transfer at L14155 uses `notation:linear-propagation` (L6228–6234): with
`h = T₁/₂`, `WindowData` propagates the first-half field along the shifted rough
Yang–Mills flow `s ↦ B (h + s)` from `h` to the terminal time `T`. -/
@[expose] def modifiedTimeSteps (C₀ Krough : ℝ) (χ ρ : ℝ → ℝ)
    (P : Measure Ω) (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V))
    (b₀ : Ω → RestartState S ϰ a ε δ γ₀) (D : ModifiedData S ϰ a ε δ γ₀)
    (k : Coefficients) (R : ModifiedPublicRun S ϰ a ε δ γ₀ 𝓕) : Prop :=
  modifiedRunData D k χ ρ P 𝓕 W b₀ R ∧
  ({ D.base with next := D.next }).IsCausal ∧ D.base.IsPathMeasurable ∧
  MeasurablePreparation S D.base.plan D.base.continuation ∧
  ∀ b : RestartState S ϰ a ε δ γ₀,
    let T := stateCap S ϰ a ε δ γ₀ b
    let d := D.base.plan b
    IsCapPreparation S C₀ ϰ T b.val.1 d (D.base.continuation b) ∧
    PreparedSlabBounds S C₀ ϰ a γ₀ T b.val.1 d ∧
    HasIterationWitness S C₀ ϰ a Krough T b.val.1 d ∧
    IsInitialClassFlow S (kappaOf ϰ) T d.A₀ d.B ∧
    IsLargeHiggs S (rOf ϰ) T d.B d.C (fun y => S.ρ (d.g 0 y) (b.val.1.Hplus y)) (D.large b)

end YangMillsGlobal

end
