/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- Frozen definition anchor `modifiedIterationStatement_v1`.
-- See frozen-anchors.json. Do not edit.

public import YangMillsGlobal.Frozen.Section11.ModifiedTimeSteps
public import YangMillsGlobal.Frozen.Section11.IsModifiedInitialSplit
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Frozen.Analysis.NegHolderSpace
public import YangMillsGlobal.Frozen.Noise.IsCylindricalWiener
public import Mathlib.Algebra.Order.Floor.Ring

/-! # modifiedIterationStatement -/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace YangMillsGlobal

open Modified

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Shared quantifier prefix and modified construction for §11.3 (L2492–2528,
L14169–14258, L14299–14310). `Q` holds on every lawful run for the selected maps.
The bounds are chosen for a fixed cap uniformly over the mollifier class. -/
@[expose] def modifiedIterationStatement (S : YMHSetting n 𝔤 V) (Bound : Type*)
    (Q : ℝ → Bound → ℝ → Split 𝔤 V →
      ∀ {ϰ a ε δ γ₀ : ℝ} {Ω : Type uLaw} [mΩ : MeasurableSpace Ω]
        (𝓕 : Filtration ℝ≥0 mΩ), ModifiedData S ϰ a ε δ γ₀ → Coefficients →
        ModifiedPublicRun S ϰ a ε δ γ₀ 𝓕 → Measure Ω → (Ω → ℝ → TestDual (NoiseSpace 𝔤 V)) → Prop) :
    Prop :=
  ∀ χ ∈ dyadicCutoffClass, ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2,
  ∀ᶠ γ₁ : ℝ in 𝓝[>] 4, ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
  ∃ ε₀ ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)), ∀ ε ∈ Ioc 0 ε₀,
  ∃ k : Coefficients, k.γ₁ = γ₁ ∧ 0 < k.c₄ ∧ 0 < k.cᵣ ∧ 0 < k.Kmid ∧ 0 < k.Cchange ∧
  ∃ Krough > (0 : ℝ), ∃ δ₀ > (0 : ℝ),
  ∀ δ ∈ Ioc 0 δ₀, ∃ B : Bound, ∀ ρ ∈ mollifierClass, ∃ D : ModifiedData S ϰ a ε δ γ₀,
  ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous] (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)),
    IsCylindricalWiener 𝓕 P W → (∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N) →
    ∀ (L₀ : ℝ) (z : Split 𝔤 V), IsModifiedInitialSplit S ϰ a ε δ γ₀ L₀ z →
      z.Aminus ∈ negHolderSpace (-kappaOf ϰ) → z.Hminus ∈ negHolderSpace (-kappaOf ϰ) →
      ∃ b₀ : RestartState S ϰ a ε δ γ₀, b₀.val = (z, ⌈L₀⌉₊) ∧
        (∃ R : ModifiedPublicRun S ϰ a ε δ γ₀ 𝓕,
          modifiedTimeSteps C₀ Krough χ ρ P W (fun _ => b₀) D k R) ∧
        ∀ R : ModifiedPublicRun S ϰ a ε δ γ₀ 𝓕,
          modifiedTimeSteps C₀ Krough χ ρ P W (fun _ => b₀) D k R → Q C₀ B L₀ z 𝓕 D k R P W

end YangMillsGlobal

end
