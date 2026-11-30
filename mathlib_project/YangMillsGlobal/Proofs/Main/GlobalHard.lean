/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Main.IsGlobalSYMHSol
public import YangMillsGlobal.Frozen.Main.IsSmoothRoughSplit
public import YangMillsGlobal.Frozen.Noise.IsCylindricalWiener
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Frozen.SmoothData.CovEnergy
public import YangMillsGlobal.Frozen.SmoothData.GlobalCovHolderNorm
public import YangMillsGlobal.Frozen.SmoothData.GlobalCovHolderNormCurv

import YangMillsGlobal.Global.HardAssembly

/-!
# Provider for the frozen anchor `global_hard_v1`

This module proves `YangMillsGlobal.Proofs.global_hard`, the exact statement of the frozen
anchor `YangMillsGlobal.global_hard` (`YangMillsGlobal/Frozen/Main/GlobalHard.lean`,
`thm:global_hard`, L2229–2249; R-031). Source proof: L15366–15367 (the modified global iteration
scheme, `defn:time_steps_mod`, `main:thm-covariant-local`,
`prop:modified-iteration-uniform-bounds`, `le:linear_mod_conditional_moments`). Proof obligations
beyond the paper (measurability, pre-approval audit F6) are listed in `formalization/PROGRESS.md`
(main theorems paragraph). The proof is `YangMillsGlobal.global_hard_internal` in
`Global/HardAssembly.lean` (#95); the anchor is SEALED.
-/

public section

open scoped Topology NNReal ENNReal
open Filter MeasureTheory

namespace YangMillsGlobal.Proofs

universe u

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem global_hard (S : YMHSetting n 𝔤 V) :
    ∀ᶠ γ₀ in 𝓝[>] (2 : ℝ), ∀ᶠ γ₁ in 𝓝[>] (4 : ℝ), ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
    ∃ ε₀ : ℝ, (0 < ε₀ ∧ ε₀ ≤ 10 ^ (-10 : ℤ)) ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∃ (C : ℝ → ℝ) (C' : TestDual (OneFormVal 𝔤) → TestDual V → ℝ → ℝ),
      ∀ (Ω : Type u) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (𝓕 : MeasureTheory.Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous]
        (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)), IsCylindricalWiener 𝓕 P W →
        (∀ s : Set Ω, P s = 0 → MeasurableSet[𝓕 0] s) →
      ∀ (A₀ : TestDual (OneFormVal 𝔤)) (Φ₀ : TestDual V),
        A₀ ∈ negHolderSpace (-kappaOf ϰ) → Φ₀ ∈ negHolderSpace (-kappaOf ϰ) →
      ∀ ρ ∈ mollifierClass,
      ∃ (A : Ω → ℝ → TestDual (OneFormVal 𝔤)) (Φ : Ω → ℝ → TestDual V)
        (τ : ℕ → Ω → WithTop ℝ≥0)
        (Asmooth Arough : Ω → ℝ → TestDual (OneFormVal 𝔤))
        (Φsmooth Φrough : Ω → ℝ → TestDual V)
        (fA : Ω → ℕ → Torus2 → OneFormVal 𝔤) (fΦ : Ω → ℕ → Torus2 → V),
        IsGlobalSYMHSol S (kappaOf ϰ) ρ 𝓕 P W A₀ Φ₀ A Φ τ ∧
        IsSmoothRoughSplit (kappaOf ϰ) 𝓕 P A Φ τ Asmooth Arough Φsmooth Φrough fA fΦ ∧
        ∀ p : ℝ, 1 ≤ p →
          (∀ m : ℕ, 1 ≤ m →
            AEMeasurable (fun ω => covEnergy S (rOf ϰ) γ₁ 3 (fA ω m) (fΦ ω m)) P ∧
            AEMeasurable (fun ω => globalCovHolderNormCurv S S.bracket (kappaOf ϰ)
              (-kappaOf ϰ) ε₀ δ (rOf ϰ) γ₀ (fA ω m) (Arough ω ((τ m ω).untopA : ℝ))) P ∧
            AEMeasurable (fun ω => globalCovHolderNorm S
              ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (kappaOf ϰ) (-kappaOf ϰ) ε₀ δ
              (rOf ϰ) γ₀ (fA ω m) (Φrough ω ((τ m ω).untopA : ℝ))) P) ∧
          (⨆ m ≥ 1, ∫⁻ ω, covEnergy S (rOf ϰ) γ₁ 3 (fA ω m) (fΦ ω m) ^ p ∂P) ≤
              ENNReal.ofReal (C' A₀ Φ₀ p) ∧
          limsup (fun m : ℕ => ∫⁻ ω, covEnergy S (rOf ϰ) γ₁ 3 (fA ω m) (fΦ ω m) ^ p ∂P)
              atTop ≤ ENNReal.ofReal (C p) ∧
          (⨆ m ≥ 1, ∫⁻ ω, globalCovHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ) ε₀ δ
              (rOf ϰ) γ₀ (fA ω m) (Arough ω ((τ m ω).untopA : ℝ)) ^ p ∂P) +
            (⨆ m ≥ 1, ∫⁻ ω, globalCovHolderNorm S ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
              (kappaOf ϰ) (-kappaOf ϰ) ε₀ δ (rOf ϰ) γ₀ (fA ω m)
              (Φrough ω ((τ m ω).untopA : ℝ)) ^ p ∂P) ≤
            ENNReal.ofReal (C p) :=
  by exact YangMillsGlobal.global_hard_internal S

end YangMillsGlobal.Proofs

end
