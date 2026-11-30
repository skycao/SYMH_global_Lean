/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Initial.InitialClass

import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.LocalTheory.HorizonRestriction

/-!
# Restriction of the initial class to a shorter horizon

The ordinary and modified restart proofs prepare a background on a planned
interval. On a shorter positive interval, the original trace, curvature bounds,
and finite covariant Hölder norm still apply.
-/

public section

open Set
open scoped ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ 𝔤] in
/-- Shorten the horizon of the covariant Hölder norm on the same background. -/
theorem covHolderNorm_le_of_horizon_le [FiniteDimensional ℝ 𝔤]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {κ α T₁ T₂ : ℝ} (hT : T₁ ≤ T₂)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (u₀ : TestDual E) :
    covHolderNorm act κ α T₁ B u₀ ≤ covHolderNorm act κ α T₂ B u₀ := by
  unfold covHolderNorm
  refine le_iInf fun v => le_iInf fun hv => ?_
  have hv₁ : IsCovHeatPropagation act κ T₁ B u₀ v :=
    isPropagationFrom_of_horizon_le hT hv
  refine le_trans ?_ (covHolderNormOf_le_of_horizon_le
    (fun s i => covD act (B s) i) α hT v)
  exact iInf_le_of_le v (iInf_le_of_le hv₁ le_rfl)

/-- The initial-class flow on a shorter positive horizon is the same flow. -/
theorem IsInitialClassFlow.mono_horizon
    {S : YMHSetting n 𝔤 V} {κ T₁ T₂ : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsInitialClassFlow S κ T₂ A₀ B)
    (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) : IsInitialClassFlow S κ T₁ A₀ B := by
  obtain ⟨hFlow, ⟨C, hCurv⟩, D, hDiv⟩ := hB
  exact ⟨isYMFlowFrom_mono_horizon S hT₁ hT hFlow,
    ⟨C, fun t ht => hCurv t (Ioc_subset_Ioc_right hT ht)⟩,
    ⟨D, fun t ht => hDiv t (Ioc_subset_Ioc_right hT ht)⟩⟩

/-- Initial-class membership on a planned horizon gives membership on every
shorter positive step, with the same data and the same witness flow. -/
theorem InitialClass.mono_horizon
    {S : YMHSetting n 𝔤 V} {κ T₁ T₂ : ℝ}
    {A₀ : TestDual (OneFormVal 𝔤)} {Φ₀ : TestDual V}
    (hData : InitialClass S κ T₂ A₀ Φ₀) (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) :
    InitialClass S κ T₁ A₀ Φ₀ := by
  obtain ⟨hA₀, hΦ₀, B, hB, hNorm⟩ := hData
  exact ⟨hA₀, hΦ₀, B, hB.mono_horizon hT₁ hT,
    (covHolderNorm_le_of_horizon_le ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
      hT B Φ₀).trans_lt hNorm⟩

/-- The flow and initial-class witnesses prepared for a restart are valid on every
actual positive step within the planned horizon (TeX L14201–14203, L15367). -/
theorem isYMFlowFrom_and_initialClass_of_le (S : YMHSetting n 𝔤 V) {κ T : ℝ}
    {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤} {Φ₀ : TestDual V}
    (hFlow : IsYMFlowFrom S κ T A₀ B) (hData : InitialClass S κ T A₀ Φ₀) :
    ∀ τ ∈ Ioc (0 : ℝ) T, IsYMFlowFrom S κ τ A₀ B ∧ InitialClass S κ τ A₀ Φ₀ := by
  intro τ hτ
  exact ⟨isYMFlowFrom_mono_horizon S hτ.1 hτ.2 hFlow, hData.mono_horizon hτ.1 hτ.2⟩

end YangMillsGlobal

end
