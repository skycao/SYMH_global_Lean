/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Section5.DeterministicIterationEnergyBounds

import YangMillsGlobal.Deterministic.IterationStep

/-!
# Provider for the frozen anchor `deterministicIterationEnergy_v1`

This module proves
`YangMillsGlobal.Proofs.Section5.deterministicIterationEnergy`,
the exact statement of the frozen anchor `YangMillsGlobal.deterministicIterationEnergy`
(`YangMillsGlobal/Frozen/Section5/DeterministicIterationEnergy.lean`;
A-035, `pr:iteration_detarministic_bounds, L7235–7287`).
The internal steps are tracked on #103 (§5.3).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal.Proofs.Section5

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The deterministic one-step energy inequality, its crude bounds, and the comparison of
the decrease with the reference energy drop (L7235–7287). -/
theorem deterministicIterationEnergy (S : YMHSetting n 𝔤 V) :
    ∃ c : ℝ → ℝ → ℝ, (∀ γ p, 0 < γ → 2 ≤ p → 0 < c γ p) ∧
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] (2 : ℝ), ∀ᶠ γ₁ : ℝ in 𝓝[>] (4 : ℝ),
    ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let r := rOf ϰ
      ∃ T₀ ∈ Ioc (0 : ℝ) 1, ∃ K > (0 : ℝ), ∃ Krough > (0 : ℝ),
        ∀ {T : ℝ}, T ∈ Ioc 0 T₀ →
        ∀ {Bs : ℝ → Torus2 → OneFormVal 𝔤}, IsSmoothYMFlowFrom S (Bs 0) Bs →
        ∀ {u₀ : TestDual (OneFormVal 𝔤)}, u₀ ∈ negHolderSpace (-κ) →
        gronwallPertLoss S C₀ T Bs 100 ≤ ENNReal.ofReal (T ^ (-a)) →
        covariantHeatJetOrderTwoNormCurv S κ (-κ) T Bs u₀ ≤ ENNReal.ofReal (T ^ (-2 * a)) →
        ∃ (B U L : ℝ → Torus2 → OneFormVal 𝔤) (g : ℝ → Torus2 → S.G) (g₀ : Torus2 → S.G),
          RoughAdmissibleWitness S κ C₀ T (T ^ (-2 * a)) Krough Bs u₀ B U L g g₀ ∧
          RoughSameGaugeHeatBounds S κ C₀ T (T ^ (-2 * a)) Krough Bs B g g₀ ∧
          (∃ B₀ : TestDual (OneFormVal 𝔤), IsDeterministicBackground S κ T B₀ B) ∧
          ∀ {H₀ Hrough₀ Q₀ : TestDual V} {h₀ : Torus2 → V} {Q : ℝ → Torus2 → V},
          IsHiggsDataSplit r H₀ h₀ Hrough₀ → IsGaugeActionHiggs S κ g₀ Q₀ Hrough₀ →
          IsCovHeatPropagation (higgsAct S) κ T Bs Q₀ Q →
          ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * eLpNorm h₀ (ENNReal.ofReal r) volume ≤
            ENNReal.ofReal (T ^ ((γ₀ - 2) / 100)) →
          weightedDerivativeMixedNorm (higgsAct S) Bs T ⊤ 4 (fun s => s ^ (κ / 2)) Q 0 ≤
            ENNReal.ofReal (T ^ (-a)) →
          covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀ ≤ ENNReal.ofReal (T ^ (-2 * a)) →
          ∃ (C : ℝ → Torus2 → OneFormVal 𝔤) (H h P : ℝ → Torus2 → V) (P₀ : TestDual V),
            IsDeterministicSystemSol S T B C H H₀ ∧ IsLargeHiggs S r T B C h₀ h ∧ h 0 = h₀ ∧
            deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ ∧
            deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ ∧
            IsGaugeActionHiggs S κ g₀ P₀ (H₀ - Hrough₀) ∧
            IsCovHeatPropagation (higgsAct S) κ T Bs P₀ P ∧
            ∀ t ∈ Ioc 0 T,
              deterministicIterationEnergyBounds S κ r γ₁ (c γ₁ 4) (c 3 r) K t
                Bs (B + C) L h₀ H h P Q := by
  obtain ⟨c, hc, hStep⟩ := iterationStep_exists_witness_internal S
  refine ⟨c, hc, ?_⟩
  filter_upwards [hStep] with C₀ hStep
  filter_upwards [hStep] with γ₀ hStep
  filter_upwards [hStep] with γ₁ hStep
  filter_upwards [hStep] with a hStep
  filter_upwards [hStep] with ϰ hStep
  intro κ r
  obtain ⟨T₀, hT₀, K, hK, Krough, hKrough, hStep⟩ := hStep
  refine ⟨T₀, hT₀, K, hK, Krough, hKrough, ?_⟩
  intro T hT Bs hSmooth u₀ hu₀ hLoss hDatum
  obtain ⟨B, U, L, g, g₀, hWitness, hSameGauge, hTrace, hPath⟩ :=
    hStep hT hSmooth hu₀ hLoss hDatum
  refine ⟨B, U, L, g, g₀, hWitness, hSameGauge, hTrace, ?_⟩
  intro H₀ Hrough₀ Q₀ h₀ Q hSplit hActQ hQ hReg hQBudget hRough
  obtain ⟨C, H, h, P, P₀, hSol, hh, hh₀, hC, hH, hActP, hP, hBounds⟩ :=
    hPath hSplit hActQ hQ hReg hQBudget hRough
  exact ⟨C, H, h, P, P₀, hSol, hh, hh₀, hC, hH, hActP, hP,
    fun t ht => (hBounds t ht).1⟩

end YangMillsGlobal.Proofs.Section5

end
