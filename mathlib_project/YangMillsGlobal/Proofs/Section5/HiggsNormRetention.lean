/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Frozen.Initial.CovHolderNorm
public import YangMillsGlobal.Frozen.Initial.CovHolderNormCurv
public import YangMillsGlobal.Frozen.Initial.IsSmoothYMFlowFrom
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Section5.DeterministicContinuityNorm
public import YangMillsGlobal.Frozen.Section5.DeterministicHiggsOperator
public import YangMillsGlobal.Frozen.Section5.DeterministicSmallness
public import YangMillsGlobal.Frozen.Section5.HiggsCurrentForceNorm
public import YangMillsGlobal.Frozen.Section5.IsDeterministicBackground
public import YangMillsGlobal.Frozen.Section5.IsDeterministicSystemSol
public import YangMillsGlobal.Frozen.Section5.IsHiggsDataSplit
public import YangMillsGlobal.Frozen.Section5.IsLargeHiggs
public import YangMillsGlobal.Frozen.SmoothData.CovEnergy
import YangMillsGlobal.Deterministic.HiggsNormRetention

/-!
# Provider for the frozen anchor `deterministicHiggs_retains_norm_drop_v1`

Registered provider of the SEALED anchor
`YangMillsGlobal.deterministicHiggs_retains_norm_drop`
(`YangMillsGlobal/Frozen/Section5/HiggsNormRetention.lean`; A-032, R-048).
It is a thin re-export of the internal theorem
`YangMillsGlobal.Proofs.deterministicHiggs_retains_norm_drop_internal`
(`Deterministic/HiggsNormRetention.lean`).
As for every provider, no module other than the frozen anchor imports this module.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs.Section5

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem deterministicHiggs_retains_norm_drop (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₁ : ℝ in 𝓝[>] (4 : ℝ),
    ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let r := rOf ϰ
      ∃ c₁ ∈ Ioc (0 : ℝ) 1,
        ∀ Kenv : ℝ, 0 ≤ Kenv → ∃ K : ℝ, 0 < K ∧
          ∀ {T : ℝ}, 0 < T → T ≤ 1 →
          ∀ {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
            {H L h : ℝ → Torus2 → V} {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V},
            IsDeterministicBackground S κ T B₀ B → IsDeterministicSystemSol S T B C H H₀ →
            IsHiggsDataSplit r H₀ h₀ Hrough₀ → IsLargeHiggs S r T B C h₀ h →
            IsCovHeatPropagation (higgsAct S) κ T B Hrough₀ L →
            deterministicSmallness S C₀ κ r T B h₀ Hrough₀ ≤ ENNReal.ofReal c₁ →
            weightedDerivativeMixedNorm (higgsAct S) B T ⊤ ⊤
              (fun s => s ^ (κ / 2 + 2 * a)) L 0 ≤ 1 →
            weightedDerivativeMixedNorm (higgsAct S) B T ⊤ ⊤
              (fun s => s ^ (-(γ₁ - 4))) (H - L - h) 0 ≤ ENNReal.ofReal Kenv →
            ∀ t ∈ Ioc 0 T,
              let N := fun (p : ℝ≥0∞) (u : Torus2 → V) => (eLpNorm u p volume).toReal
              let Q := (N 4 h₀) ^ γ₁
              let R := (N (ENNReal.ofReal r) h₀) ^ (3 : ℝ)
              let cross := ∫ x : Torus2, ‖h t x‖ ^ 2 * inner ℝ (h t x) (L t x)
              (N 4 (H t)) ^ γ₁ ≤ Q - (3 / 4 : ℝ) * (Q - (N 4 (h t)) ^ γ₁) +
                K * t ^ (-1 + κ) + K * (N 4 h₀) ^ (γ₁ - 4) * |cross| ∧
              (N (ENNReal.ofReal r) (H t)) ^ (3 : ℝ) ≤
                R - (3 / 4 : ℝ) * (R - (N (ENNReal.ofReal r) (h t)) ^ (3 : ℝ)) +
                  K * t ^ (-1 + κ) :=
  YangMillsGlobal.Proofs.deterministicHiggs_retains_norm_drop_internal S

end YangMillsGlobal.Proofs.Section5

end
