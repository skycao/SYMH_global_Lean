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
public import YangMillsGlobal.Frozen.Section5.HiggsRemainderNorm
public import YangMillsGlobal.Frozen.Section5.IsDeterministicBackground
public import YangMillsGlobal.Frozen.Section5.IsDeterministicSystemSol
public import YangMillsGlobal.Frozen.Section5.IsHiggsDataSplit
public import YangMillsGlobal.Frozen.Section5.IsLargeHiggs
public import YangMillsGlobal.Frozen.Section5.IsRegularLinearHiggs
public import YangMillsGlobal.Frozen.SmoothData.CovEnergy
import YangMillsGlobal.Deterministic.HiggsRemainderCurrentLinear

/-!
# Provider for the frozen anchor `exists_deterministicHiggs_remainder_current_and_linear_bounds_v1`

Registered provider of the SEALED anchor
`YangMillsGlobal.exists_deterministicHiggs_remainder_current_and_linear_bounds`
(`YangMillsGlobal/Frozen/Section5/HiggsRemainderBounds.lean`; A-032, R-048).
It is a thin re-export of the internal theorem
`YangMillsGlobal.Proofs.exists_deterministicHiggs_remainder_current_and_linear_bounds_internal`
(`Deterministic/HiggsRemainderCurrentLinear.lean`).
As for every provider, no module other than the frozen anchor imports this module.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs.Section5

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem exists_deterministicHiggs_remainder_current_and_linear_bounds (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let r := rOf ϰ
      ∃ c₁ ∈ Ioc (0 : ℝ) 1, ∃ K : ℝ, 0 < K ∧
        ∀ {T : ℝ}, 0 < T → T ≤ 1 →
        ∀ {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V},
          IsDeterministicBackground S κ T B₀ B → IsHiggsDataSplit r H₀ h₀ Hrough₀ →
          let b := deterministicSmallness S C₀ κ r T B h₀ Hrough₀
          b ≤ ENNReal.ofReal c₁ →
          ∃ (C : ℝ → Torus2 → OneFormVal 𝔤) (H L h Lreg : ℝ → Torus2 → V),
            IsDeterministicSystemSol S T B C H H₀ ∧
            deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ ∧
            deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ ∧
            IsCovHeatPropagation (higgsAct S) κ T B Hrough₀ L ∧
            IsLargeHiggs S r T B C h₀ h ∧ h 0 = h₀ ∧
            IsRegularLinearHiggs S r T B h₀ Lreg ∧
            let F := fun t => curvature S (B t)
            let R := covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀
            let Q := ENNReal.ofReal (T ^ (1 / 2 - 1 / r)) * eLpNorm h₀ (ENNReal.ofReal r) volume +
              ENNReal.ofReal (T ^ ((1 - κ) / 2)) * R
            let w := higgsRemainderNorm S T B (H - L - h)
            let J := fun t => deterministicHiggsCurrent S (B t + C t) (H t)
            let Jh := fun t => deterministicHiggsCurrent S (B t + C t) (h t)
            w ≤ ENNReal.ofReal K * b ^ 2 * ENNReal.ofReal (T ^ (-κ / 2)) * R ∧
            (∀ W : ℝ, 0 ≤ W → w ≤ ENNReal.ofReal W →
              let err := ENNReal.ofReal K * (1 + curvNorm S B F 0 T 1 ^ 2) *
                (ENNReal.ofReal (T ^ (-κ / 2)) * R + ENNReal.ofReal W) * Q
              ∀ (p : ℝ≥0∞) (a : ℝ), (p = 1 ∧ a = 0) ∨ (p = 2 ∧ a = 1 / 2) →
                weightedDerivativeMixedNorm (oneFormAct S.bracket) B T p 2 (fun t => t ^ a) J 0 ≤
                  weightedDerivativeMixedNorm (oneFormAct S.bracket) B T p 2 (fun t => t ^ a) Jh 0 +
                    err) ∧
            weightedDerivativeMixedNorm (higgsAct S) B T ⊤ 4 (fun _ => 1) (h - Lreg) 0 ≤
              ENNReal.ofReal K * gronwallFactor C₀ F 0 T * (1 + curvNorm S B F 0 T 2) ^ 15 *
                Q ^ 2 * eLpNorm h₀ 4 volume :=
  YangMillsGlobal.Proofs.exists_deterministicHiggs_remainder_current_and_linear_bounds_internal S

end YangMillsGlobal.Proofs.Section5

end
