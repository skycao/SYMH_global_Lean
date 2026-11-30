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
import YangMillsGlobal.Deterministic.LargeHiggsUniqueness

/-!
# Provider for the frozen anchor `largeHiggs_eqOn_v1`

Registered provider of the SEALED anchor
`YangMillsGlobal.largeHiggs_eqOn`
(`YangMillsGlobal/Frozen/Section5/LargeHiggsUniqueness.lean`; A-032, R-048).
It is a thin re-export of the internal theorem
`YangMillsGlobal.Proofs.largeHiggs_eqOn`
(`Deterministic/LargeHiggsUniqueness.lean`).
As for every provider, no module other than the frozen anchor imports this module.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs.Section5

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem largeHiggs_eqOn (S : YMHSetting n 𝔤 V) :
    ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let r := rOf ϰ
      ∀ {T : ℝ}, 0 < T → T ≤ 1 →
      ∀ {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
        {H h h' : ℝ → Torus2 → V} {H₀ : TestDual V} {h₀ : Torus2 → V},
        IsDeterministicBackground S κ T B₀ B → IsDeterministicSystemSol S T B C H H₀ →
        IsLargeHiggs S r T B C h₀ h → IsLargeHiggs S r T B C h₀ h' →
        ∀ t ∈ Ioc 0 T, h t = h' t :=
  YangMillsGlobal.Proofs.largeHiggs_eqOn S

end YangMillsGlobal.Proofs.Section5

end
