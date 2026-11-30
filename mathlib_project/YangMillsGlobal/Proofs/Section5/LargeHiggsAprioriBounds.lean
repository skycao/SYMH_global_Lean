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
import YangMillsGlobal.Deterministic.LargeHiggsAprioriBounds

/-!
# Provider for the frozen anchor `largeHiggs_apriori_bounds_v1`

Registered provider of the SEALED anchor
`YangMillsGlobal.largeHiggs_apriori_bounds`
(`YangMillsGlobal/Frozen/Section5/LargeHiggsAprioriBounds.lean`; A-032, R-048).
It is a thin re-export of the internal theorem
`YangMillsGlobal.Proofs.largeHiggs_apriori_bounds_internal`
(`Deterministic/LargeHiggsAprioriBounds.lean`).
As for every provider, no module other than the frozen anchor imports this module.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs.Section5

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem largeHiggs_apriori_bounds (S : YMHSetting n 𝔤 V) :
    ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let r := rOf ϰ
      ∃ K : ℝ, 0 < K ∧
        ∀ {T : ℝ}, 0 < T → T ≤ 1 →
        ∀ {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
          {H h : ℝ → Torus2 → V} {H₀ : TestDual V} {h₀ : Torus2 → V},
          IsDeterministicBackground S κ T B₀ B → IsDeterministicSystemSol S T B C H H₀ →
          IsLargeHiggs S r T B C h₀ h →
          (∀ p : ℝ≥0∞, 1 ≤ p → ∀ t ∈ Ioc 0 T, eLpNorm (h t) p volume ≤ eLpNorm h₀ p volume) ∧
          weightedDerivativeMixedNorm (higgsAct S) B T ⊤ ⊤ (fun t => t ^ (1 / r)) h 0 ≤
            ENNReal.ofReal K * eLpNorm h₀ (ENNReal.ofReal r) volume ∧
          eLpNorm (fun s => eLpNorm (fun x : Torus2 => Real.sqrt
            (∑ j : Fin 2, ‖covD (higgsAct S) (B s + C s) j (h s) x‖ ^ 2)) 2 volume)
            2 (volume.restrict (Ioc 0 T)) ≤
            ENNReal.ofReal K * eLpNorm h₀ 2 volume :=
  YangMillsGlobal.Proofs.largeHiggs_apriori_bounds_internal S

end YangMillsGlobal.Proofs.Section5

end
