/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `covHolderNorm_add_deterministicConnection_le_v1`.
-- See frozen-anchors.json. Do not edit.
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
public import YangMillsGlobal.Frozen.SmoothData.CovEnergy
import YangMillsGlobal.Proofs.Section5.RestartHeatComparison

/-!
# RestartHeatComparison

[S6] `le:B_Sdet_heat_comparison` (L7180–7208). F5 applied: the curvature-free comparison
also for V-valued data (`NV`), as consumed at L14724–14728. The one-form curvature-free
clause (`N`) is kept (Q5).
Approval in `formalization/RULINGS.md#A-032`; interpretation `#R-048`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem covHolderNorm_add_deterministicConnection_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] (2 : ℝ),
    ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let r := rOf ϰ
      let δ := deltaLossOf ϰ
      ∃ T₀ ∈ Ioc (0 : ℝ) 1, ∃ K : ℝ, 0 < K ∧
        ∀ {T : ℝ}, 0 < T → T ≤ T₀ →
        ∀ {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V},
          IsDeterministicBackground S κ (2 * T) B₀ B →
          gronwallPertLoss S C₀ (2 * T) B 100 ≤ ENNReal.ofReal (T ^ (-δ)) →
          IsHiggsDataSplit r H₀ h₀ Hrough₀ →
          eLpNorm h₀ (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (T ^ (-1 / γ₀)) →
          covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀ ≤ ENNReal.ofReal (T ^ (-2 * a)) →
          ∃ (C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V),
            IsDeterministicSystemSol S T B C H H₀ ∧
            deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ ∧
            deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ ∧
            ∀ t ∈ Ioc 0 T, ∀ {A : ℝ → Torus2 → OneFormVal 𝔤},
            IsSmoothYMFlowFrom S (B t + C t) A →
            ∀ (u₀ : TestDual (OneFormVal 𝔤)) (v₀ : TestDual V),
            let Bshift := fun s : ℝ => B (t + s)
            let Fc := fun s => curvature S (A s)
            let NF := fun U X => covHolderNormCurv S S.bracket κ (-κ) U X u₀
            let N := fun U X => covHolderNorm (oneFormAct S.bracket) κ (-κ) U X u₀
            let NV := fun U X => covHolderNorm (higgsAct S) κ (-κ) U X v₀
            (∀ t₀ ∈ Ioc 0 T, NF t₀ A ≤ ENNReal.ofReal (K * T ^ (-δ)) * NF t₀ Bshift ∧
              N t₀ A ≤ ENNReal.ofReal (K * T ^ (-δ)) * N t₀ Bshift ∧
              NV t₀ A ≤ ENNReal.ofReal (K * T ^ (-δ)) * NV t₀ Bshift) ∧
            (∀ T' ∈ Ioc (0 : ℝ) 1,
              gronwallFactor C₀ Fc 0 T' * (1 + curvNorm S A Fc 0 T' 1) ≤
                ENNReal.ofReal (T' ^ (-δ)) →
              NF T' A ≤ ENNReal.ofReal (K * T ^ (-κ / 2 - δ)) * NF T Bshift ∧
                N T' A ≤ ENNReal.ofReal (K * T ^ (-κ / 2 - δ)) * N T Bshift ∧
                NV T' A ≤ ENNReal.ofReal (K * T ^ (-κ / 2 - δ)) * NV T Bshift) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Section5.covHolderNorm_add_deterministicConnection_le S
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
