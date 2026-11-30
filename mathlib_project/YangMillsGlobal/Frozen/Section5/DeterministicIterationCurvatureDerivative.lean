/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `deterministicIterationCurvatureDerivative_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import YangMillsGlobal.Frozen.Analysis.NegHolderSpace
public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionHiggs
public import YangMillsGlobal.Frozen.Initial.CovHolderNorm
public import YangMillsGlobal.Frozen.Initial.CovariantHeatJetOrderTwoNormCurv
public import YangMillsGlobal.Frozen.Initial.IsSmoothYMFlowFrom
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Section5.DeterministicContinuityNorm
public import YangMillsGlobal.Frozen.Section5.DeterministicDecrease
public import YangMillsGlobal.Frozen.Section5.DeterministicIterationCurvatureDerivativeBound
public import YangMillsGlobal.Frozen.Section5.DeterministicIterationEnergyBounds
public import YangMillsGlobal.Frozen.Section5.IsDeterministicBackground
public import YangMillsGlobal.Frozen.Section5.IsDeterministicSystemSol
public import YangMillsGlobal.Frozen.Section5.IsHiggsDataSplit
public import YangMillsGlobal.Frozen.Section5.IsLargeHiggs
public import YangMillsGlobal.Frozen.Section5.RoughAdmissibleWitness
public import YangMillsGlobal.Frozen.Section5.RoughSameGaugeHeatBounds
public import YangMillsGlobal.Frozen.SmoothData.CovEnergy
import YangMillsGlobal.Proofs.Section5.DeterministicIterationCurvatureDerivative

/-! # Terminal curvature derivative estimate for a deterministic step -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The terminal derivative estimate for the same constructed path as the energy bound
(L7611–7619, with the setup of L7237–7251). -/
theorem deterministicIterationCurvatureDerivative (S : YMHSetting n 𝔤 V) :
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
                Bs (B + C) L h₀ H h P Q ∧
              deterministicIterationCurvatureDerivativeBound S r γ₀ γ₁ a K T t Bs (B + C) h₀ h :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Section5.deterministicIterationCurvatureDerivative S
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
