/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `exists_deterministicSystemSol_with_estimates_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import YangMillsGlobal.Frozen.Analysis.IsContNegHolderOn
public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.Frozen.Analysis.TestDual
public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.CurvNorm.GronwallFactor
public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Frozen.Initial.CovHolderNorm
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Section5.ConnectionEnergyNorm
public import YangMillsGlobal.Frozen.Section5.DeterministicContinuityNorm
public import YangMillsGlobal.Frozen.Section5.DeterministicSmallness
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.Frozen.Section5.HiggsCurrentForceNorm
public import YangMillsGlobal.Frozen.Section5.IsDeterministicBackground
public import YangMillsGlobal.Frozen.Section5.IsDeterministicSystemSol
public import YangMillsGlobal.Frozen.Section5.IsHiggsDataSplit
public import YangMillsGlobal.Frozen.Setting.Curvature
import YangMillsGlobal.Proofs.Section5.DeterministicSystemExistence

/-!
# DeterministicSystemExistence

Statement of `prop:Sdet-higgsdet-estimates` in `Yang-Mills_Global.tex` L6726–6739: existence of
the §5 pair with the three estimates and the little negative Hölder trace of the total Higgs
field. Approved in `formalization/RULINGS.md#A-026`; interpretation `#R-041`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem exists_deterministicSystemSol_with_estimates (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let r := rOf ϰ
      ∃ c₁ ∈ Ioc (0 : ℝ) 1, ∃ K : ℝ, 0 < K ∧
        ∀ {T : ℝ}, 0 < T → T ≤ 1 →
        ∀ {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
        IsDeterministicBackground S κ T B₀ B →
        ∀ {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V},
        IsHiggsDataSplit r H₀ h₀ Hrough₀ →
        deterministicSmallness S C₀ κ r T B h₀ Hrough₀ ≤ ENNReal.ofReal c₁ →
        ∃ (C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V),
          IsDeterministicSystemSol S T B C H H₀ ∧ C 0 = 0 ∧
          (∃ Hdist : ℝ → TestDual V, IsContNegHolderOn (-κ) (Icc 0 T) Hdist ∧
            Hdist 0 = H₀ ∧ ∀ t ∈ Ioc 0 T, IsRepresentedBy (Hdist t) (H t)) ∧
          let F := fun t => curvature S (B t)
          let A := eLpNorm h₀ (ENNReal.ofReal r) volume
          let R := covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀
          deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C ≤
            ENNReal.ofReal K * gronwallPertLoss S C₀ T B 10 *
              (ENNReal.ofReal (T ^ (1 / 2 - 2 / r)) * A ^ 2 +
                ENNReal.ofReal (T ^ (1 / 2 - κ)) * R ^ 2) ∧
          deterministicContinuityNorm (higgsAct S) B T κ H ≤
            ENNReal.ofReal K * (1 + curvNorm S B F 0 T 1) ^ 2 *
              (ENNReal.ofReal (T ^ (κ / 2 - 1 / r)) * A + R) ∧
          connectionEnergyNorm S T B C ≤
            ENNReal.ofReal K * gronwallFactor C₀ F 0 T *
              (1 + curvNorm S B F 0 T 0) * higgsCurrentForceNorm S T B C H :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Section5.exists_deterministicSystemSol_with_estimates S
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
