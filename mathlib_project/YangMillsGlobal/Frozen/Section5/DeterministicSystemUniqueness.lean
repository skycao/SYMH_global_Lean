/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `deterministicSystemSol_eqOn_of_continuityNorm_lt_top_v1`.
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
import YangMillsGlobal.Proofs.Section5.DeterministicSystemUniqueness

/-!
# DeterministicSystemUniqueness

Companion uniqueness theorem for `prop:Sdet-higgsdet-estimates` (author decision R-041, option
(a)): the §5 pair of L6706–6711 is unique among solutions with finite continuity norms
(L6828–6835). Approved in `formalization/RULINGS.md#A-026`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem deterministicSystemSol_eqOn_of_continuityNorm_lt_top (S : YMHSetting n 𝔤 V) :
    ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      ∀ {T : ℝ}, 0 < T → T ≤ 1 →
      ∀ {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsDeterministicBackground S κ T B₀ B →
      ∀ {H₀ : TestDual V} {C C' : ℝ → Torus2 → OneFormVal 𝔤} {H H' : ℝ → Torus2 → V},
      IsDeterministicSystemSol S T B C H H₀ → IsDeterministicSystemSol S T B C' H' H₀ →
      deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ →
      deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C' < ⊤ →
      deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ →
      deterministicContinuityNorm (higgsAct S) B T κ H' < ⊤ →
      ∀ t ∈ Ioc 0 T, C t = C' t ∧ H t = H' t :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Section5.deterministicSystemSol_eqOn_of_continuityNorm_lt_top S
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
