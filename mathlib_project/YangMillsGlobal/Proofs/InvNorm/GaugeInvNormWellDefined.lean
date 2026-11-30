/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionConn
public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionHiggs
public import YangMillsGlobal.Frozen.Initial.InitialClass
public import YangMillsGlobal.Frozen.InvNorm.GaugeInvNormOf
public import YangMillsGlobal.Frozen.InvNorm.IsGaugeInvNormWitness
import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatPropagation
import YangMillsGlobal.InvNorm.GaugeInvariance
import YangMillsGlobal.InvNorm.GaugeInvNormWitnessExistence
import YangMillsGlobal.InvNorm.RelativeGaugeActionTrace
import YangMillsGlobal.InvNorm.RelativeGaugeComparison
import YangMillsGlobal.InvNorm.RelativeGaugeConnection
import YangMillsGlobal.YMFlow.FlowCalculus

/-!
# Provider for the frozen anchor `gaugeInvNorm_wellDefined_v1`

This module proves `YangMillsGlobal.Proofs.gaugeInvNorm_wellDefined`, the exact statement of
the frozen anchor `YangMillsGlobal.gaugeInvNorm_wellDefined`
(`YangMillsGlobal/Frozen/InvNorm/GaugeInvNormWellDefined.lean`, source L6622–6624, L1662–1676).

Consumers use the frozen export `YangMillsGlobal.gaugeInvNorm_wellDefined`.
-/

public section

open Set
open scoped ContDiff ENNReal

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Existence and norm equality for time-one witnesses in the frozen statement. -/
theorem gaugeInvNorm_wellDefined (S : YMHSetting n 𝔤 V) {κ : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    {A₀ : TestDual (OneFormVal 𝔤)} {Φ₀ : TestDual V}
    (hA₀ : A₀ ∈ negHolderSpace (-κ)) (hΦ₀ : Φ₀ ∈ negHolderSpace (-κ)) :
    (∃ g A Φ B Ψ, IsGaugeInvNormWitness S κ A₀ Φ₀ g A Φ B Ψ) ∧
      ∀ g A Φ B Ψ g' A' Φ' B' Ψ', IsGaugeInvNormWitness S κ A₀ Φ₀ g A Φ B Ψ →
        IsGaugeInvNormWitness S κ A₀ Φ₀ g' A' Φ' B' Ψ' →
        gaugeInvNormOf S κ B Ψ = gaugeInvNormOf S κ B' Ψ' := by
  refine ⟨S.exists_gaugeInvNormWitness hκ hκ' hA₀ hΦ₀, ?_⟩
  intro g A Φ B Ψ g' A' Φ' B' Ψ' h h'
  obtain ⟨hA, hΦ, hI, hB, hΨ⟩ := h
  obtain ⟨hA', hΦ', hI', hB', hΨ'⟩ := h'
  let k := g' * g⁻¹
  have hRelA := S.isGaugeActionConn_relative hκ hA hA' hI.1 hI'.1
  have hRelΦ := S.isGaugeActionHiggs_relative hκ hΦ hΦ' hI.2.1 hI'.2.1
  obtain ⟨hk, hEqB⟩ :=
    S.isSmoothGauge_and_eqOn_matrixGaugeActionConn_of_isInitialClassFlow hκ hκ' le_rfl hB hB' hRelA
  let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  let Ψk (t : ℝ) (x : Torus2) := S.ρ (k x) (Ψ t x)
  have hΨk : IsCovHeatPropagation act κ 1 (fun t => S.matrixGaugeActionConn k (B t)) Φ' Ψk :=
    S.isCovHeatPropagation_ρ_matrixGaugeActionConn_fixed hκ zero_lt_one hk hB.1.2.1 hRelΦ hΨ
  have hΨk' : IsCovHeatPropagation act κ 1 B' Φ' Ψk := by
    refine ⟨⟨hΨk.1.1, fun t ht x => ?_⟩, hΨk.2⟩
    have hAt : S.matrixGaugeActionConn k (B t) = B' t := hEqB (interior_subset ht)
    simpa only [hAt] using hΨk.1.2 t ht x
  obtain ⟨⟨hT, hBf', W, hW, -, hRep⟩, hF, hDF⟩ := hB'
  have hUn := (existsUnique_isCovHeatPropagation S hκ hκ' hT hBf' ⟨W, hW, hRep⟩
    hF hDF hI'.2.1).2
  have hEqΨ := hUn Ψ' Ψk hΨ' hΨk'
  symm
  exact S.gaugeInvNormOf_eq_of_matrixGaugeAction κ k hk
    (fun t ht => (contDiff_torus_slice (f := B) hB.1.2.1.1 ht).of_le (by simp))
    (fun t ht => (hEqB ht).symm) (fun t ht x => congrFun (hEqΨ t ht) x)

end YangMillsGlobal.Proofs

end
