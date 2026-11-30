/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `gaugeInvNorm_wellDefined_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionConn
public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionHiggs
public import YangMillsGlobal.Frozen.Initial.InitialClass
public import YangMillsGlobal.Frozen.InvNorm.GaugeInvNormOf
public import YangMillsGlobal.Frozen.InvNorm.IsGaugeInvNormWitness
import YangMillsGlobal.Proofs.InvNorm.GaugeInvNormWellDefined

/-!
# The gauge-invariant norm is well defined (frozen statement)

Source: `Yang-Mills_Global.tex` L6622–6624 (`lemma:invnorm-well-def`), L1662–1676; R-024 (3), (4).
Approval: `formalization/RULINGS.md#A-011`.
-/

public section

open scoped ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The gauge-invariant norm is well defined (`lemma:invnorm-well-def`, L6622–6624, combined with
`remark:initial-class-time`, L1662–1676; R-024 (3), (4)): for A₀ ∈ 𝒞^{−κ}_x(𝕋², 𝔤²) and
Φ₀ ∈ 𝒞^{−κ}_x(𝕋², V), 0 < κ < 1/2, a witness exists, and any two witnesses give the same value
of the quantity in `main:eq-invnorm`. -/
theorem gaugeInvNorm_wellDefined (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    {A₀ : TestDual (OneFormVal 𝔤)} {Φ₀ : TestDual V} (hA₀ : A₀ ∈ negHolderSpace (-κ))
    (hΦ₀ : Φ₀ ∈ negHolderSpace (-κ)) :
    (∃ g A Φ B Ψ, IsGaugeInvNormWitness S κ A₀ Φ₀ g A Φ B Ψ) ∧
      ∀ g A Φ B Ψ g' A' Φ' B' Ψ', IsGaugeInvNormWitness S κ A₀ Φ₀ g A Φ B Ψ →
        IsGaugeInvNormWitness S κ A₀ Φ₀ g' A' Φ' B' Ψ' →
        gaugeInvNormOf S κ B Ψ = gaugeInvNormOf S κ B' Ψ' :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.gaugeInvNorm_wellDefined S hκ hκ' hA₀ hΦ₀
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
