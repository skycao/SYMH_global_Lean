/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionHiggs
import YangMillsGlobal.Gauge.HiggsActionLimit

/-!
# Provider for the frozen anchor `existsUnique_isGaugeActionHiggs_v1`

This module proves `YangMillsGlobal.Proofs.existsUnique_isGaugeActionHiggs`, the exact
statement of the frozen anchor `YangMillsGlobal.existsUnique_isGaugeActionHiggs`
(`YangMillsGlobal/Frozen/Gauge/ExistsUniqueGaugeActionHiggs.lean`, source L15678–15682).

QUARANTINED while the anchor is `DRAFT_SORRY`: no module other than the frozen
anchor may import this module or mention its export.
-/

public section

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The action of a Hölder gauge on a little negative Hölder Higgs field is well defined. -/
theorem existsUnique_isGaugeActionHiggs (S : YMHSetting n 𝔤 V) {κ : ℝ} {g : Torus2 → S.G}
    {Φ : TestDual V} (hg : IsHolderGauge S (1 - κ) g) (hΦ : Φ ∈ negHolderSpace (-κ)) :
    ∃! Ψ : TestDual V, IsGaugeActionHiggs S κ g Φ Ψ :=
  existsUnique_isGaugeActionHiggs_of_multiplier S hg hΦ

end YangMillsGlobal.Proofs

end
