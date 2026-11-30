/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionConn
import YangMillsGlobal.Gauge.ConnectionActionLimit

/-!
# Provider for the frozen anchor `existsUnique_isGaugeActionConn_v1`

This module proves `YangMillsGlobal.Proofs.existsUnique_isGaugeActionConn`, the exact
statement of the frozen anchor `YangMillsGlobal.existsUnique_isGaugeActionConn`
(`YangMillsGlobal/Frozen/Gauge/ExistsUniqueGaugeActionConn.lean`, source
`intro:eq-gauge-transform`, L1073–1075).

QUARANTINED while the anchor is `DRAFT_SORRY`: no module other than the frozen
anchor may import this module or mention its export.
-/

public section

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The action of a Hölder gauge on a little negative Hölder connection is well defined. -/
theorem existsUnique_isGaugeActionConn (S : YMHSetting n 𝔤 V) {κ : ℝ} {g : Torus2 → S.G}
    {A : TestDual (OneFormVal 𝔤)} (hg : IsHolderGauge S (1 - κ) g)
    (hA : A ∈ negHolderSpace (-κ)) :
    ∃! B : TestDual (OneFormVal 𝔤), IsGaugeActionConn S κ g A B :=
  existsUnique_isGaugeActionConn_of_multiplier S hg hA

end YangMillsGlobal.Proofs

end
