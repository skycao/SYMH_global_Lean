/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `existsUnique_isGaugeActionConn_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionConn
import YangMillsGlobal.Proofs.Gauge.ExistsUniqueGaugeActionConn

/-!
# The action of 𝒢_{1−κ} on 𝒞^{−κ}_x connection one-forms is well defined (frozen statement)

Source: `Yang-Mills_Global.tex` L1073–1075 (`intro:eq-gauge-transform`); R-014.
Approval: `formalization/RULINGS.md#A-007`.
-/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The action of 𝒢_{1−κ} on 𝒞^{−κ}_x connection one-forms is well defined (L1073–1075). -/
theorem existsUnique_isGaugeActionConn (S : YMHSetting n 𝔤 V) {κ : ℝ} {g : Torus2 → S.G}
    {A : TestDual (OneFormVal 𝔤)} (hg : IsHolderGauge S (1 - κ) g)
    (hA : A ∈ negHolderSpace (-κ)) :
    ∃! B : TestDual (OneFormVal 𝔤), IsGaugeActionConn S κ g A B :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.existsUnique_isGaugeActionConn S hg hA
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
