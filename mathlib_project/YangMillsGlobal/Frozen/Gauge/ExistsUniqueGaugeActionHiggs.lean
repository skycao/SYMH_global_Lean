/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `existsUnique_isGaugeActionHiggs_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionHiggs
import YangMillsGlobal.Proofs.Gauge.ExistsUniqueGaugeActionHiggs

/-!
# The action of 𝒢_{1−κ} on 𝒞^{−κ}_x Higgs fields is well defined (frozen statement)

Source: `Yang-Mills_Global.tex` L15678–15682; R-014.
Approval: `formalization/RULINGS.md#A-007`.
-/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The action of 𝒢_{1−κ} on 𝒞^{−κ}_x Higgs fields is well defined (L15678–15682). -/
theorem existsUnique_isGaugeActionHiggs (S : YMHSetting n 𝔤 V) {κ : ℝ} {g : Torus2 → S.G}
    {Φ : TestDual V} (hg : IsHolderGauge S (1 - κ) g) (hΦ : Φ ∈ negHolderSpace (-κ)) :
    ∃! Ψ : TestDual V, IsGaugeActionHiggs S κ g Φ Ψ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.existsUnique_isGaugeActionHiggs S hg hΦ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
