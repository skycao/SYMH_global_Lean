/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `existsUnique_isCovHeatKernel_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
import YangMillsGlobal.Proofs.Heat.ExistsUniqueCovHeatKernel

/-!
# The covariant heat kernel 𝔭_B exists and is unique on 0 < s < t ≤ T (frozen statement)

Source: `Yang-Mills_Global.tex` L1440, L1453–1465; R-014, R-021 (4), (5).
Approval: `formalization/RULINGS.md#A-008`.
-/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The covariant heat kernel 𝔭_B on V-valued maps (act = ρ_*) exists and is unique on
0 < s < t ≤ T, for a Yang–Mills flow B smooth on (0, T] (L1440, L1453–1465; R-021 (4), (5)). -/
theorem existsUnique_isCovHeatKernel (S : YMHSetting n 𝔤 V) {T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hT : 0 < T) (hB : IsYMFlowOn S (Set.Ioc 0 T) B) :
    (∃ p, IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p) ∧
      ∀ p p', IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p' →
        ∀ (s : ℝ) (y : Torus2) (t : ℝ) (x : Torus2), 0 < s → s < t → t ≤ T →
          p s y t x = p' s y t x :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.existsUnique_isCovHeatKernel S hT hB
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
