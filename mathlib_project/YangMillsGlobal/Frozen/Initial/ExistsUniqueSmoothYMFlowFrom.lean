/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `existsUnique_isSmoothYMFlowFrom_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Initial.IsSmoothYMFlowFrom
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
import YangMillsGlobal.Proofs.Initial.ExistsUniqueSmoothYMFlowFrom

/-!
# The Yang–Mills gradient flow from smooth initial data exists and is unique (frozen statement)

Source: `Yang-Mills_Global.tex` L1095–1099, L1976, L1997; R-014, R-023 (3).
Approval: `formalization/RULINGS.md#A-010`.
-/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The Yang–Mills gradient flow with smooth initial data exists on [0, ∞) and is unique there
(the definite article in "the Yang–Mills gradient flow starting from A⁺", L1976, L1997; R-014,
R-023 (3)): for a smooth connection one-form A⁺ on 𝕋² there is a flow as in
`IsSmoothYMFlowFrom`, and any two such flows agree at all times t ≥ 0. -/
theorem existsUnique_isSmoothYMFlowFrom (S : YMHSetting n 𝔤 V) {A : Torus2 → OneFormVal 𝔤}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj)) :
    (∃ B, IsSmoothYMFlowFrom S A B) ∧
      ∀ B B', IsSmoothYMFlowFrom S A B → IsSmoothYMFlowFrom S A B' →
        ∀ t ∈ Set.Ici (0 : ℝ), B t = B' t :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.existsUnique_isSmoothYMFlowFrom S hA
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
