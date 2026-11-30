/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `isInitialClassFlow_unique_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Analysis.IsContNegHolderOn
public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.Setting.TwoFormNorm
import YangMillsGlobal.Proofs.Initial.IsInitialClassFlowUnique

/-!
# Uniqueness of the Yang–Mills flow of the initial class (frozen statement)

Source: `Yang-Mills_Global.tex` L6325–6331 (`lemma:ymgf-low-regularity-uniqueness`),
L1650–1658; R-022 (9). Approval: `formalization/RULINGS.md#A-009`.
-/

public section

open scoped Topology ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The Yang–Mills flow of the initial class is unique on (0, T]: two flows as in
`IsInitialClassFlow` with the same initial data A₀ agree at positive times
(`lemma:ymgf-low-regularity-uniqueness`, L6325–6331, whose ∇_B F_B bound is pointwise equivalent
in two dimensions to the ∇_B^* F_B bound of ℐ_T: (∇_B^* F_B)_1 = ∇_{B,2} (F_B)_{12} and
(∇_B^* F_B)_2 = −∇_{B,1} (F_B)_{12}; R-022 (9)). -/
theorem isInitialClassFlow_unique (S : YMHSetting n 𝔤 V) {κ T : ℝ}
    {A₀ : TestDual (OneFormVal 𝔤)} {B B' : ℝ → Torus2 → OneFormVal 𝔤} (hκ : 0 < κ)
    (hκ' : κ < 1 / 2) (hB : IsInitialClassFlow S κ T A₀ B)
    (hB' : IsInitialClassFlow S κ T A₀ B') :
    ∀ t ∈ Set.Ioc 0 T, B t = B' t :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.isInitialClassFlow_unique S hκ hκ' hB hB'
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
