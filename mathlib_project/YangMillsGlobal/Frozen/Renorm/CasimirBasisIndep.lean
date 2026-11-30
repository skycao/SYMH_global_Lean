/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `casimir_basis_indep_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Renorm.CasimirGG
public import YangMillsGlobal.Frozen.Renorm.CasimirGV
public import YangMillsGlobal.Frozen.Renorm.CasimirVG
import YangMillsGlobal.Proofs.Renorm.CasimirBasisIndep

/-!
# The Casimir maps do not depend on the orthonormal bases (frozen statement)

Source: `Yang-Mills_Global.tex` L3303–3318 (`prelim:def-Casimir-induced`); R-027 Q4.
Approval: `formalization/RULINGS.md#A-012`.
-/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The three Casimir maps do not depend on the choice of the orthonormal bases (R-027 Q4). -/
theorem casimir_basis_indep (S : YMHSetting n 𝔤 V) {ι₁ ι₂ μ₁ μ₂ : Type*} [Fintype ι₁]
    [Fintype ι₂] [Fintype μ₁] [Fintype μ₂] (u₁ : OrthonormalBasis ι₁ ℝ 𝔤)
    (u₂ : OrthonormalBasis ι₂ ℝ 𝔤) (v₁ : OrthonormalBasis μ₁ ℝ V)
    (v₂ : OrthonormalBasis μ₂ ℝ V) :
    casimirGG S u₁ = casimirGG S u₂ ∧ casimirGV S v₁ = casimirGV S v₂ ∧
      casimirVG S u₁ = casimirVG S u₂ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.casimir_basis_indep S u₁ u₂ v₁ v₂
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
