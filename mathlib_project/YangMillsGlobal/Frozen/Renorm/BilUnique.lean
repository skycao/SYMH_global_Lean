/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `bil_unique_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Renorm.Bil
import YangMillsGlobal.Proofs.Renorm.BilUnique

/-!
# 𝐁 is uniquely determined by its defining relation (frozen statement)

Source: `Yang-Mills_Global.tex` L1108–1110 (`intro:eq-bil`); pre-approval audit F1.
Approval: `formalization/RULINGS.md#A-012`.
-/

public section

open scoped TensorProduct

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- 𝐁 is the only linear map V ⊗ V → 𝔤 with the defining relation of `intro:eq-bil`
("the linear map uniquely determined by the relation", L1108–1110; audit F1). -/
theorem bil_unique (S : YMHSetting n 𝔤 V) (L : V ⊗[ℝ] V →ₗ[ℝ] 𝔤)
    (hL : ∀ (u v : V) (h : 𝔤), inner ℝ (L (u ⊗ₜ[ℝ] v)) h = inner ℝ u (S.ρStar h v)) :
    L = bil S :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.bil_unique S L hL
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
