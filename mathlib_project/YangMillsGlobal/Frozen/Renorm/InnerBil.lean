/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `inner_bil_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Renorm.Bil
import YangMillsGlobal.Proofs.Renorm.InnerBil

/-!
# 𝐁 satisfies its defining relation (frozen statement)

Source: `Yang-Mills_Global.tex` L1108–1110 (`intro:eq-bil`); pre-approval audit F1.
Approval: `formalization/RULINGS.md#A-012`.
-/

public section

open scoped TensorProduct

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- 𝐁 satisfies the defining relation ⟨𝐁(u ⊗ v), h⟩_𝔤 = ⟨u, ρ_*(h) v⟩_V of `intro:eq-bil`
(L1108–1110; audit F1). -/
theorem inner_bil (S : YMHSetting n 𝔤 V) (u v : V) (h : 𝔤) :
    inner ℝ (bil S (u ⊗ₜ[ℝ] v)) h = inner ℝ u (S.ρStar h v) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.inner_bil S u v h
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
