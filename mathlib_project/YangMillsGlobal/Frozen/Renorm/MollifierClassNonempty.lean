/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `mollifierClass_nonempty_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Renorm.MollifierClass
import YangMillsGlobal.Proofs.Renorm.MollifierClassNonempty

/-!
# The class 𝒫 is nonempty (frozen statement)

Source: `Yang-Mills_Global.tex` L1679–1685; R-008, R-027 Q2.
Approval: `formalization/RULINGS.md#A-012`.
-/

public section

namespace YangMillsGlobal

/-- 𝒫 is nonempty (R-027 Q2), so that "for every ρ ∈ 𝒫" in item (i) of the main theorems
(R-008) is not vacuous. -/
theorem mollifierClass_nonempty : mollifierClass.Nonempty :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.mollifierClass_nonempty
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
