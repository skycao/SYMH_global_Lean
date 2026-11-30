/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `modifiedIterationConsumerEstimates_v1`.
-- See frozen-anchors.json. Do not edit.

public import YangMillsGlobal.Frozen.Section11.ModifiedIterationConsumerEstimatesStatement

import YangMillsGlobal.Proofs.Section11.ModifiedIterationConsumerEstimates

/-! # modifiedIterationConsumerEstimates -/

public section

namespace YangMillsGlobal

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The #98 bounds used by the hard global theorem and the deterministic-time estimates,
on every lawful run for one choice of the modified maps (L14299–14310, L14335–14370,
L14449–14474, L14713–14719 and L14990–14994, and L9228–9232 as used in §11.4). -/
theorem modifiedIterationConsumerEstimates (S : YMHSetting n 𝔤 V) :
    modifiedIterationConsumerEstimatesStatement.{uLaw} S :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Section11.modifiedIterationConsumerEstimates S
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
