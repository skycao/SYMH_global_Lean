/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `modifiedIterationUniformBounds_v1`.
-- See frozen-anchors.json. Do not edit.

public import YangMillsGlobal.Frozen.Section11.ModifiedIterationUniformBoundsStatement

import YangMillsGlobal.Proofs.Section11.ModifiedIterationUniformBounds

/-! # modifiedIterationUniformBounds -/

public section

namespace YangMillsGlobal

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Uniform moments of the modified stopped scheme
(`prop:modified-iteration-uniform-bounds`, L14299–14310, L15305–15342), with
the ordinary coefficient bounds on the same preparation. -/
theorem modifiedIterationUniformBounds (S : YMHSetting n 𝔤 V) :
    modifiedIterationUniformBoundsStatement.{uLaw} S :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Section11.modifiedIterationUniformBounds S
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
