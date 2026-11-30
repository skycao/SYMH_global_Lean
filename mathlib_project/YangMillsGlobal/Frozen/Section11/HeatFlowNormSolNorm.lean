/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `heatFlowNormSolNorm_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import YangMillsGlobal.Frozen.Section11.HeatFlowNormSolNormCandidate
public import YangMillsGlobal.Frozen.Setting.YMHSetting

import YangMillsGlobal.Proofs.Section11.HeatFlowNormSolNorm

/-! # heatFlowNormSolNorm -/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The full-range dyadic projection estimates (`le:heat_flow_norm_sol_norm`,
L13557–13569; approval A-036, decision R-057). -/
theorem heatFlowNormSolNorm (S : YMHSetting n 𝔤 V) : heat_flow_norm_sol_norm_candidate S :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Section11.heatFlowNormSolNorm S
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
