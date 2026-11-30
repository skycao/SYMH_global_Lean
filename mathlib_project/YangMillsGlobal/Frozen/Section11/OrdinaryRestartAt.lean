/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `ordinaryRestartAt_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import YangMillsGlobal.Frozen.Section11.OrdinaryRestartAtCandidates
public import YangMillsGlobal.Frozen.Setting.YMHSetting

import YangMillsGlobal.Proofs.Section11.OrdinaryRestartAt

/-! # ordinaryRestartAt -/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The ordinary stopping-time packet (`defn:one_step_iteration_scheme`,
`pr:remainder_estimate`, `le:iteration_basic_bounds`,
`le:iteration_deterministic_bounds_mid_iteration`, `pr:expansion_iteration`,
`pr:expectation_one_step`, with the C3 projection of `le:tau_tail_bound`; L13451–13965;
approval A-036, decisions R-055 and R-056). -/
theorem ordinaryRestartAt (S : YMHSetting n 𝔤 V) : ordinaryRestartAt_candidates S :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Section11.ordinaryRestartAt S
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
