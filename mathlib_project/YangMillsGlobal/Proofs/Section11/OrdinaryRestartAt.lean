/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Section11.OrdinaryRestartAtCandidates

import YangMillsGlobal.Global.OrdinaryPacketWeak

/-! # Proof of `ordinaryRestartAt` -/

public section

namespace YangMillsGlobal.Proofs.Section11

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Provider of the frozen anchor `ordinaryRestartAt_v1`. -/
theorem ordinaryRestartAt (S : YMHSetting n 𝔤 V) : ordinaryRestartAt_candidates S :=
  ordinaryRestartAtWeak_internal_thm S

end YangMillsGlobal.Proofs.Section11

end
