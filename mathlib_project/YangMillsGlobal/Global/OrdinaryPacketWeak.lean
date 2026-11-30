/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryPacketCheck

import YangMillsGlobal.Global.OrdinaryCloseAndSelectFive

/-! # The ordinary stopping-time packet, option A -/

public section

namespace YangMillsGlobal

universe uLaw uConn uHiggs

variable {n : ℕ} {𝔤 : Type uConn} {V : Type uHiggs}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (#100; packet check). The concrete C5 theorem supplies the contract
for option A of the ordinary stopping-time packet. -/
theorem ordinaryRestartAtWeak_internal_thm (S : YMHSetting n 𝔤 V) :
    ordinaryRestartAt_candidates.{uConn, uHiggs, uLaw} S := by
  refine ordinaryRestartAtWeak_of_closeAndSelect_internal S ?_
  unfold closeAndSelectContract
  exact ordinaryCloseAndSelect_internal_thm.{uLaw, uConn, uHiggs} S

end YangMillsGlobal
