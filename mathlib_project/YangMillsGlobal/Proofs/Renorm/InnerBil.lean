/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Renorm.Bil

/-!
# Provider for the frozen anchor `inner_bil_v1`

This module proves `YangMillsGlobal.Proofs.inner_bil`, the exact statement of the frozen anchor
`YangMillsGlobal.inner_bil` (`YangMillsGlobal/Frozen/Renorm/InnerBil.lean`, source L1108–1110):
𝐁 satisfies its defining relation, by unfolding the construction of `bil` (proof from the
pre-approval audit, F1).

Consumers should use the frozen export `YangMillsGlobal.inner_bil`, not this module.
-/

public section

open scoped TensorProduct

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem inner_bil (S : YMHSetting n 𝔤 V) (u v : V) (h : 𝔤) :
    inner ℝ (bil S (u ⊗ₜ[ℝ] v)) h = inner ℝ u (S.ρStar h v) := by
  simp [bil]

end YangMillsGlobal.Proofs

end
