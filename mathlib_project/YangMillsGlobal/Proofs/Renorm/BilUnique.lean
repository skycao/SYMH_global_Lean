/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Renorm.Bil
import YangMillsGlobal.Frozen.Renorm.InnerBil

/-!
# Provider for the frozen anchor `bil_unique_v1`

This module proves `YangMillsGlobal.Proofs.bil_unique`, the exact statement of the frozen anchor
`YangMillsGlobal.bil_unique` (`YangMillsGlobal/Frozen/Renorm/BilUnique.lean`, source
L1108–1110): a linear map V ⊗ V → 𝔤 with the defining relation of 𝐁 agrees with `bil` on pure
tensors (`TensorProduct.ext'`), tested against every h ∈ 𝔤 (`ext_inner_right`), using the frozen
`YangMillsGlobal.inner_bil` (proof from the pre-approval audit, F1).

Consumers should use the frozen export `YangMillsGlobal.bil_unique`, not this module.
-/

public section

open scoped TensorProduct

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem bil_unique (S : YMHSetting n 𝔤 V) (L : V ⊗[ℝ] V →ₗ[ℝ] 𝔤)
    (hL : ∀ (u v : V) (h : 𝔤), inner ℝ (L (u ⊗ₜ[ℝ] v)) h = inner ℝ u (S.ρStar h v)) :
    L = bil S := by
  apply TensorProduct.ext'
  intro u v
  apply ext_inner_right ℝ
  intro h
  rw [hL, YangMillsGlobal.inner_bil]

end YangMillsGlobal.Proofs

end
