/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `noiseConn_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Analysis.TestDual
public import YangMillsGlobal.Frozen.Noise.NoiseSpace

/-!
# The 𝔤²-part of the noise (frozen)

Source: `Yang-Mills_Global.tex` L1108, L9250–9258 (𝒴 = 𝔤² ⊕ V); R-018 D1, R-028 (5).
Approval: `formalization/RULINGS.md#A-013`.
-/

@[expose] public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The 𝔤²-part of a 𝒴-valued distribution, 𝒴 = 𝔤² ⊕ V (R-018 D1, R-028 (5)). -/
noncomputable def noiseConn (u : TestDual (NoiseSpace 𝔤 V)) : TestDual (OneFormVal 𝔤) :=
  (LinearMap.fst ℝ (OneFormVal 𝔤) V ∘ₗ (WithLp.linearEquiv 2 ℝ (OneFormVal 𝔤 × V)).toLinearMap)
    ∘ₗ u

end YangMillsGlobal

end
