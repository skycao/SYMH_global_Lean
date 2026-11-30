/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `isSmoothYMFlowFrom_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn

/-!
# The Yang–Mills gradient flow from smooth initial data (frozen)

Source: `Yang-Mills_Global.tex` L1095–1099, L1976, L1997, L13367; R-022 (10), R-023 (2), (3).
Existence and uniqueness on [0, ∞) are the separate anchor `existsUnique_isSmoothYMFlowFrom_v1`
(R-014). Approval: `formalization/RULINGS.md#A-010`.
-/

@[expose] public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- `B` is the Yang–Mills gradient flow with smooth initial data A⁺ (B⁺ of L1976, L1997;
Ψ_s(A⁺) = B(s) in `defn:covariant_Holder_global`, L13367; R-022 (10), R-023 (2), (3)): `B` is a
smooth Yang–Mills flow ∂_t B = −∇_B^* F_B on [0, ∞) × 𝕋² (`IsYMFlowOn`) with B(0) = A⁺. -/
def IsSmoothYMFlowFrom (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    (B : ℝ → Torus2 → OneFormVal 𝔤) : Prop :=
  IsYMFlowOn S (Set.Ici 0) B ∧ B 0 = A

end YangMillsGlobal

end
