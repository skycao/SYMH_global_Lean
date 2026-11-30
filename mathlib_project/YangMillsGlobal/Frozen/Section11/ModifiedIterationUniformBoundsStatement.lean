/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- Frozen definition anchor `modifiedIterationUniformBoundsStatement_v1`.
-- See frozen-anchors.json. Do not edit.

public import YangMillsGlobal.Frozen.Section11.ModifiedIterationStatement
public import YangMillsGlobal.Frozen.Section11.ModifiedOrdinaryCoefficientRows
public import YangMillsGlobal.Frozen.Section11.ModifiedIterationUniformAt

/-! # modifiedIterationUniformBoundsStatement -/

public section

namespace YangMillsGlobal

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- `prop:modified-iteration-uniform-bounds` (L14299–14310, L15305–15342),
with the ordinary coefficient rows on the same base. -/
@[expose] def modifiedIterationUniformBoundsStatement (S : YMHSetting n 𝔤 V) : Prop :=
  modifiedIterationStatement.{uLaw} S (ℝ × (ℝ → ℝ))
    (fun C₀ b L₀ z {_ _ _ _ _ _} [_] 𝓕 D k R P W =>
      modifiedOrdinaryCoefficientRows C₀ b.1 D k P 𝓕 W ∧
      modifiedIterationUniformAt D k R P W L₀ z b.2)

end YangMillsGlobal

end
