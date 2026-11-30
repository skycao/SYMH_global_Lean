/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- Frozen definition anchor `modifiedIterationConsumerEstimatesStatement_v1`.
-- See frozen-anchors.json. Do not edit.

public import YangMillsGlobal.Frozen.Section11.ModifiedIterationStatement
public import YangMillsGlobal.Frozen.Section11.ModifiedIterationConsumerBounds
public import YangMillsGlobal.Frozen.Section11.ModifiedOrdinaryCoefficientRows
public import YangMillsGlobal.Frozen.Section11.ModifiedIterationUniformAt
public import YangMillsGlobal.Frozen.Section11.ModifiedIterationStepBoundsAt
public import YangMillsGlobal.Frozen.Section11.ModifiedIterationInteriorRemainderAt

/-! # modifiedIterationConsumerEstimatesStatement -/

public section

namespace YangMillsGlobal

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Same-run statement for the conditional energy bounds of L14299–14310, the external
§11.3 step estimates in L14335–14370, L14449–14474, L14713–14719 and L14990–14994,
and the positive-slice remainder bound of L9228–9232 used in §11.4.
The coefficient witnesses at each cap are shared by the whole mollifier class. -/
@[expose] def modifiedIterationConsumerEstimatesStatement (S : YMHSetting n 𝔤 V) : Prop :=
  modifiedIterationStatement.{uLaw} S ModifiedIterationConsumerBounds
    (fun C₀ b L₀ z {_ _ _ _ _ _} [_] 𝓕 D k R P W =>
      modifiedOrdinaryCoefficientRows C₀ b.ordinaryStep D k P 𝓕 W ∧
      modifiedIterationUniformAt D k R P W L₀ z b.uniform ∧
      modifiedIterationStepBoundsAt D k R P W b.tail b.basic b.linear b.level ∧
      modifiedIterationInteriorRemainderAt D R P W b.remainder)

end YangMillsGlobal

end
