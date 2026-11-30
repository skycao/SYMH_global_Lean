/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `covariantHeatJetOrderTwoNormCurv_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagationCurv
public import YangMillsGlobal.Frozen.Initial.CovariantHeatJetOrderTwoNormOf

/-! # covariantHeatJetOrderTwoNormCurv -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The order-two covariant Hölder quantity of the datum. On the uniqueness
domain it is the order-two norm of the unique positive-time propagation. -/
@[expose] noncomputable def covariantHeatJetOrderTwoNormCurv (S : YMHSetting n 𝔤 V)
    (κ α T : ℝ) (B : ℝ → Torus2 → OneFormVal 𝔤) (u₀ : TestDual (OneFormVal 𝔤)) : ℝ≥0∞ :=
  ⨅ v : ℝ → Torus2 → OneFormVal 𝔤, ⨅ _ : IsCovHeatPropagationCurv S S.bracket κ T B u₀ v,
    covariantHeatJetOrderTwoNormOf S α T B v

end YangMillsGlobal

end
