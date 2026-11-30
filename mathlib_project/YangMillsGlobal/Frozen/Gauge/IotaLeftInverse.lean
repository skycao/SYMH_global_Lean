/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `iotaLeftInverse_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import YangMillsGlobal.Frozen.Gauge.GaugeMatrixSpace
public import YangMillsGlobal.Frozen.Gauge.GaugeMatrixTopology
public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-! # YMHSetting.iotaLeftInverse -/

public section

open scoped Matrix.Norms.Elementwise

namespace YangMillsGlobal

attribute [local instance] gaugeMatrixTopology

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace YMHSetting

variable (S : YMHSetting n 𝔤 V)

/-- A continuous linear left inverse to the embedded Lie algebra. -/
@[expose] noncomputable def iotaLeftInverse : GaugeMatrixSpace n →L[ℝ] 𝔤 :=
  let h := S.ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr S.ι_injective)
  (Classical.choose h).toContinuousLinearMap

end YMHSetting

end YangMillsGlobal

end
