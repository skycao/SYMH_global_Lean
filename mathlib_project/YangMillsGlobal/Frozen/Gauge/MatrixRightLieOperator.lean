/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `matrixRightLieOperator_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import YangMillsGlobal.Frozen.Gauge.GaugeMatrixTopology
public import YangMillsGlobal.Frozen.Gauge.IotaLeftInverse
public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-! # YMHSetting.matrixRightLieOperator -/

public section

open scoped Matrix.Norms.Elementwise

namespace YangMillsGlobal

attribute [local instance] gaugeMatrixTopology

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace YMHSetting

variable (S : YMHSetting n 𝔤 V)

/-- Right multiplication in the ambient matrices followed by the Lie algebra retraction. -/
@[expose] noncomputable def matrixRightLieOperator (A : GaugeMatrixSpace n) :
    GaugeMatrixSpace n →L[ℝ] 𝔤 :=
  S.iotaLeftInverse.comp ((LinearMap.mul ℝ (GaugeMatrixSpace n)).flip.toContinuousBilinearMap A)

end YMHSetting

end YangMillsGlobal

end
