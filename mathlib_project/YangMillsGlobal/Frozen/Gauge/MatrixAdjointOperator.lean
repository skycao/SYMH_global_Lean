/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `matrixAdjointOperator_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Gauge.GaugeMatrixMulCLM
public import YangMillsGlobal.Frozen.Gauge.GaugeMatrixTopology
public import YangMillsGlobal.Frozen.Gauge.MatrixRightLieOperator
public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-! # YMHSetting.matrixAdjointOperator -/

public section

open scoped Matrix.Norms.Elementwise

namespace YangMillsGlobal

attribute [local instance] gaugeMatrixTopology

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace YMHSetting

variable (S : YMHSetting n 𝔤 V)

/-- The adjoint action of a gauge element, as a continuous linear map. -/
@[expose] noncomputable def matrixAdjointOperator (g : S.G) : 𝔤 →L[ℝ] 𝔤 :=
  (S.matrixRightLieOperator (g⁻¹).1).comp
    ((gaugeMatrixMulCLM g.1).comp S.ι.toContinuousLinearMap)

end YMHSetting

end YangMillsGlobal

end
