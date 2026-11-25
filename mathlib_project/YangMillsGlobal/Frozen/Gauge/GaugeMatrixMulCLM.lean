-- Frozen definition anchor `gaugeMatrixMulCLM_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import YangMillsGlobal.Frozen.Gauge.GaugeMatrixSpace
public import YangMillsGlobal.Frozen.Gauge.GaugeMatrixTopology

/-! # gaugeMatrixMulCLM -/

public section

open scoped Matrix.Norms.Elementwise

namespace YangMillsGlobal

attribute [local instance] gaugeMatrixTopology

variable {n : ℕ}

/-- Matrix multiplication as a continuous bilinear map in the entrywise norm. -/
@[expose] noncomputable def gaugeMatrixMulCLM :
    GaugeMatrixSpace n →L[ℝ] GaugeMatrixSpace n →L[ℝ] GaugeMatrixSpace n :=
  (LinearMap.mul ℝ (GaugeMatrixSpace n)).toContinuousBilinearMap

end YangMillsGlobal

end
