-- Frozen definition anchor `gaugeMatrixTopology_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.Matrix.Normed
public import YangMillsGlobal.Frozen.Gauge.GaugeMatrixSpace

/-! # Entrywise topology of gauge matrices -/

public section

open scoped Matrix.Norms.Elementwise

namespace YangMillsGlobal

/-- The entrywise metric topology on gauge matrices. -/
noncomputable abbrev gaugeMatrixTopology (n : ℕ) : TopologicalSpace (GaugeMatrixSpace n) :=
  let m : MetricSpace (GaugeMatrixSpace n) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

end YangMillsGlobal

end
