/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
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
