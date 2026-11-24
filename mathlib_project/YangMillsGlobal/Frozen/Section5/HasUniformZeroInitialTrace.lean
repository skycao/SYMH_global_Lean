-- Frozen definition anchor `HasUniformZeroInitialTrace_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import YangMillsGlobal.Frozen.Setting.Torus2

@[expose] public section

open Filter Set
open scoped ENNReal Topology

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform right trace zero for the connection correction (L6709, L7741). Only positive
times enter, so the value of `u` at time zero is not used. -/
def HasUniformZeroInitialTrace (T : ℝ) (u : ℝ → Torus2 → E) : Prop :=
  Tendsto (fun t => ⨆ x : Torus2, ‖u t x‖ₑ) (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0)

end YangMillsGlobal

end
