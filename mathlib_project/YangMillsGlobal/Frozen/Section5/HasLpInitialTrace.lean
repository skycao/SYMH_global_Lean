/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `HasLpInitialTrace_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import YangMillsGlobal.Frozen.Setting.Torus2

/-! # Right limits in spatial Lᵖ at the initial time -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

section Traces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lʳ right trace for the initial datum of the large Higgs component or of the regular
linear Higgs part (L6748–6749, L6815–6816, L7033–7040). -/
def HasLpInitialTrace (r T : ℝ) (u : ℝ → Torus2 → E) (u₀ : Torus2 → E) : Prop :=
  MemLp u₀ (ENNReal.ofReal r) volume ∧
    Tendsto (fun t => eLpNorm (u t - u₀) (ENNReal.ofReal r) volume)
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0)

end Traces

end YangMillsGlobal

end
