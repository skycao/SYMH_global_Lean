/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `isSmoothGauge_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import YangMillsGlobal.Frozen.Gauge.GaugeMatrix
public import YangMillsGlobal.Frozen.Setting.TorusProj

/-!
# The smooth gauge group (frozen)

Source: `Yang-Mills_Global.tex` L1066 (`intro:def-CG`), with R-012/R-013.
Approval: `formalization/RULINGS.md#A-006`.
-/

@[expose] public section

open scoped Topology ENNReal Matrix.Norms.Elementwise

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The smooth gauge group 𝒢 (L1066), expressed as a predicate on G-valued maps.
Smoothness is tested on the periodic lift to ℝ², as in R-013. -/
def IsSmoothGauge (S : YMHSetting n 𝔤 V) (g : Torus2 → S.G) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (gaugeMatrix S g ∘ torusProj)

end YangMillsGlobal

end
