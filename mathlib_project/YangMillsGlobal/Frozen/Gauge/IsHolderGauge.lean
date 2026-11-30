/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `isHolderGauge_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.Matrix.Normed
public import YangMillsGlobal.Frozen.Analysis.HolderNormLtOne
public import YangMillsGlobal.Frozen.Gauge.IsSmoothGauge

/-!
# The little Hölder gauge group for 1/2 < α < 1 (frozen)

Source: `Yang-Mills_Global.tex` L1066–1067 (`intro:def-CG`); endpoint α = 1 deferred.
Approval: `formalization/RULINGS.md#A-006`.
-/

@[expose] public section

open scoped Topology ENNReal Matrix.Norms.Elementwise

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The little α-Hölder gauge group 𝒢_α for 1/2 < α < 1 (L1066–1067): the closure
of smooth G-valued maps in the ambient matrix Hölder norm. The approximants take values
in G; approximation by arbitrary matrix-valued smooth maps is not the definition. -/
def IsHolderGauge (S : YMHSetting n 𝔤 V) (α : ℝ) (g : Torus2 → S.G) : Prop :=
  1 / 2 < α ∧ α < 1 ∧ holderNormLtOne α (gaugeMatrix S g) < ⊤ ∧
    ∃ gseq : ℕ → Torus2 → S.G,
      (∀ k, IsSmoothGauge S (gseq k)) ∧
      Filter.Tendsto
        (fun k => holderNormLtOne α (gaugeMatrix S g - gaugeMatrix S (gseq k)))
        Filter.atTop (𝓝 0)

end YangMillsGlobal

end
