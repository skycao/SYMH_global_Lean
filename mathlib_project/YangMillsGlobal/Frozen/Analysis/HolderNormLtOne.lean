/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `holderNormLtOne_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.HolderNorm
public import YangMillsGlobal.Frozen.Setting.Torus2

/-!
# The Hölder norm for 0 < α < 1 (frozen)

Source: `Yang-Mills_Global.tex` L3414–3415 (`def:Holder-space`), 0 < α < 1.
Approval: `formalization/RULINGS.md#A-006`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

/-- The usual Hölder norm for 0 < α < 1: the supremum norm plus the α-Hölder seminorm.
It takes values in [0, ∞], and is ∞ outside this range of exponents. -/
noncomputable def holderNormLtOne {E : Type*} [NormedAddCommGroup E] (α : ℝ)
    (f : Torus2 → E) : ℝ≥0∞ :=
  open Classical in
  if 0 < α ∧ α < 1 then
    (⨆ x : Torus2, ‖f x‖ₑ) + eHolderNorm (Real.toNNReal α) f
  else ⊤

end YangMillsGlobal

end
