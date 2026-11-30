/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `negHolderNorm_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import YangMillsGlobal.Frozen.Analysis.HeatFlow
public import YangMillsGlobal.Frozen.Analysis.IsDistribution
public import YangMillsGlobal.Frozen.Analysis.TestDual

/-!
# The Hölder norm of negative regularity (frozen)

Source: `Yang-Mills_Global.tex` L3413–3415 (`def:Holder-space`), heat-flow form, α < 0.
Approval: `formalization/RULINGS.md#A-004`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

/-- The Besov–Hölder norm of negative regularity α < 0, in its heat-flow form
‖u‖_{𝒞^α} = sup_{t ∈ (0,1]} t^{−α/2} ‖e^{tΔ}u‖_{L^∞} (equivalent to the Littlewood–Paley
B^α_{∞,∞} norm for α < 0), with values in [0, ∞]. It is defined to be ∞ unless α < 0 and `u`
is a distribution, so that no junk value can make a non-distribution look small. -/
noncomputable def negHolderNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (α : ℝ)
    (u : TestDual E) : ℝ≥0∞ :=
  open Classical in
  if α < 0 ∧ IsDistribution u then
    ⨆ t ∈ Set.Ioc (0 : ℝ) 1, ⨆ x : Torus2, ENNReal.ofReal (t ^ (-α / 2)) * ‖heatFlow t u x‖ₑ
  else ⊤

end YangMillsGlobal

end
