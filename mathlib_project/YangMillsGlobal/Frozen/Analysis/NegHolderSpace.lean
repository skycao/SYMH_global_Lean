/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `negHolderSpace_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import YangMillsGlobal.Frozen.Analysis.IsDistribution
public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.Frozen.Analysis.NegHolderNorm
public import YangMillsGlobal.Frozen.Analysis.TestDual
public import YangMillsGlobal.Frozen.Setting.TorusProj

/-!
# Hölder spaces 𝒞^α_x of negative regularity (frozen)

Source: `Yang-Mills_Global.tex` L3413–3415 (`def:Holder-space`), α < 0.
Approval: `formalization/RULINGS.md#A-004`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

/-- 𝒞^α_x(𝕋², E) for α < 0 (L3415): the closure of C^∞_x in the 𝒞^α norm, i.e. distributions
that are 𝒞^α-limits of smooth functions. Empty for α ≥ 0 (see `negHolderNorm`). -/
def negHolderSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (α : ℝ) :
    Set (TestDual E) :=
  {u | IsDistribution u ∧ ∃ (f : ℕ → Torus2 → E) (v : ℕ → TestDual E),
    (∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n ∘ torusProj) ∧ IsRepresentedBy (v n) (f n)) ∧
    Filter.Tendsto (fun n => negHolderNorm α (u - v n)) Filter.atTop (𝓝 0)}

end YangMillsGlobal

end
