/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `cRho_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import YangMillsGlobal.Frozen.Renorm.RhoEps

/-!
# The renormalisation constant C_ρ (frozen)

Source: `Yang-Mills_Global.tex` L1758–1762 (`main:eq-sigma-eps-Crho`), L1775–1776; R-027 Q5.
Approval: `formalization/RULINGS.md#A-012`.
-/

@[expose] public section

namespace YangMillsGlobal

/-- C_ρ := ∫_0^∞ (∫_0^t ρ_ε(s) ds) ρ′_ε(t) / (8πt) dt (`main:eq-sigma-eps-Crho`, L1762), with
ρ′_ε the derivative of ρ_ε, defined literally with ε (R-027 Q5). -/
noncomputable def cRho (ρ : ℝ → ℝ) (ε : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ),
    (∫ s in (0 : ℝ)..t, rhoEps ρ ε s) * deriv (rhoEps ρ ε) t / (8 * Real.pi * t)

end YangMillsGlobal

end
