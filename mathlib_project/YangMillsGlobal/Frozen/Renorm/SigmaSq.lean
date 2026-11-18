-- Frozen definition anchor `sigmaSq_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import YangMillsGlobal.Frozen.Renorm.RhoEps

/-!
# The renormalisation constant σ²_{ρ,ε} (frozen)

Source: `Yang-Mills_Global.tex` L1758–1761 (`main:eq-sigma-eps-Crho`); R-027 Q3.
Approval: `formalization/RULINGS.md#A-012`.
-/

@[expose] public section

namespace YangMillsGlobal

/-- σ²_{ρ,ε} := ∫_0^1 ρ_ε(t)² / (8πt) dt (`main:eq-sigma-eps-Crho`, L1761; R-027 Q3). -/
noncomputable def sigmaSq (ρ : ℝ → ℝ) (ε : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, rhoEps ρ ε t ^ 2 / (8 * Real.pi * t)

end YangMillsGlobal

end
