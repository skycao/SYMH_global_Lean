/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `covEnergy_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Setting.Curvature
public import YangMillsGlobal.Frozen.Setting.TwoFormNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# The monotone quantity 𝖤 of the global iteration (frozen)

Source: `Yang-Mills_Global.tex` L1965–1967 (`main:eq-covariant-energy`); R-027 (9), R-030 (2),
(4), (5). Approval: `formalization/RULINGS.md#A-015`.
-/

@[expose] public section

open scoped ENNReal
open MeasureTheory

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The monotone quantity 𝖤(A, Φ) := ‖F_A‖²_{L²_x} + ‖Φ‖_{L⁴_x}^{γ₁} + ‖Φ‖_{L^r_x}^{γ₂} + 10
(`main:eq-covariant-energy`, L1965–1967), in [0, ∞] (R-030 Q2). L^p norms are taken with respect
to the Lebesgue measure on 𝕋² (`volume`, total mass (2π)²), with the two-form norm of F_A (L2606)
and the norm of V (R-030 Q4). The parameters are explicit (R-027 (9), R-030 Q5); the theorems
take γ₂ = 3 and r = `rOf ϰ`. -/
noncomputable def covEnergy (S : YMHSetting n 𝔤 V) (r γ₁ γ₂ : ℝ)
    (A : Torus2 → OneFormVal 𝔤) (Φ : Torus2 → V) : ℝ≥0∞ :=
  eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume ^ 2 +
    eLpNorm Φ 4 volume ^ γ₁ + eLpNorm Φ (ENNReal.ofReal r) volume ^ γ₂ + 10

end YangMillsGlobal

end
