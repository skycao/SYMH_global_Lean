/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `timeScale2_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Setting.CovDivCurvature
public import YangMillsGlobal.Frozen.Initial.IsSmoothYMFlowFrom
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The time scale T^{(2)} (frozen)

Source: `Yang-Mills_Global.tex` L1994–1996 (`main:eq-time-step-2`); R-022 (10), R-023 (2), (3),
R-030 (1), (2), (7). Witness independence is the separate anchor `timeScale2_eq_v1`.
Approval: `formalization/RULINGS.md#A-015`.
-/

@[expose] public section

open scoped ENNReal
open MeasureTheory

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The time scale
T^{(2)}(A) := inf{t > 0 : 2‖∇_{B⁺}^* F_{B⁺}‖²_{L²_{t,x}([0,t])} ≥ ε₀ t^{−1} log(t^{−1})}
(`main:eq-time-step-2`, L1994–1996; R-030 Q1), where B⁺ is the Yang–Mills gradient flow from A
(R-022 (10), R-023 (2), (3)). B⁺ enters as a witness (R-030 Q7): the infimum over all B with
`IsSmoothYMFlowFrom S A B`, ⊤ when there is none; by `timeScale2_eq` it is the value at any such
flow. The norm of ∇_B^* F_B is the one-form norm (L2601). -/
noncomputable def timeScale2 (S : YMHSetting n 𝔤 V) (ε₀ : ℝ) (A : Torus2 → OneFormVal 𝔤) :
    ℝ≥0∞ :=
  ⨅ (B : ℝ → Torus2 → OneFormVal 𝔤) (_ : IsSmoothYMFlowFrom S A B),
    ⨅ (t : ℝ) (_ : 0 < t ∧ ENNReal.ofReal (ε₀ * t⁻¹ * Real.log t⁻¹) ≤
        2 * ∫⁻ s in Set.Icc (0 : ℝ) t, ∫⁻ x, ‖covDivCurvature S (B s) x‖ₑ ^ 2),
      ENNReal.ofReal t

end YangMillsGlobal

end
