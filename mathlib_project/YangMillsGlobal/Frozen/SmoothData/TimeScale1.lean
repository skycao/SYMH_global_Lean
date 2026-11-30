/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `timeScale1_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Setting.Curvature
public import YangMillsGlobal.Frozen.Setting.TwoFormNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# The time scale T^{(1)} (frozen)

Source: `Yang-Mills_Global.tex` L1988–1992 (`main:eq-time-step-1`); R-023 (1), R-027 (9),
R-030 (2), (3), (4). Approval: `formalization/RULINGS.md#A-015`.
-/

@[expose] public section

open scoped ENNReal
open MeasureTheory

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The time scale T^{(1)}(A, Φ) := min{ε₀‖F_A‖_{L²}^{−1} log(‖F_A‖_{L²} ∨ 2), ‖Φ‖_{L^r}^{−γ₀},
δ_step, ε₀} (`main:eq-time-step-1`, L1988–1992), in [0, ∞] (R-030 Q2). Following R-023 (1) and
R-030 Q3, the curvature term is ⊤ (it drops out of the minimum) when ‖F_A‖_{L²} = 0, and the L^r
term is ⊤ when ‖Φ‖_{L^r} = 0. Here `δ` is δ_step. -/
noncomputable def timeScale1 (S : YMHSetting n 𝔤 V) (ε₀ δ r γ₀ : ℝ)
    (A : Torus2 → OneFormVal 𝔤) (Φ : Torus2 → V) : ℝ≥0∞ :=
  min (if eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume = 0 then ⊤ else
      ENNReal.ofReal (ε₀ * ((eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume).toReal)⁻¹ *
        Real.log (max (eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume).toReal 2)))
    (min (if eLpNorm Φ (ENNReal.ofReal r) volume = 0 then ⊤ else
        eLpNorm Φ (ENNReal.ofReal r) volume ^ (-γ₀))
      (min (ENNReal.ofReal δ) (ENNReal.ofReal ε₀)))

end YangMillsGlobal

end
