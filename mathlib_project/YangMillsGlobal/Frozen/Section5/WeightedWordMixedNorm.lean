/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `weightedWordMixedNorm_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import YangMillsGlobal.Frozen.CurvNorm.CovariantDerivativeWord

/-! # Weighted mixed norm of a single covariant derivative word -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace YangMillsGlobal

variable {𝔤 : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Weighted mixed norm ‖weight · ∇^w u‖_{Lᵖ_t L^q_x} of one ordered spatial derivative word
on (0, T] (L2540–2545, L6733–6736). The time face t = 0 is null. -/
noncomputable def weightedWordMixedNorm (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T : ℝ) (p q : ℝ≥0∞)
    (weight : ℝ → ℝ) (u : ℝ → Torus2 → E) (w : List (Fin 2)) : ℝ≥0∞ :=
  eLpNorm (fun t =>
    (eLpNorm (fun x => weight t • covariantDerivativeWord act (B t) (u t) w x)
      q volume)) p (volume.restrict (Ioc 0 T))

end YangMillsGlobal

end
