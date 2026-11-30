/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.Curvature
public import YangMillsGlobal.Frozen.Setting.TwoFormNorm
public import YangMillsGlobal.Frozen.Local.ParabolicOrder
public import YangMillsGlobal.Frozen.Local.SpaceTimeDerivativeWord

/-! # Covariant parabolic regularity through order ten -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The parabolic C¹⁰ class of the solution norms (author answer A1, replacing the ordinary C¹⁰
class of Q7), relative to the action `act` and background B: every space-time word w of
parabolic order ≤ 10 is continuous on (0, T] × 𝕋², and wherever a further letter is applied
within order 10 that derivative exists: for order(w) ≤ 8 the map s ↦ ∇^w φ(s, x) is
differentiable within (0, T] at every t ∈ (0, T] (the letter ∂_t, via `derivWithin`), and for
order(w) ≤ 9 the map τ ↦ ∇^w φ(t, x + τ e_i) is differentiable at 0 (the letter ∇_{B(t),i},
via `covD`). So every word in the norm is a genuine derivative, never a `deriv` junk value. -/
def IsParabolicC10On (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤) (T : ℝ)
    (φ : ℝ → Torus2 → E) : Prop :=
  ∀ w : List (Option (Fin 2)), parabolicOrder w ≤ 10 →
    ContinuousOn (Function.uncurry (spaceTimeDerivativeWord act B T φ w)) (Ioc 0 T ×ˢ univ) ∧
    (parabolicOrder w ≤ 8 → ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      DifferentiableWithinAt ℝ (fun s => spaceTimeDerivativeWord act B T φ w s x) (Ioc 0 T) t) ∧
    (parabolicOrder w ≤ 9 → ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2, ∀ i : Fin 2,
      DifferentiableAt ℝ (fun τ : ℝ =>
        spaceTimeDerivativeWord act B T φ w t (x + Pi.single i (τ : AddCircle (2 * Real.pi)))) 0)

end YangMillsGlobal

end
