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

/-! # Ordered covariant space-time derivatives -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The ordered space-time covariant derivative ∇^{α₁} ⋯ ∇^{α_k} φ (L2552–2554; Q5): the head
acts last (as `covariantDerivativeWord`); ∇⁰ = ∂_t is the plain time derivative, taken within
(0, T] (one-sided at T); ∇^i = ∇_{B(t),i} via the frozen `covD` with action `act` (`yAct S` on Y,
`S.bracket` or ρ_* on a component, Q5). Only t ∈ (0, T] matter. -/
noncomputable def spaceTimeDerivativeWord (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T : ℝ) (φ : ℝ → Torus2 → E) :
    List (Option (Fin 2)) → ℝ → Torus2 → E
  | [] => φ
  | none :: w => fun t x =>
      derivWithin (fun s => spaceTimeDerivativeWord act B T φ w s x) (Ioc 0 T) t
  | some i :: w => fun t => covD act (B t) i (spaceTimeDerivativeWord act B T φ w t)

end YangMillsGlobal

end
