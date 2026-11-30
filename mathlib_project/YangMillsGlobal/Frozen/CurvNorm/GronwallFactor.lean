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
public import YangMillsGlobal.Frozen.CurvNorm.EnnrealExpMul
public import YangMillsGlobal.Frozen.CurvNorm.TwoFormL1LinfNorm

/-! # Gronwall factor from the integrated curvature norm -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {W : Type*} [NormedAddCommGroup W]

/-- Gr_I(C₀ G) := exp(C₀ ‖G‖_{L¹_t L^∞_x(I)}) for I = [s₀, t₀] (`notation:gronwall-loss`,
L4061–4067), in [0, ∞] and ⊤ when the norm is infinite. The constant multiplies the exponent:
the printed Gr_I(C₀F) = exp(‖C₀F‖_{L¹L^∞}) is this value for C₀ ≥ 0, and Gr_I(2C₀F_B),
Gr_I(4C₀F_B) (L12458, L13217) are `gronwallFactor (2 * C₀)`, `gronwallFactor (4 * C₀)`.
Gr_t is s₀ = 0, t₀ = t (L4065). Typical use: G = F_B, i.e. `fun t => curvature S (B t)`. -/
noncomputable def gronwallFactor (C₀ : ℝ) (G : ℝ → Torus2 → Fin 2 → Fin 2 → W)
    (s₀ t₀ : ℝ) : ℝ≥0∞ :=
  ennrealExpMul C₀ (twoFormL1LinfNorm G s₀ t₀)

end YangMillsGlobal

end
