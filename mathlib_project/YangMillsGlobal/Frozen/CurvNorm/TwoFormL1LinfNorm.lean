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

/-! # Integrated spatial supremum norm of a two-form -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {W : Type*} [NormedAddCommGroup W]

/-- ‖G‖_{L¹_t L^∞_x(I)} := ∫_{s₀}^{t₀} sup_x |G(t, x)| dt for I = [s₀, t₀], in [0, ∞], with the
two-form norm (L2606) and the genuine supremum over 𝕋² (as in `GaugeInvNormOf`). -/
noncomputable def twoFormL1LinfNorm (G : ℝ → Torus2 → Fin 2 → Fin 2 → W) (s₀ t₀ : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Icc s₀ t₀, ⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (G t x))

end YangMillsGlobal

end
