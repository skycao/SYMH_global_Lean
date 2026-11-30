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

/-! # Temporal Hölder norms with spatial Lʳ values -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- ‖g‖_{C^γ_t L^r_x([0,T])} in [0, ∞] for γ ∈ (0, 1]: sup_t ‖g(t)‖_{L^r} plus the γ-Hölder
seminorm sup_{0≤s<t≤T} ‖g(t) − g(s)‖_{L^r}/(t − s)^γ (`def:temporal-regularity-space`
L3567–3581, as `timeHolderNorm` with the L^r_x(𝕋²)-norm taken pointwise in t; r ∈ [1, ∞] as an
`ℝ≥0∞`, so r = ∞ is included). -/
noncomputable def timeHolderLrENorm (T γ : ℝ) (r : ℝ≥0∞) (g : ℝ → Torus2 → E) : ℝ≥0∞ :=
  (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (g t) r volume) +
    ⨆ s ∈ Icc (0 : ℝ) T, ⨆ t ∈ Ioc s T,
      eLpNorm (g t - g s) r volume / ENNReal.ofReal ((t - s) ^ γ)

end YangMillsGlobal

end
