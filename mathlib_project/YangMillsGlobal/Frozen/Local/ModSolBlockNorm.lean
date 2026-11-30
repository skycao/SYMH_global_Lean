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
public import YangMillsGlobal.Frozen.Local.SpaceTimeWords
public import YangMillsGlobal.Frozen.Local.SpaceTimeDerivativeWord
public import YangMillsGlobal.Frozen.Local.SolBlockNorm
public import YangMillsGlobal.Frozen.Local.TimeRegLrENorm

/-! # The modified solution norm for one dyadic block -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- ‖φ_M‖_{S̃_M^α} := ‖φ_M‖_{S_M^α} + sup_{−1≤a≤α} max_{0≤m≤10} M^{−a+α−m}
‖∇^{(m)}_{t,x} φ_M‖_{C_t^{a/2} L_x^r} (`local:def-modified-solution-space`, L8271–8281), with
r = `rOf ϰ` (L8281, L2509) and Σ over words of parabolic order m (Q5). The temporal norm is
`timeRegLrENorm` (`def:temporal-regularity-space`, L3567–3581: the primitive branch for a/2 < 0,
the supremum norm at a/2 = 0, the true Hölder norm for a/2 > 0), so the definition is
junk-safe for every α. The source's α ∈ (−1, 0) is a theorem hypothesis; there every a/2 lies in
[−1/2, 0) and only the primitive branch occurs. That primitive branch is ⊤ unless the word is
measurable and integrable in time; for B smooth on (0, T] × 𝕋² and the first summand finite this
holds, and the primitives are the genuine ones. -/
noncomputable def modSolBlockNorm (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (ϰ T α M : ℝ) (φ : ℝ → Torus2 → E) : ℝ≥0∞ :=
  solBlockNorm act B T α 0 M φ +
    ⨆ a ∈ Icc (-1 : ℝ) α, ⨆ m : Fin 11, ENNReal.ofReal (M ^ (-a + α - (m : ℕ))) *
      ((spaceTimeWords m).map fun w =>
        timeRegLrENorm T (a / 2) (ENNReal.ofReal (rOf ϰ))
          (spaceTimeDerivativeWord act B T φ w)).sum

end YangMillsGlobal

end
