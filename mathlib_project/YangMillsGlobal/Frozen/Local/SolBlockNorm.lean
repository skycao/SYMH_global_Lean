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
public import YangMillsGlobal.Frozen.Local.IsParabolicC10On
public import YangMillsGlobal.Frozen.Local.WeightedSpaceTimeSup

/-! # The solution norm for one dyadic block -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
/-- ‖φ_M‖_{S_M^{α,η}([0,T])} := max_{0≤m≤10} M^{α−m} ‖t^{−η/2} ∇^{(m)}_{t,x} φ_M‖_{L^∞}
(`local:def-solution-space`, L8247–8253), in [0, ∞], and ⊤ unless φ_M is in the parabolic
C¹⁰ class on (0, T] × 𝕋² (Q7 as amended by A1, `IsParabolicC10On`). Defined for all real α, η,
M; the source's η ≤ 0, M ∈ 2^ℕ₀, M ≥ N_lo are theorem hypotheses. Generic in the value space:
`act = yAct S` for Y, `S.bracket`/ρ_* for the components Y^{(a)} (L8261). S_M^α is `η = 0`. -/
noncomputable def solBlockNorm (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T α η M : ℝ) (φ : ℝ → Torus2 → E) : ℝ≥0∞ :=
  if IsParabolicC10On act B T φ then
    ⨆ m : Fin 11, ENNReal.ofReal (M ^ (α - (m : ℕ))) * weightedSpaceTimeSup act B T η φ m
  else ⊤

end YangMillsGlobal

end
