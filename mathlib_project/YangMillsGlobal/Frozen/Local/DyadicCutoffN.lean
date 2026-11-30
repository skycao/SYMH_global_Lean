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

/-! # Rescaling a cutoff to a dyadic time band -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

/-- χ_N(u) := χ(N² u) (`prelim:eq-chi-N`, L2488–2489), for every real N; the dyadic blocks
use N = 2^j (Q4). Same expression as in #106's `lagLocalizedCovariantHeatKernel`. -/
noncomputable def dyadicCutoffN (χ : ℝ → ℝ) (N u : ℝ) : ℝ :=
  χ (N ^ 2 * u)

end YangMillsGlobal

end
