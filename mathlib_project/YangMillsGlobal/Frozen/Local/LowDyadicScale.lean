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

/-! # Lowest dyadic scale for the solution norms -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

/-- N_lo := max {N ∈ 2^ℕ₀ : N ≤ (32T)^{−1/2}} (`local:eq-N-lo`, L7899–7902), as `sSup` of the
set. The source uses it for 0 < T ≤ 1/128 (L7895), where the set has a greatest element and
`lowDyadicScale T` is that element (`isGreatest_lowDyadicScale`, companion module); every
theorem assumes 0 < T ≤ 1/128. Values outside the source range: 1 for T ∈ (1/128, 1/32] (the
set is {1}), and 0 for T ≤ 0 or T > 1/32 (the set is empty, `sSup ∅ = 0`). Dyadic blocks are
indexed by j : ℕ, and "N ≥ N_lo" is `lowDyadicScale T ≤ 2 ^ j` (Q4). -/
noncomputable def lowDyadicScale (T : ℝ) : ℝ :=
  sSup {N : ℝ | N ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) ∧ N ≤ (32 * T) ^ (-(1 / 2 : ℝ))}

end YangMillsGlobal

end
