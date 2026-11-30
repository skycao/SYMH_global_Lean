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

/-! # Smooth cutoffs for the dyadic time partition -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

/-- The class of cutoffs χ of `prelim:eq-chi-N` (L2485–2487; Q1): χ is smooth on ℝ with values in
[0, 1] on [0, ∞), `supp χ ⊆ [1/16, 16]`, and Σ_{N ∈ 2^ℕ₀} χ(N² t) = 1 for t ∈ (0, 1], dyadics
indexed by j : ℕ with N = 2^j (Q4). The last three conjuncts are literally #106's hypotheses
`hχ`, `hSupp`, `hPart` (`Stochastic/CylindricalTimeLocalization.lean`,
`Stochastic/CylindricalDyadicReconstruction.lean`). For t ∈ (0, 1] only finitely many terms of the
series are nonzero (support), so the `tsum` is a finite sum. Theorems quantify over χ in the
class; constants may depend on χ (Q1). The class is nonempty (proved in the companion module). -/
def dyadicCutoffClass : Set (ℝ → ℝ) :=
  {χ | ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) ∧
    Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 ∧
    ∀ u ∈ Ioc (0 : ℝ) 1, (∑' j : ℕ, χ (((2 : ℝ) ^ j) ^ 2 * u)) = 1}

end YangMillsGlobal

end
