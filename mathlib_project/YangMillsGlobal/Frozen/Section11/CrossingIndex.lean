/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- Frozen definition anchor `crossingIndex_v1`.
-- See frozen-anchors.json. Do not edit.

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Lattice.Nat

/-! # crossingIndex -/

public section

namespace YangMillsGlobal

/-- The crossing index `M_T = inf {m ≥ 1 : ∑_{k<m} τ_{k+1} ≥ T}` of
`prelim:prop-stopping-time` (L3851). On the event where no such `m` exists, which is null
under the hypotheses of `stopping_time_moment_bound`, the value is `sInf ∅ = 0`. -/
@[expose] noncomputable def crossingIndex {Ω : Type*} (τ : ℕ → Ω → ℝ) (T : ℝ) (ω : Ω) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ T ≤ ∑ k ∈ Finset.range m, τ (k + 1) ω}

end YangMillsGlobal

end
