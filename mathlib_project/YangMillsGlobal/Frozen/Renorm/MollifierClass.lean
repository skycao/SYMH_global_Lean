/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `mollifierClass_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# The class 𝒫 of cutoff functions (frozen)

Source: `Yang-Mills_Global.tex` L1679–1685 (`main:eq-mcP`); R-027 Q1, Q2.
Approval: `formalization/RULINGS.md#A-012`.
-/

@[expose] public section

namespace YangMillsGlobal

/-- The set 𝒫 of cutoff functions (`main:eq-mcP`, L1679–1685), with C_𝒫 = 1000! (L1679;
R-027 Q2). Following R-027 Q1, ρ is a smooth function on all of ℝ and the conditions are imposed
on [0, ∞) only: ρ takes values in [0, 1] there, ρ = 0 on [0, 1], ρ′ ≥ 0 on [1, 2], ρ = 1 on
[2, ∞), and sup_{t ≥ 0} |ρ^{(k)}(t)| ≤ C_𝒫 for 0 ≤ k ≤ 20. -/
def mollifierClass : Set (ℝ → ℝ) :=
  {ρ | ContDiff ℝ (⊤ : ℕ∞) ρ ∧ (∀ t ∈ Set.Ici (0 : ℝ), ρ t ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ρ t = 0) ∧ (∀ t ∈ Set.Icc (1 : ℝ) 2, 0 ≤ deriv ρ t) ∧
    (∀ t ∈ Set.Ici (2 : ℝ), ρ t = 1) ∧
    ∀ k ≤ 20, ∀ t ∈ Set.Ici (0 : ℝ), |iteratedDeriv k ρ t| ≤ (Nat.factorial 1000 : ℝ)}

end YangMillsGlobal

end
