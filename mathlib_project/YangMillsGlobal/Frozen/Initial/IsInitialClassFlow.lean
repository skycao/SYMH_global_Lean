/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `isInitialClassFlow_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Analysis.IsContNegHolderOn
public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.Setting.TwoFormNorm

/-!
# The flow part of the initial class ℐ_T (frozen)

Source: `Yang-Mills_Global.tex` L1652–1655 (`main:eq-initial-class`), L2601, L2606; R-022 (4).
Uniqueness of this flow is the separate anchor `isInitialClassFlow_unique_v1` (R-022 (9)).
Approval: `formalization/RULINGS.md#A-009`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The flow part of the initial class ℐ_T (L1652–1655; R-022 (4)): `B` is a Yang–Mills flow on
(0, T] with initial data A₀ ∈ 𝒞^{−κ}_x, with ‖t^{(1+κ)/2} F_B‖_{L^∞} < ∞ (two-form norm, L2606)
and ‖t^{(2+κ)/2} ∇_B^* F_B‖_{L^∞} < ∞ (one-form norm, L2601). -/
def IsInitialClassFlow (S : YMHSetting n 𝔤 V) (κ T : ℝ) (A₀ : TestDual (OneFormVal 𝔤))
    (B : ℝ → Torus2 → OneFormVal 𝔤) : Prop :=
  IsYMFlowFrom S κ T A₀ B ∧
    (∃ C : ℝ, ∀ t ∈ Set.Ioc 0 T, ∀ x : Torus2,
      t ^ ((1 + κ) / 2) * twoFormNorm (curvature S (B t) x) ≤ C) ∧
    ∃ C : ℝ, ∀ t ∈ Set.Ioc 0 T, ∀ x : Torus2,
      t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ C

end YangMillsGlobal

end
