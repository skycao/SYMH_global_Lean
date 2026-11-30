/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `isYMFlowFrom_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Analysis.IsContNegHolderOn
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn

/-!
# Yang–Mills gradient flow from 𝒞^{−κ}_x initial data (frozen)

Source: `Yang-Mills_Global.tex` L1095–1099, L1652–1653 (`main:eq-initial-class`); R-022 (3), (5).
Approval: `formalization/RULINGS.md#A-009`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- `B` is a Yang–Mills gradient flow on (0, T] with initial data A₀ ∈ 𝒞^{−κ}_x, for a time
T > 0 (L1652–1653; R-022 (3), (5)): `B` is a smooth Yang–Mills flow on (0, T] × 𝕋² and extends to
a C⁰_t 𝒞^{−κ}_x map on [0, T] with value A₀ at time 0, so B(t) → A₀ in 𝒞^{−κ}_x as t ↓ 0. -/
def IsYMFlowFrom (S : YMHSetting n 𝔤 V) (κ T : ℝ) (A₀ : TestDual (OneFormVal 𝔤))
    (B : ℝ → Torus2 → OneFormVal 𝔤) : Prop :=
  0 < T ∧ IsYMFlowOn S (Set.Ioc 0 T) B ∧
    ∃ A : ℝ → TestDual (OneFormVal 𝔤), IsContNegHolderOn (-κ) (Set.Icc 0 T) A ∧ A 0 = A₀ ∧
      ∀ t ∈ Set.Ioc 0 T, IsRepresentedBy (A t) (B t)

end YangMillsGlobal

end
