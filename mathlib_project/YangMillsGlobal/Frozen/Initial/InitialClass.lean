/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `initialClass_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Initial.CovHolderNorm
public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.Setting.TwoFormNorm

/-!
# The initial class ℐ_T (frozen)

Source: `Yang-Mills_Global.tex` L1650–1658 (`main:eq-initial-class`); R-022.
Approval: `formalization/RULINGS.md#A-009`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- (A₀, Φ₀) belongs to the initial class ℐ_T (`main:eq-initial-class`, L1650–1658; R-022):
A₀ ∈ 𝒞^{−κ}_x(𝕋², 𝔤²), Φ₀ ∈ 𝒞^{−κ}_x(𝕋², V), and there is a Yang–Mills flow B as in
`IsInitialClassFlow` with ‖Φ₀‖_{𝒞^{−κ}_{A₀,T}} < ∞, the norm taken relative to B. In particular
T > 0 (part of `IsYMFlowFrom`). -/
def InitialClass (S : YMHSetting n 𝔤 V) (κ T : ℝ) (A₀ : TestDual (OneFormVal 𝔤))
    (Φ₀ : TestDual V) : Prop :=
  A₀ ∈ negHolderSpace (-κ) ∧ Φ₀ ∈ negHolderSpace (-κ) ∧
    ∃ B : ℝ → Torus2 → OneFormVal 𝔤, IsInitialClassFlow S κ T A₀ B ∧
      covHolderNorm ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ (-κ) T B Φ₀ < ⊤

end YangMillsGlobal

end
