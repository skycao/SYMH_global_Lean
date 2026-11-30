/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `solution_spaces_hoelder_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.Setting.Curvature
public import YangMillsGlobal.Frozen.Setting.TwoFormNorm
public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.Frozen.Initial.CovHolderNorm
public import YangMillsGlobal.Frozen.CurvNorm.CovariantDerivativeWords
public import YangMillsGlobal.Frozen.CurvNorm.TwoFormDerivativeWord
public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicCutoffN
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Local.SpaceTimeWords
public import YangMillsGlobal.Frozen.Local.SpaceTimeDerivativeWord
public import YangMillsGlobal.Frozen.Local.SolBlockNorm
public import YangMillsGlobal.Frozen.Local.TimeRegLrENorm
public import YangMillsGlobal.Frozen.Local.LossFactor
import YangMillsGlobal.Proofs.Section7.SolutionSpacesHolder

/-!
# Section 7 statement (local:lem-solution-spaces-hoelder)

Source: `Yang-Mills_Global.tex` L8298–8314.
Approval: `formalization/RULINGS.md#A-019`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

namespace Section7Draft

section SolutionSpaces

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Candidate for `local:lem-solution-spaces-hoelder` (L8298–8314, display L8303–8306). For
`α ∈ ℝ`, `η ∈ (−2, 0]`, `0 ≤ β ≤ 2`, `0 ≤ m ≤ 8`, `M = 2^j ≥ N_lo` and `φ_M` vanishing at the
times `t ∈ [0, T]` with `t < c M⁻²` (the reading of "`φ_M(t) = 0` for all `t ≪ M⁻²`", S7-1, `C`
depending on `c`):
`‖t^{−η/2} ∇^{(m)}_{t,x} φ_M‖_{C_t^{β/2} L_x^∞} ≤ C M^{−α+β+m} ‖φ_M‖_{S_M^{α,η}}`.
`∇^{(m)}_{t,x}` is the sum over the words of parabolic order `m` (ruling 5), so the left side is
the sum over `spaceTimeWords m` of the frozen `timeRegLrENorm T (β/2) ⊤` (`C^{β/2}_t L^∞_x` on
`[0, T]`; at `β = 0` the supremum norm, ruling 15). Value space and action generic (S7-3), the
background `B` arbitrary (S7-2); `0 < T ≤ 1/128` and `M ≥ N_lo` as in the source (L8207, L8300).
Helper: `exists_timeHolderLrENorm_le_rpow_mul_solBlockNorm` (`LocalTheory/WeightedSpaces.lean`),
one word at a time, plus `timeRegLrENorm ≤ timeHolderLrENorm` for `β ≥ 0` and the finite sum over
`spaceTimeWords m` (constant `C · length`). Missing: nothing (assembled in `Assembly7.lean`). -/
theorem solution_spaces_hoelder {α η β c : ℝ} {m : ℕ} (hη : -2 < η) (hη' : η ≤ 0)
    (hβ : 0 ≤ β) (hβ' : β ≤ 2) (hm : m ≤ 8) (hc : 0 < c) :
    ∃ C : ℝ, ∀ (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤) (T : ℝ) (j : ℕ)
      (φ : ℝ → Torus2 → E),
      0 < T → T ≤ 1 / 128 → lowDyadicScale T ≤ (2 : ℝ) ^ j →
      (∀ t ∈ Icc (0 : ℝ) T, t < c / ((2 : ℝ) ^ j) ^ 2 → φ t = 0) →
      ((spaceTimeWords m).map fun w =>
          timeRegLrENorm T (β / 2) ⊤
            (fun t x => t ^ (-η / 2) • spaceTimeDerivativeWord act B T φ w t x)).sum ≤
        ENNReal.ofReal C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-α + β + m)) *
          solBlockNorm act B T α η ((2 : ℝ) ^ j) φ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Section7.solution_spaces_hoelder hη hη' hβ hβ' hm hc
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SolutionSpaces

end Section7Draft

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
