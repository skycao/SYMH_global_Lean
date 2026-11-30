/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `sol_different_regularities_weights_v1` (see frozen-anchors.json). Do not edit.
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
import YangMillsGlobal.Proofs.Section7.SolDifferentRegularitiesWeights

/-!
# Section 7 statement (local:lem-sol-different-regularities-weights)

Source: `Yang-Mills_Global.tex` L8318–8338.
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

/-- Candidate for `local:lem-sol-different-regularities-weights` (L8318–8338). For
`α₁, α₂ ∈ ℝ`, `η₁, η₂ ≤ 0` with `α₁ + η₁ ≤ α₂ + η₂` and `η₁ ≥ η₂`, `N = 2^j ≥ N_lo` and `φ_N`
supported on times `t ≳ N⁻²` (read as: `φ_N(t) = 0` for `t ∈ (0, T]` with `t < c N⁻²`, S7-1;
the norms see only `(0, T]`, S7-4):
`‖φ_N‖_{S_N^{α₁,η₁}} ≤ C T^{(α₂+η₂−(α₁+η₁))/2} ‖φ_N‖_{S_N^{α₂,η₂}}`, with `C` independent of `T`
and `N` (it depends on the exponents and `c` only). Value space generic (S7-3), `B` arbitrary
(S7-2), `0 < T ≤ 1/128` (L8207; essential: it makes `N_lo ∼ T^{−1/2}`, L8336).
Helper: `exists_solBlockNorm_le_rpow_mul_solBlockNorm` (`LocalTheory/WeightedSpaces.lean`),
stated in frozen form; the candidate is it with `ENNReal.ofReal_mul`. Missing: nothing
(assembled in `Assembly7.lean`). -/
theorem sol_different_regularities_weights {α₁ α₂ η₁ η₂ c : ℝ} (hη₁ : η₁ ≤ 0) (hη₂ : η₂ ≤ 0)
    (hαη : α₁ + η₁ ≤ α₂ + η₂) (hη : η₂ ≤ η₁) (hc : 0 < c) :
    ∃ C : ℝ, ∀ (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤) (T : ℝ) (j : ℕ)
      (φ : ℝ → Torus2 → E),
      0 < T → T ≤ 1 / 128 → lowDyadicScale T ≤ (2 : ℝ) ^ j →
      (∀ t ∈ Ioc (0 : ℝ) T, t < c / ((2 : ℝ) ^ j) ^ 2 → φ t = 0) →
      solBlockNorm act B T α₁ η₁ ((2 : ℝ) ^ j) φ ≤
        ENNReal.ofReal C * ENNReal.ofReal (T ^ ((α₂ + η₂ - (α₁ + η₁)) / 2)) *
          solBlockNorm act B T α₂ η₂ ((2 : ℝ) ^ j) φ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Section7.sol_different_regularities_weights hη₁ hη₂ hαη hη hc
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SolutionSpaces

end Section7Draft

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
