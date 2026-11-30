/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `linear_evolution_sol_two_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Params.RoughDataWeightOf
public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Initial.CovHolderNorm
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicCutoffN
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.SolBlockNorm
import YangMillsGlobal.Proofs.Section7.LinearEvolutionSolTwo

/-!
# LinearEvolutionSolTwo

Statement of `local:eq-linear-evolution-sol-2` in `Yang-Mills_Global.tex` L8696-8699.
Approval in `formalization/RULINGS.md#A-020`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

namespace Section78Draft

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem linear_evolution_sol_two (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∀ α η : ℝ, η ≤ 0 → α + η ≤ -kappaOf ϰ → ∃ C : ℝ,
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤} {j : ℕ}
          {u₀ : TestDual V} {v : ℝ → Torus2 → V},
          0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          lossFactor S C₀ ϰ T B ≠ ⊤ →
          lowDyadicScale T ≤ (2 : ℝ) ^ j →
          IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
            (roughDataWeightOf ϰ) T B u₀ v →
          solBlockNorm ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) B T α η ((2 : ℝ) ^ j)
              (fun t x => dyadicCutoffN χ ((2 : ℝ) ^ j) t • v t x) ≤
            ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
              ENNReal.ofReal (T ^ (-(α + η) / 2 - kappaOf ϰ / 2)) *
              covHolderNorm ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (kappaOf ϰ)
                (-kappaOf ϰ) T B u₀ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Section7.linear_evolution_sol_two S
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Section78Draft

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
