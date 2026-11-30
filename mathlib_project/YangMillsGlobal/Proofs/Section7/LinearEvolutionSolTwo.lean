/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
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

import Mathlib.Tactic.Linarith
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.LocalTheory.LinearEvolution
import YangMillsGlobal.Prelim.CovariantCommutators

/-!
# Provider for the frozen anchor `linear_evolution_sol_two_v1`

The source is `local:eq-linear-evolution-sol-2` in `Yang-Mills_Global.tex` L8696–8699.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs.Section7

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
  by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with C₀ hC₀
    filter_upwards [linear_evolution_small_parameters] with ϰ hϰ
    obtain ⟨hκ, hw, _⟩ := hϰ
    intro χ hχ α η hη hαη
    let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
    let β := kappaOf ϰ / 2
    obtain ⟨C₁, hC₁, hblock⟩ :=
      exists_solBlockNorm_dyadicCutoff_smul_le S act S.ρStar_act S.inner_rhoStar_left hχ hη
        (α := α)
    refine ⟨C₁ * 1 * ((32 : ℝ) ^ β * (128 : ℝ) ^ (-(α + η + 2 * β) / 2)), ?_⟩
    intro T A₀ B j u₀ v hT hT' hB hΛ hlo hv
    let N := (2 : ℝ) ^ j
    have hN : 0 < N := by dsimp [N]; positivity
    by_cases hs : (N ^ 2)⁻¹ / 32 ≤ T
    · have hs' : (N ^ 2)⁻¹ / 32 ∈ Ioc 0 T := ⟨by positivity, hs⟩
      have hb : α + η + 2 * β ≤ 0 := by dsimp only [β]; linarith [hαη]
      exact solBlockNorm_bound_of_slice_bound (β := β) (C₂ := 1) S hT hT' hN hlo hb
        hC₁.le zero_le_one (hblock hC₀ hN hT' hs' hB.2.1 hΛ hv.1)
        (fun x => by
          simpa only [one_mul, β, neg_div] using
            ofReal_norm_le_rpow_mul_covHolderNorm S hC₀ hκ hw hB hΛ hv hs'
              (hs.trans (hT'.trans (by norm_num))) x)
    · rw [solBlockNorm_dyadicCutoff_smul_eq_zero_of_lt_base act hχ hN (lt_of_not_ge hs) v]
      exact zero_le

end YangMillsGlobal.Proofs.Section7

end
