/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Initial.CovHolderNorm
public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicCutoffN
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.SolNorm
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Params.RoughDataWeightOf
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.Frozen.Section5.IsHiggsDataSplit

import YangMillsGlobal.Deterministic.WeightedBackground
import YangMillsGlobal.Frozen.Section7.LinearEvolutionSolOne
import YangMillsGlobal.Frozen.Section7.LinearEvolutionSolTwo
import YangMillsGlobal.Heat.CovHeatPropagationLinear
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.LocalTheory.LinearEvolution
import YangMillsGlobal.LocalTheory.SolutionNorms

/-!
# Linear Higgs evolution in the deterministic blocks

The time-zero linear block of `Yang-Mills_Global.tex` L7913 is the cutoff of a covariant heat
propagation. We prove its solution norm estimate (L9397–9402) and construct a propagation
for the split initial datum of the deterministic system (L6704–6712).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem eventually_linearBlock_parameter_range :
    ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      0 < kappaOf ϰ ∧ roughDataWeightOf ϰ < 1 / 2 ∧ 1 ≤ rOf ϰ ∧
        1 / rOf ϰ < kappaOf ϰ / 2 := by
  have hPos : ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), 0 < ϰ := self_mem_nhdsWithin
  have hCap : ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), ϰ < 1 / 4 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [hPos, hCap] with ϰ hϰ hCap
  have hϰ₁ : ϰ ≤ 1 := by linarith
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ _
  have hκCap : kappaOf ϰ < 1 / 4 :=
    (pow_le_of_le_one hϰ.le hϰ₁ (by decide : (64 : ℕ) ≠ 0)).trans_lt hCap
  have hInv : 1 / rOf ϰ = kappaOf ϰ ^ 2 := by
    rw [one_div, rOf, zpow_neg, inv_inv, kappaOf, ← pow_mul]
    rfl
  refine ⟨hκ, ?_, one_le_rOf hϰ hϰ₁, ?_⟩
  · rw [roughDataWeightOf]
    linarith
  · rw [hInv, pow_two]
    calc
      _ < kappaOf ϰ * (1 / 2) := mul_lt_mul_of_pos_left (by linarith) hκ
      _ = _ := by ring

private theorem exists_linearBlock_roughPropagation (S : YMHSetting n 𝔤 V) {κ T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {Hrough₀ : TestDual V}
    (hR : covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀ < ⊤) :
    ∃ v : ℝ → Torus2 → V, IsCovHeatPropagation (higgsAct S) κ T B Hrough₀ v := by
  unfold covHolderNorm at hR
  obtain ⟨v, hv⟩ := iInf_lt_top.mp hR
  obtain ⟨hProp, _⟩ := iInf_lt_top.mp hv
  exact ⟨v, hProp⟩

/-- Internal (L7913, L9397–9402; R-037 time-zero reading). The linear part of the Higgs
blocks, `χ_N(t) v(t)` for every class-`2κ` propagation `v` of `φ₀`, in `S^{α,η}` for
`α + η ≤ −κ`: split `v = (v − v⁻) + v⁻` with `v⁻` a class-`κ` propagation of `φ₀⁻` (it exists
because `R < ⊤`), lifted to class `2κ`; then A-020 one and two. -/
theorem solNorm_cutoff_covHeatPropagation_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∀ α η : ℝ, η ≤ 0 → α + η ≤ -kappaOf ϰ → ∃ K : ℝ, 0 < K ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V} {v : ℝ → Torus2 → V},
          0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          lossFactor S C₀ ϰ T B ≠ ⊤ →
          IsHiggsDataSplit (rOf ϰ) H₀ h₀ Hrough₀ →
          covHolderNorm (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ) T B Hrough₀ < ⊤ →
          IsCovHeatPropagation (higgsAct S) (roughDataWeightOf ϰ) T B H₀ v →
          solNorm (higgsAct S) B T α η
              (fun (j : ℕ) (t : ℝ) (x : Torus2) => dyadicCutoffN χ ((2 : ℝ) ^ j) t • v t x) ≤
            ENNReal.ofReal K * lossFactor S C₀ ϰ T B *
              ENNReal.ofReal (T ^ (-(α + η + kappaOf ϰ) / 2)) *
              (eLpNorm h₀ (ENNReal.ofReal (rOf ϰ)) volume +
                covHolderNorm (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ) T B Hrough₀) := by
  filter_upwards [Section78Draft.linear_evolution_sol_one S,
    Section78Draft.linear_evolution_sol_two S] with C₀ hOne hTwo
  filter_upwards [hOne, hTwo, eventually_linearBlock_parameter_range] with ϰ hOne hTwo hPar
  obtain ⟨hκ, _, _, hκr⟩ := hPar
  intro χ hχ α η hη hαη
  have hαη' : α + η ≤ -(2 / rOf ϰ) := by
    rw [show 2 / rOf ϰ = 2 * (1 / rOf ϰ) by ring]
    linarith
  obtain ⟨C₁, hOne⟩ := hOne χ hχ α η hη hαη'
  obtain ⟨C₂, hTwo⟩ := hTwo χ hχ α η hη hαη
  let K := max C₁ 1 + max C₂ 1
  have hK : 0 < K := by
    dsimp [K]
    linarith [le_max_right C₁ 1, le_max_right C₂ 1]
  have hC₁ : C₁ ≤ K := by
    dsimp [K]
    linarith [le_max_left C₁ 1, le_max_right C₂ 1]
  have hC₂ : C₂ ≤ K := by
    dsimp [K]
    linarith [le_max_right C₁ 1, le_max_left C₂ 1]
  refine ⟨K, hK, ?_⟩
  intro T A₀ B H₀ Hrough₀ h₀ v hT hTsmall hB hLoss hSplit hR hv
  have hwκ : kappaOf ϰ ≤ roughDataWeightOf ϰ := by
    rw [roughDataWeightOf]
    linarith
  obtain ⟨w, hw⟩ := exists_linearBlock_roughPropagation S hR
  have hw' := isCovHeatPropagation_mono_class hκ hwκ hw
  have hSub := IsCovHeatPropagation.sub (hκ.trans_le hwκ)
    (fun _ ht => contDiff_torusLift_slice hB.2.1.1 ht) hv hw'
  have hPow : ENNReal.ofReal (T ^ (-(α + η) / 2 - 1 / rOf ϰ)) ≤
      ENNReal.ofReal (T ^ (-(α + η + kappaOf ϰ) / 2)) :=
    ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_ge hT (hTsmall.trans (by norm_num)) (by linarith))
  refine (solNorm_le_iff α η _).2 fun j hj => ?_
  let cutoff (u : ℝ → Torus2 → V) (t : ℝ) (x : Torus2) :=
    dyadicCutoffN χ ((2 : ℝ) ^ j) t • u t x
  have hCutoff : cutoff v = cutoff (v - w) + cutoff w := by
    funext t x
    change _ = dyadicCutoffN χ ((2 : ℝ) ^ j) t • (v t x - w t x) +
      dyadicCutoffN χ ((2 : ℝ) ^ j) t • w t x
    rw [smul_sub, sub_add_cancel]
  have hReg := hOne hT hTsmall hB hLoss hj hSplit.2.1 hSub
  have hRough := hTwo hT hTsmall hB hLoss hj hw'
  rw [show -(α + η) / 2 - kappaOf ϰ / 2 = -(α + η + kappaOf ϰ) / 2 by ring] at hRough
  change solBlockNorm (higgsAct S) B T α η ((2 : ℝ) ^ j) (cutoff v) ≤ _
  rw [hCutoff, mul_add]
  refine (solBlockNorm_add_le α η _ _ _).trans (add_le_add (hReg.trans ?_) (hRough.trans ?_))
  · exact mul_le_mul_left
      (mul_le_mul' (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC₁) _) hPow) _
  · exact mul_le_mul_left (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC₂) _) _) _

/-- Internal (L7913, presupposition made explicit; ★ of S32-M). A class-`2κ` propagation
of `φ₀` exists: U2 (`exists_regularLinearHiggs_with_covHeatPropagation_of_weight` at `σ = 2κ`,
background from N1) for `φ₀ − φ₀⁻`, plus a class-`κ` propagation of `φ₀⁻` (from `R < ⊤`), both
lifted to class `2κ` and added. -/
theorem exists_isCovHeatPropagation_roughDataWeight (S : YMHSetting n 𝔤 V) :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ {C₀ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
        {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V},
        0 ≤ C₀ → 0 < T → T ≤ 1 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
        lossFactor S C₀ ϰ T B < ⊤ →
        IsHiggsDataSplit (rOf ϰ) H₀ h₀ Hrough₀ →
        covHolderNorm (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ) T B Hrough₀ < ⊤ →
        ∃ v : ℝ → Torus2 → V,
          IsCovHeatPropagation (higgsAct S) (roughDataWeightOf ϰ) T B H₀ v := by
  filter_upwards [eventually_linearBlock_parameter_range] with ϰ hPar
  obtain ⟨hκ, hσ, hr, hκr⟩ := hPar
  intro C₀ T A₀ B H₀ Hrough₀ h₀ hC₀ hT hT₁ hB hLoss hSplit hR
  have hBg := isDeterministicBackground_roughDataWeight_of_lossFactor_lt_top S hC₀ hκ hB hLoss
  have hκσ : kappaOf ϰ ≤ roughDataWeightOf ϰ := by
    rw [roughDataWeightOf]
    linarith
  obtain ⟨_, v, hv, _⟩ := exists_regularLinearHiggs_with_covHeatPropagation_of_weight S
    hκ hκσ hσ hr hκr hT hT₁ hBg hSplit.1 hSplit.2.1
  obtain ⟨w, hw⟩ := exists_linearBlock_roughPropagation S hR
  have hAdd := IsCovHeatPropagation.add (hκ.trans_le hκσ)
    (fun _ ht => contDiff_torusLift_slice hB.2.1.1 ht)
    (isCovHeatPropagation_mono_class hκ hκσ hv) (isCovHeatPropagation_mono_class hκ hκσ hw)
  exact ⟨v + w, by simpa only [sub_add_cancel] using hAdd⟩

end YangMillsGlobal.Proofs

end
