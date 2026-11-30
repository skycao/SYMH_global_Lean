/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.RhoEpsAllPairCutoffPartition
public import YangMillsGlobal.Stochastic.FlatVarianceRenormalization
public import YangMillsGlobal.Frozen.Renorm.CRho
public import YangMillsGlobal.Frozen.Renorm.SigmaSq
public import YangMillsGlobal.Frozen.Setting.TorusPartial
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.LinearCombination
import YangMillsGlobal.LocalTheory.WeightedSpaces
import YangMillsGlobal.Stochastic.RhoEpsPrimitiveIntegral

/-! # Reduced flat diagonal covariance time estimate (TeX L11839–11856) -/

public section
open MeasureTheory Set
open scoped ENNReal
namespace YangMillsGlobal

/-- Resonant pairs `2^j ∼_θ 2^k`, both `≥ 2^n₀` (L7939–7942). -/
@[expose] def resonantBandIndex (θ : ℝ) (n₀ : ℕ) : Set (ℕ × ℕ) :=
  lowScalePairIndex ((2 : ℝ) ^ n₀) \ separatedBandIndex θ n₀

theorem separatedBandIndex_subset_lowScalePairIndex (θ : ℝ) (n₀ : ℕ) :
    separatedBandIndex θ n₀ ⊆ lowScalePairIndex ((2 : ℝ) ^ n₀) := fun _ hp =>
  ⟨pow_le_pow_right₀ one_le_two hp.1, pow_le_pow_right₀ one_le_two hp.2.1⟩

theorem mem_resonantBandIndex_iff {θ : ℝ} {n₀ : ℕ} {p : ℕ × ℕ} :
    p ∈ resonantBandIndex θ n₀ ↔ n₀ ≤ p.1 ∧ n₀ ≤ p.2 ∧
      ¬ (2 : ℝ) ^ p.1 ≤ ((2 : ℝ) ^ p.2) ^ (1 - θ) ∧
      ¬ (2 : ℝ) ^ p.2 ≤ ((2 : ℝ) ^ p.1) ^ (1 - θ) := by
  have h2 : ∀ m : ℕ, (2 : ℝ) ^ n₀ ≤ 2 ^ m ↔ n₀ ≤ m := fun _ => pow_le_pow_iff_right₀ one_lt_two
  simp only [resonantBandIndex, lowScalePairIndex, separatedBandIndex, Set.mem_sdiff, mem_ofPred_eq,
    h2, not_and, not_or]
  tauto

/-- Reduced p0 covariance, lag variable, exact squared flat row (k = ℓ = j). -/
@[expose] noncomputable def flatResonantLagCovariance (ρ χ : ℝ → ℝ) (θ ε : ℝ) (n₀ : ℕ)
    (x : Torus2) (j : Fin 2) (t : ℝ) : ℝ :=
  ∑' p, (resonantBandIndex θ n₀).indicator (fun p => ∫ s in (0 : ℝ)..t,
    rhoEpsDyadicCutoffConv ρ ε χ ((2 : ℝ) ^ p.1) s *
      (rhoEps ρ ε s * dyadicCutoffN χ ((2 : ℝ) ^ p.2) s) *
      ∫ y, torusPartial j (torusHeatKernel s) (x - y) ^ 2) p

/-- `C₀ = C₁ − C₂ + 4 D`, `C₁ = −(8π)⁻¹` (TeX L11839–11888). -/
@[expose] noncomputable def flatDiagonalCovarianceConstant (χ : ℝ → ℝ) (θ : ℝ) (n₀ : ℕ)
    (t : ℝ) : ℝ :=
  -(8 * Real.pi)⁻¹ - separatedBandCorrection χ θ n₀ t +
    4 * bandGradientRemainderCorrection χ (resonantBandIndex θ n₀) t

theorem tsum_resonant_rhoEpsBandPairIntegral_eq {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : χ ∈ dyadicCutoffClass) {θ ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) (n₀ : ℕ) :
    (∑' p, (resonantBandIndex θ n₀).indicator (fun p =>
        rhoEpsBandPairIntegral ρ χ ε ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) t) p) =
      (∑' p, (lowScalePairIndex ((2 : ℝ) ^ n₀)).indicator (fun p =>
        rhoEpsBandPairIntegral ρ χ ε ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) t) p) -
      separatedBandMollifiedSum ρ χ θ ε n₀ t := by
  classical
  have hU := summable_indicator_rhoEpsBandPairIntegral hρ hχ hε ht
    (lowScalePairIndex ((2 : ℝ) ^ n₀))
  have hS := summable_indicator_rhoEpsBandPairIntegral hρ hχ hε ht (separatedBandIndex θ n₀)
  rw [separatedBandMollifiedSum, ← hU.tsum_sub hS]
  refine tsum_congr fun p => ?_
  by_cases hs : p ∈ separatedBandIndex θ n₀
  · rw [indicator_of_notMem (fun h : p ∈ resonantBandIndex θ n₀ => h.2 hs),
      indicator_of_mem (separatedBandIndex_subset_lowScalePairIndex θ n₀ hs),
      indicator_of_mem hs, sub_self]
  · by_cases hu : p ∈ lowScalePairIndex ((2 : ℝ) ^ n₀)
    · rw [indicator_of_mem (show p ∈ resonantBandIndex θ n₀ from ⟨hu, hs⟩),
        indicator_of_mem hu, indicator_of_notMem hs, sub_zero]
    · rw [indicator_of_notMem (fun h : p ∈ resonantBandIndex θ n₀ => hu h.1),
        indicator_of_notMem hu, indicator_of_notMem hs, sub_zero]

/-- Per pair: exact row = (32π)⁻¹ · s⁻²-pair + defect pair. -/
theorem intervalIntegral_rhoEpsBand_flatRow_eq {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : χ ∈ dyadicCutoffClass) (ε K : ℝ) {L t : ℝ} (hL : 0 < L) (ht : 0 ≤ t)
    (ht1 : t ≤ 1 / 2) (x : Torus2) (j : Fin 2) :
    (∫ s in (0 : ℝ)..t, rhoEpsDyadicCutoffConv ρ ε χ K s *
        (rhoEps ρ ε s * dyadicCutoffN χ L s) *
        ∫ y, torusPartial j (torusHeatKernel s) (x - y) ^ 2) =
      (32 * Real.pi)⁻¹ * rhoEpsBandPairIntegral ρ χ ε K L t +
        rhoEpsBandGradientRemainder ρ χ ε K L x j t := by
  obtain ⟨Cw, -, hb⟩ := exists_abs_flatHeatGradientVarianceDefect_le
  have hA : Continuous fun s => rhoEpsDyadicCutoffConv ρ ε χ K s * rhoEps ρ ε s :=
    (continuous_rhoEpsDyadicCutoffConv hρ hχ ε K).mul (continuous_rhoEps_of_mem hρ ε)
  have h1 : IntervalIntegrable (fun s => rhoEpsDyadicCutoffConv ρ ε χ K s *
      (rhoEps ρ ε s * dyadicCutoffN χ L s) * (s ^ 2)⁻¹) volume 0 t := by
    simpa only [mul_assoc] using intervalIntegrable_mul_dyadicCutoffN_inv_sq hχ hA hL 0 t
  have h2 : IntervalIntegrable (fun s => rhoEpsDyadicCutoffConv ρ ε χ K s *
      (rhoEps ρ ε s * dyadicCutoffN χ L s) * flatHeatGradientVarianceDefect x j s)
      volume 0 t := by
    simpa only [mul_assoc] using intervalIntegrable_mul_dyadicCutoffN_weight hχ (L := L) hA
      (continuousOn_flatHeatGradientVarianceDefect x j) (fun r hr hr' => hb r hr hr' x j)
      ht ht1
  rw [rhoEpsBandPairIntegral, rhoEpsBandGradientRemainder,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (h1.const_mul _) h2]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [flatHeatGradientVarianceDefect]
  ring

theorem flatResonantLagCovariance_eq {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : χ ∈ dyadicCutoffClass) {θ ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2)
    (n₀ : ℕ) (x : Torus2) (j : Fin 2) :
    flatResonantLagCovariance ρ χ θ ε n₀ x j t =
      (32 * Real.pi)⁻¹ * (∑' p, (resonantBandIndex θ n₀).indicator (fun p =>
          rhoEpsBandPairIntegral ρ χ ε ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) t) p) +
        bandGradientRemainderMollifiedSum ρ χ ε (resonantBandIndex θ n₀) x j t := by
  classical
  obtain ⟨_, _, hR⟩ := exists_bandGradientRemainder_tsum_sub_le (ν := 1 / 2)
    (by norm_num) (by norm_num)
  have hP := summable_indicator_rhoEpsBandPairIntegral hρ hχ hε ht (resonantBandIndex θ n₀)
  have hRm := (hR hρ hχ hε (resonantBandIndex θ n₀) x j ht ht1).1
  rw [flatResonantLagCovariance, bandGradientRemainderMollifiedSum, ← tsum_mul_left,
    ← (hP.mul_left _).tsum_add hRm]
  refine tsum_congr fun p => ?_
  by_cases hp : p ∈ resonantBandIndex θ n₀
  · simp only [indicator_of_mem hp]
    exact intervalIntegral_rhoEpsBand_flatRow_eq hρ hχ ε _ (by positivity) ht ht1 x j
  · simp only [indicator_of_notMem hp, mul_zero, add_zero]

/-- The exact algebraic assembly, pointwise for `t ∈ [0, T]`. -/
theorem flatResonantLagCovariance_sub_eq {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : χ ∈ dyadicCutoffClass) {θ ε T t : ℝ} {n₀ : ℕ} (hε : 0 < ε) (hT : 0 < T)
    (hT' : T ≤ 1 / 128) (hn₀ : lowDyadicScale T = (2 : ℝ) ^ n₀) (ht : 0 ≤ t) (htT : t ≤ T)
    (x : Torus2) (j : Fin 2) :
    flatResonantLagCovariance ρ χ θ ε n₀ x j t -
        4⁻¹ * (sigmaSq ρ ε + cRho ρ ε + flatDiagonalCovarianceConstant χ θ n₀ t +
          (8 * Real.pi)⁻¹ * Real.log t) =
      (32 * Real.pi)⁻¹ *
          (((∫ r in (0 : ℝ)..t, (∫ v in (0 : ℝ)..r, rhoEps ρ ε v) * rhoEps ρ ε r / r ^ 2) -
              (∫ r in (0 : ℝ)..t, rhoEps ρ ε r ^ 2 / r) -
              8 * Real.pi * (cRho ρ ε - (8 * Real.pi)⁻¹)) -
            (separatedBandMollifiedSum ρ χ θ ε n₀ t -
              8 * Real.pi * separatedBandCorrection χ θ n₀ t) -
            ((∫ r in t..1, rhoEps ρ ε r ^ 2 / r) + Real.log t)) +
        (bandGradientRemainderMollifiedSum ρ χ ε (resonantBandIndex θ n₀) x j t -
          bandGradientRemainderCorrection χ (resonantBandIndex θ n₀) t) := by
  have ht1 : t ≤ 1 / 2 := by linarith
  have hU := tsum_indicator_rhoEpsBandPairIntegral_eq hρ hχ hε hT hT' ht htT
  rw [hn₀] at hU
  rw [flatResonantLagCovariance_eq hρ hχ hε ht ht1 n₀ x j,
    tsum_resonant_rhoEpsBandPairIntegral_eq hρ hχ hε ht n₀, hU]
  have hσ : sigmaSq ρ ε = (8 * Real.pi)⁻¹ *
      ((∫ r in (0 : ℝ)..t, rhoEps ρ ε r ^ 2 / r) + (∫ r in t..1, rhoEps ρ ε r ^ 2 / r)) := by
    rw [sigmaSq_eq_integral_add_tail hρ hε ht, mul_add,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    congr 1 <;> exact intervalIntegral.integral_congr fun r _ => by ring
  have hπ : Real.pi * Real.pi⁻¹ = 1 := mul_inv_cancel₀ Real.pi_ne_zero
  rw [hσ, flatDiagonalCovarianceConstant]
  simp only [div_eq_mul_inv]
  linear_combination
    (cRho ρ ε / 4 - Real.pi⁻¹ / 32 - separatedBandCorrection χ θ n₀ t / 4) * hπ

/-- The reduced diagonal covariance error in the source time norm, with the
four terms from TeX L11839–11856 estimated at a common power of the cutoff. -/
theorem exists_eLpNorm_flatResonantLagCovariance_sub_le {q θ ν : ℝ}
    (hq : 1 < q) (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hν : 0 < ν) (hνq : ν < 1 / q) (hνθ : ν < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass → χ ∈ dyadicCutoffClass →
      ∀ {ε T : ℝ}, 0 < ε → ε ≤ 1 → 0 < T → T ≤ 1 / 128 →
      ∀ {n₀ : ℕ}, lowDyadicScale T = (2 : ℝ) ^ n₀ →
      ∀ (x : Torus2) (j : Fin 2),
        eLpNorm (fun t => flatResonantLagCovariance ρ χ θ ε n₀ x j t -
          4⁻¹ * (sigmaSq ρ ε + cRho ρ ε + flatDiagonalCovarianceConstant χ θ n₀ t +
            (8 * Real.pi)⁻¹ * Real.log t)) (ENNReal.ofReal q) (volume.restrict (Icc 0 T)) ≤
          ENNReal.ofReal (C * ε ^ (2 * ν)) := by
  obtain ⟨Cprim, hCprim, hPrimitive⟩ := eLpNorm_rhoEps_primitive_error_le_rpow hq
  obtain ⟨Cband, hCband, hSeparated⟩ := exists_eLpNorm_separatedBandMollifiedSum_sub_le hθ hθ₁
  obtain ⟨Clog, hClog, hTail⟩ := eLpNorm_rhoEps_log_tail_error_le_rpow hq
  obtain ⟨Crem, hCrem, hRemainder⟩ :=
    exists_eLpNorm_bandGradientRemainderMollifiedSum_sub_le hν (hνθ.trans hθ₁)
  let c : ℝ := (32 * Real.pi)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c * (Cprim + Cband + Clog) + Crem, by positivity, ?_⟩
  intro ρ χ hρ hχ ε T hε hε₁ hT hT' n₀ hn₀ x j
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  let p := ENNReal.ofReal q
  let P : ℝ → ℝ := fun t =>
    (∫ r in (0 : ℝ)..t, (∫ v in (0 : ℝ)..r, rhoEps ρ ε v) * rhoEps ρ ε r / r ^ 2) -
      (∫ r in (0 : ℝ)..t, rhoEps ρ ε r ^ 2 / r) - 8 * Real.pi * (cRho ρ ε - (8 * Real.pi)⁻¹)
  let B : ℝ → ℝ := fun t => separatedBandMollifiedSum ρ χ θ ε n₀ t -
    8 * Real.pi * separatedBandCorrection χ θ n₀ t
  let L : ℝ → ℝ := fun t => (∫ r in t..1, rhoEps ρ ε r ^ 2 / r) + Real.log t
  let R : ℝ → ℝ := fun t => bandGradientRemainderMollifiedSum ρ χ ε
    (resonantBandIndex θ n₀) x j t - bandGradientRemainderCorrection χ (resonantBandIndex θ n₀) t
  have hp : 1 ≤ p := ENNReal.one_le_ofReal.2 hq.le
  have hμ : μ ≤ volume.restrict (Ici 0) := Measure.restrict_mono Icc_subset_Ici_self le_rfl
  have hT₁ : T ≤ 1 := by linarith
  have hμsize : μ univ ≤ 1 := by
    dsimp [μ]
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
    exact ENNReal.ofReal_le_one.2 hT₁
  have hMass : μ univ ^ (1 / p.toReal) ≤ 1 := by
    calc
      _ ≤ (1 : ℝ≥0∞) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow hμsize (by positivity)
      _ = _ := ENNReal.one_rpow _
  have hBandTop : eLpNorm B ⊤ μ ≤ ENNReal.ofReal (Cband * ε ^ (2 * θ)) :=
    (eLpNorm_mono_measure B hμ).trans (hSeparated hρ hχ hε n₀).2
  have hBandMeas : AEStronglyMeasurable B μ :=
    aestronglyMeasurable_of_eLpNorm_ne_top (hBandTop.trans_lt ENNReal.ofReal_lt_top).ne
  have hBand : eLpNorm B p μ ≤ ENNReal.ofReal (Cband * ε ^ (2 * θ)) := by
    calc
      _ ≤ eLpNorm B ⊤ μ * μ univ ^ (1 / p.toReal) := by
        simpa only [ENNReal.toReal_top, div_zero, sub_zero] using
          (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (q := ⊤) le_top hBandMeas)
      _ ≤ ENNReal.ofReal (Cband * ε ^ (2 * θ)) * 1 := mul_le_mul' hBandTop hMass
      _ = _ := mul_one _
  have hPowerQ : ε ^ (2 / q) ≤ ε ^ (2 * ν) := by
    refine Real.rpow_le_rpow_of_exponent_ge hε hε₁ ?_
    rw [div_eq_mul_inv, ← one_div]
    exact mul_le_mul_of_nonneg_left hνq.le (by norm_num)
  have hPowerθ : ε ^ (2 * θ) ≤ ε ^ (2 * ν) :=
    Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by linarith)
  have hP : eLpNorm P p μ ≤ ENNReal.ofReal (Cprim * ε ^ (2 * ν)) :=
    (hPrimitive hρ hε hT.le).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hPowerQ hCprim.le))
  have hB : eLpNorm B p μ ≤ ENNReal.ofReal (Cband * ε ^ (2 * ν)) :=
    hBand.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hPowerθ hCband.le))
  have hL : eLpNorm L p μ ≤ ENNReal.ofReal (Clog * ε ^ (2 * ν)) :=
    (hTail hρ hε hT.le hT₁).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hPowerQ hClog.le))
  have hR : eLpNorm R p μ ≤ ENNReal.ofReal (Crem * ε ^ (2 * ν)) :=
    (hRemainder hρ hχ hε (resonantBandIndex θ n₀) x j hT.le (by linarith) p).2
  have hSplit : eLpNorm (P - B - L) p μ ≤ eLpNorm P p μ + eLpNorm B p μ + eLpNorm L p μ :=
    (eLpNorm_sub_le hp).trans (add_le_add (eLpNorm_sub_le hp) le_rfl)
  calc
    _ = eLpNorm (c • (P - B - L) + R) p μ := by
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
      exact flatResonantLagCovariance_sub_eq hρ hχ hε hT hT' hn₀ ht.1 ht.2 x j
    _ ≤ eLpNorm (c • (P - B - L)) p μ + eLpNorm R p μ := eLpNorm_add_le hp
    _ ≤ ENNReal.ofReal c *
        (ENNReal.ofReal (Cprim * ε ^ (2 * ν)) + ENNReal.ofReal (Cband * ε ^ (2 * ν)) +
          ENNReal.ofReal (Clog * ε ^ (2 * ν))) + ENNReal.ofReal (Crem * ε ^ (2 * ν)) := by
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_pos hc]
      exact add_le_add (mul_le_mul' le_rfl (hSplit.trans (add_le_add (add_le_add hP hB) hL))) hR
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hc.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end YangMillsGlobal

end
