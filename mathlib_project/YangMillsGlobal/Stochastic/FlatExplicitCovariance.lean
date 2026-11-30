/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.FlatDiagonalCovarianceAssembly
public import YangMillsGlobal.Stochastic.FlatSemigroupCovarianceReduction

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import YangMillsGlobal.Frozen.Renorm.MollifierClassNonempty
import YangMillsGlobal.LocalTheory.WeightedSpaces
import YangMillsGlobal.YMFlow.FlatHeat.GradientCovariance

/-! # Explicit flat covariance integrals

TeX L11808–11820. The gradient product is independent of its center after
spatial integration, and its mixed-coordinate entries vanish. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace YangMillsGlobal

/-- The explicit fourfold covariance integral for one cutoff pair. -/
@[expose] noncomputable def flatExplicitBandCovariance (ρ χ : ℝ → ℝ) (ε K L t : ℝ)
    (x : Torus2) (k l : Fin 2) : ℝ :=
  ∫ s in (0 : ℝ)..t, ∫ y : Torus2, ∫ r in s..t, ∫ z : Torus2,
    dyadicCutoffN χ K (t - r) * rhoEps ρ ε (r - s) *
        (rhoEps ρ ε (t - s) * dyadicCutoffN χ L (t - s)) *
      (torusPartial k (torusHeatKernel (t - r)) (x - z) * torusHeatKernel (r - s) (z - y) *
        torusPartial l (torusHeatKernel (t - s)) (x - y))

/-- The sum of the explicit integrals over resonant pairs above the low scale. -/
@[expose] noncomputable def flatExplicitResonantCovariance (ρ χ : ℝ → ℝ) (θ ε : ℝ) (n₀ : ℕ)
    (t : ℝ) (x : Torus2) (k l : Fin 2) : ℝ :=
  ∑' p, (resonantBandIndex θ n₀).indicator
    (fun p => flatExplicitBandCovariance ρ χ ε ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) t x k l) p

/-- Passing to the lag variable and integrating the gradient product gives the
centered diagonal row or zero according to the two derivative coordinates. -/
theorem flatExplicitBandCovariance_eq_lag (ρ χ : ℝ → ℝ) (ε K L : ℝ) {t : ℝ}
    (ht : 0 ≤ t) (x : Torus2) (k l : Fin 2) :
    flatExplicitBandCovariance ρ χ ε K L t x k l = if k = l then
      ∫ r in (0 : ℝ)..t, rhoEpsDyadicCutoffConv ρ ε χ K r *
        (rhoEps ρ ε r * dyadicCutoffN χ L r) *
        ∫ y, torusPartial (0 : Fin 2) (torusHeatKernel r) (0 - y) ^ 2
      else 0 := by
  rw [flatExplicitBandCovariance, integral_flatFourfoldCovariance_eq_twofold ρ χ ε K L ht x k l]
  let A : ℝ → ℝ := fun r => rhoEpsDyadicCutoffConv ρ ε χ K r *
    (rhoEps ρ ε r * dyadicCutoffN χ L r)
  let f : ℝ → ℝ := fun r => ∫ y : Torus2, A r *
    (torusPartial k (torusHeatKernel r) (x - y) * torusPartial l (torusHeatKernel r) (x - y))
  change (∫ s in (0 : ℝ)..t, f (t - s)) = _
  rw [intervalIntegral.integral_comp_sub_left (f := f), sub_self, sub_zero]
  by_cases hkl : k = l
  · subst l
    rw [ite_eq_left rfl, intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    dsimp only [f]
    rw [integral_const_mul, integral_torusPartial_torusHeatKernel_sub_mul_eq_ite hr.1 x k k,
      ite_eq_left rfl, integral_sq_torusPartial_torusHeatKernel_sub hr.1 (0 : Torus2) (0 : Fin 2)]
  · rw [ite_eq_right hkl]
    calc
      (∫ r in (0 : ℝ)..t, f r) = ∫ r in (0 : ℝ)..t, (0 : ℝ) := by
        rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
        refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
        dsimp only [f]
        rw [integral_const_mul, integral_torusPartial_torusHeatKernel_sub_mul_eq_ite hr.1 x k l,
          ite_eq_right hkl, neg_zero, mul_zero]
      _ = 0 := intervalIntegral.integral_zero

/-- The pairwise reduction passes through the source sum by termwise equality. -/
theorem flatExplicitResonantCovariance_eq_lag (ρ χ : ℝ → ℝ) (θ ε : ℝ) (n₀ : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (x : Torus2) (k l : Fin 2) :
    flatExplicitResonantCovariance ρ χ θ ε n₀ t x k l =
      if k = l then flatResonantLagCovariance ρ χ θ ε n₀ 0 0 t else 0 := by
  classical
  unfold flatExplicitResonantCovariance
  by_cases hkl : k = l
  · rw [ite_eq_left hkl, flatResonantLagCovariance]
    refine tsum_congr fun p => ?_
    by_cases hp : p ∈ resonantBandIndex θ n₀
    · rw [indicator_of_mem hp, indicator_of_mem hp, flatExplicitBandCovariance_eq_lag ρ χ ε _ _
        ht x k l, ite_eq_left hkl]
    · rw [indicator_of_notMem hp, indicator_of_notMem hp]
  · rw [ite_eq_right hkl]
    calc
      _ = ∑' _ : ℕ × ℕ, (0 : ℝ) := by
        refine tsum_congr fun p => ?_
        by_cases hp : p ∈ resonantBandIndex θ n₀
        · rw [indicator_of_mem hp, flatExplicitBandCovariance_eq_lag ρ χ ε _ _ ht x k l,
            ite_eq_right hkl]
        · rw [indicator_of_notMem hp]
      _ = _ := tsum_zero

/-- The explicit series is summable on each admissible slab. The diagonal
series is the sum of the leading scalar row and the periodization defect. -/
theorem summable_indicator_flatExplicitBandCovariance {ρ χ : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) (hχ : χ ∈ dyadicCutoffClass) {θ ε t : ℝ} (hε : 0 < ε)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1 / 2) (n₀ : ℕ) (x : Torus2) (k l : Fin 2) :
    Summable (fun p => (resonantBandIndex θ n₀).indicator
      (fun p => flatExplicitBandCovariance ρ χ ε ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) t x k l) p) := by
  classical
  by_cases hkl : k = l
  · obtain ⟨_, _, hR⟩ := exists_bandGradientRemainder_tsum_sub_le (ν := 1 / 2)
      (by norm_num) (by norm_num)
    have hP := summable_indicator_rhoEpsBandPairIntegral hρ hχ hε ht (resonantBandIndex θ n₀)
    have hRem := (hR hρ hχ hε (resonantBandIndex θ n₀) 0 0 ht ht₁).1
    refine ((hP.mul_left (32 * Real.pi)⁻¹).add hRem).congr fun p => ?_
    by_cases hp : p ∈ resonantBandIndex θ n₀
    · simp only [indicator_of_mem hp, flatExplicitBandCovariance_eq_lag ρ χ ε _ _ ht,
        ite_eq_left hkl]
      exact (intervalIntegral_rhoEpsBand_flatRow_eq hρ hχ ε _ (by positivity) ht ht₁ 0 0).symm
    · simp only [indicator_of_notMem hp, mul_zero, add_zero]
  · refine (summable_zero : Summable (fun _ : ℕ × ℕ => (0 : ℝ))).congr fun p => ?_
    by_cases hp : p ∈ resonantBandIndex θ n₀
    · rw [indicator_of_mem hp, flatExplicitBandCovariance_eq_lag ρ χ ε _ _ ht x k l,
        ite_eq_right hkl]
    · rw [indicator_of_notMem hp]

/-- Extend the correction by zero outside the fixed cutoff interval. The extension is bounded
on the whole nonnegative half-line and is independent of the mollifier. -/
private theorem memLp_flatDiagonalCovarianceConstant_indicator {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (n₀ : ℕ) {T : ℝ} (hT : 0 ≤ T) (hT₁ : T ≤ 1 / 2) :
    MemLp ((Icc 0 T).indicator (flatDiagonalCovarianceConstant χ θ n₀)) ⊤
      (volume.restrict (Ici 0)) := by
  obtain ⟨ρ, hρ⟩ := mollifierClass_nonempty
  obtain ⟨_, _, hSep⟩ := exists_eLpNorm_separatedBandMollifiedSum_sub_le hθ hθ₁
  obtain ⟨_, _, hRem⟩ := exists_eLpNorm_bandGradientRemainderMollifiedSum_sub_le
    (ν := 1 / 2) (by norm_num) (by norm_num)
  have hRestrict : volume.restrict (Icc 0 T) ≤ volume.restrict (Ici 0) :=
    Measure.restrict_mono Icc_subset_Ici_self le_rfl
  have hS := (hSep hρ hχ (ε := 1) zero_lt_one n₀).1.mono_measure hRestrict
  have hR := (hRem hρ hχ (ε := 1) zero_lt_one (resonantBandIndex θ n₀) 0 0 hT hT₁ ⊤).1
  have hC : MemLp (fun _ : ℝ => -(8 * Real.pi)⁻¹) ⊤ (volume.restrict (Icc 0 T)) :=
    memLp_top_const _
  have hOn : MemLp (flatDiagonalCovarianceConstant χ θ n₀) ⊤ (volume.restrict (Icc 0 T)) :=
    (hC.sub hS).add (hR.const_mul 4)
  apply (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).2
  rwa [Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr Icc_subset_Ici_self]

/-- The explicit-integral estimate of TeX L11808–11820 for the flat heat row.
The single time correction works for every mollifier, cutoff scale, and pair
of coordinates, with the source mixed time-space norm. -/
theorem exists_flatExplicitResonantCovariance_sub_le {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {T θ : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 128) (hθ : 0 < θ) (hθ₁ : θ < 1) :
    ∃ n₀ : ℕ, lowDyadicScale T = (2 : ℝ) ^ n₀ ∧ ∃ C₀ : ℝ → ℝ,
      MemLp C₀ ⊤ (volume.restrict (Ici 0)) ∧
      ∀ {q ν : ℝ}, 1 < q → 0 < ν → ν < 1 / q → ν < θ →
        ∃ C : ℝ, 0 < C ∧ ∀ {ρ : ℝ → ℝ}, ρ ∈ mollifierClass →
          ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ k l : Fin 2,
            eLpNorm (fun t => eLpNorm (fun x => flatExplicitResonantCovariance ρ χ θ ε n₀ t x k l -
              (if k = l then 4⁻¹ else 0) *
                (sigmaSq ρ ε + cRho ρ ε + C₀ t + (8 * Real.pi)⁻¹ * Real.log t)) ⊤ volume)
              (ENNReal.ofReal q) (volume.restrict (Icc 0 T)) ≤ ENNReal.ofReal (C * ε ^ (2 * ν)) :=
                by
  obtain ⟨n₀, hn₀⟩ := exists_lowDyadicScale_eq_two_pow hT hT'
  let C₀ := (Icc 0 (1 / 128 : ℝ)).indicator (flatDiagonalCovarianceConstant χ θ n₀)
  refine ⟨n₀, hn₀, C₀, memLp_flatDiagonalCovarianceConstant_indicator hχ hθ hθ₁ n₀
    (by norm_num) (by norm_num), ?_⟩
  intro q ν hq hν hνq hνθ
  obtain ⟨C, hC, hDiag⟩ := exists_eLpNorm_flatResonantLagCovariance_sub_le hq hθ hθ₁ hν hνq hνθ
  refine ⟨C, hC, ?_⟩
  intro ρ hρ ε hε hε₁ k l
  by_cases hkl : k = l
  · subst l
    let D : ℝ → ℝ := fun t => flatResonantLagCovariance ρ χ θ ε n₀ 0 0 t -
        4⁻¹ * (sigmaSq ρ ε + cRho ρ ε + flatDiagonalCovarianceConstant χ θ n₀ t +
          (8 * Real.pi)⁻¹ * Real.log t)
    let μ : Measure ℝ := volume.restrict (Icc 0 T)
    have hBound : eLpNorm D (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (C * ε ^ (2 * ν)) :=
      hDiag hρ hχ hε hε₁ hT hT' hn₀ 0 0
    have hD : AEStronglyMeasurable D μ :=
      aestronglyMeasurable_of_eLpNorm_ne_top (hBound.trans_lt ENNReal.ofReal_lt_top).ne
    refine le_of_eq_of_le ?_ hBound
    rw [← eLpNorm_enorm D hD]
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    have hCenter (x : Torus2) := flatExplicitResonantCovariance_eq_lag ρ χ θ ε n₀ ht.1 x k k
    have htCutoff : t ∈ Icc 0 (1 / 128 : ℝ) := ⟨ht.1, ht.2.trans hT'⟩
    simp only [hCenter, C₀, indicator_of_mem htCutoff]
    change eLpNorm (fun _ : Torus2 => D t) ⊤ volume = ‖D t‖ₑ
    rw [eLpNorm_const (D t) (by simp) (NeZero.ne (volume : Measure Torus2))]
    simp
  · refine le_of_eq_of_le ?_ (zero_le : (0 : ℝ≥0∞) ≤ _)
    calc
      _ = eLpNorm (fun _ : ℝ => (0 : ℝ≥0∞)) (ENNReal.ofReal q) (volume.restrict (Icc 0 T)) := by
        apply eLpNorm_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
        simp [flatExplicitResonantCovariance_eq_lag ρ χ θ ε n₀ ht.1, hkl]
      _ = 0 := eLpNorm_zero

end YangMillsGlobal

end
