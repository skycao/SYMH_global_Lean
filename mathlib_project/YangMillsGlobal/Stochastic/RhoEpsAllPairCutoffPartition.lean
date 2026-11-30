/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.RhoEpsDyadicCutoffConvolution
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.LocalTheory.WeightedSpaces
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison

/-! # The all-pair cutoff partition for the flat covariance coefficient -/

public section

open MeasureTheory Set

namespace YangMillsGlobal

/-- `{(j,k) : N_lo ≤ 2^j, N_lo ≤ 2^k}`. -/
@[expose] def lowScalePairIndex (Nlo : ℝ) : Set (ℕ × ℕ) :=
  {p | Nlo ≤ (2 : ℝ) ^ p.1 ∧ Nlo ≤ (2 : ℝ) ^ p.2}

private noncomputable def rhoEpsIntegral (ρ : ℝ → ℝ) (ε s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s, rhoEps ρ ε u

private theorem summable_inv_sq_two_pow : Summable fun j : ℕ => (((2 : ℝ) ^ j) ^ 2)⁻¹ := by
  refine (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).congr
    fun j => ?_
  rw [← pow_mul, mul_comm j 2, pow_mul]
  rw [one_div, inv_pow]
  norm_num

private theorem exists_nat_sixteen_le_sq {ε : ℝ} (hε : 0 < ε) :
    ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → 16 ≤ (ε * (2 : ℝ) ^ k) ^ 2 := by
  obtain ⟨k0, hk0⟩ := pow_unbounded_of_one_lt (4 / ε) (by norm_num : (1 : ℝ) < 2)
  refine ⟨k0, fun k hk => ?_⟩
  have h1 : (2 : ℝ) ^ k0 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have h2 : 4 < ε * 2 ^ k := by rw [mul_comm]; exact (div_lt_iff₀ hε).1 (hk0.trans_le h1)
  nlinarith [h2]

/-- The pair integral vanishes once `L ≥ 4/ε`. -/
private theorem rhoEpsBandPairIntegral_eq_zero_of_large {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : χ ∈ dyadicCutoffClass) {ε K L t : ℝ} (hε : 0 < ε) (hL : 16 ≤ (ε * L) ^ 2) :
    rhoEpsBandPairIntegral ρ χ ε K L t = 0 := by
  unfold rhoEpsBandPairIntegral
  refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s _ => ?_).trans
    intervalIntegral.integral_zero
  have h : rhoEps ρ ε s * dyadicCutoffN χ L s = 0 :=
    rhoEps_mul_chi_sq_eq_zero_of_sixteen_le_sq hρ hχ.2.2.1 hε hL s
  change rhoEpsDyadicCutoffConv ρ ε χ K s * (rhoEps ρ ε s * dyadicCutoffN χ L s) * (s ^ 2)⁻¹ = 0
  rw [h, mul_zero, zero_mul]

/-- Absolute summability over any set of band pairs. -/
theorem summable_indicator_rhoEpsBandPairIntegral {ρ χ : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) (hχ : χ ∈ dyadicCutoffClass) {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t)
    (S : Set (ℕ × ℕ)) :
    Summable (S.indicator fun p : ℕ × ℕ =>
      rhoEpsBandPairIntegral ρ χ ε ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) t) := by
  classical
  obtain ⟨k0, hlarge⟩ := exists_nat_sixteen_le_sq hε
  have hh : Summable fun k : ℕ =>
      if 16 ≤ (ε * (2 : ℝ) ^ k) ^ 2 then (0 : ℝ) else ((2 : ℝ) ^ k) ^ 2 := by
    refine summable_of_ne_finset_zero (s := Finset.range k0) fun k hk => ?_
    rw [ite_eq_left (hlarge k (Nat.le_of_not_gt fun h => hk (Finset.mem_range.mpr h)))]
  have hg := summable_inv_sq_two_pow.mul_left 65536
  have hprod : Summable fun p : ℕ × ℕ => (65536 * (((2 : ℝ) ^ p.1) ^ 2)⁻¹) *
      (if 16 ≤ (ε * (2 : ℝ) ^ p.2) ^ 2 then (0 : ℝ) else ((2 : ℝ) ^ p.2) ^ 2) :=
    summable_mul_of_summable_norm
      (f := fun j : ℕ => 65536 * (((2 : ℝ) ^ j) ^ 2)⁻¹)
      (g := fun k : ℕ => if 16 ≤ (ε * (2 : ℝ) ^ k) ^ 2 then (0 : ℝ) else ((2 : ℝ) ^ k) ^ 2)
      (by simpa only [Real.norm_eq_abs] using hg.abs)
      (by simpa only [Real.norm_eq_abs] using hh.abs)
  refine hprod.of_norm_bounded fun p => ?_
  rw [Real.norm_eq_abs]
  by_cases hp : p ∈ S
  · rw [Set.indicator_of_mem hp]
    split_ifs with h
    · rw [rhoEpsBandPairIntegral_eq_zero_of_large hρ hχ hε h, abs_zero]; positivity
    · exact (abs_rhoEpsBandPairIntegral_le hρ hχ (by positivity) (by positivity) ht).trans_eq
        (by ring)
  · rw [Set.indicator_of_notMem hp, abs_zero]
    split_ifs <;> positivity

/-- For `0 ≤ s ≤ T`, `∑_{2^j ≥ Nlo} (ρ_ε ∗ χ_{2^j})(s) = ∫₀ˢ ρ_ε`. -/
private theorem hasSum_indicator_rhoEpsDyadicCutoffConv {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : χ ∈ dyadicCutoffClass) {ε T Nlo s : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 128)
    (hNlo : IsGreatest {N : ℝ | N ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) ∧
      N ≤ (32 * T) ^ (-(1 / 2 : ℝ))} Nlo) (hs : 0 ≤ s) (hsT : s ≤ T) :
    HasSum ({j : ℕ | Nlo ≤ (2 : ℝ) ^ j}.indicator fun j =>
      rhoEpsDyadicCutoffConv ρ ε χ ((2 : ℝ) ^ j) s) (rhoEpsIntegral ρ ε s) := by
  classical
  set J : Set ℕ := {j : ℕ | Nlo ≤ (2 : ℝ) ^ j} with hJ
  have hpart : ∀ r ∈ Ioc (0 : ℝ) T,
      HasSum (J.indicator fun j => dyadicCutoffN χ ((2 : ℝ) ^ j) r) 1 := fun r hr =>
    hasSum_indicator_chi_sq_ge_lowScale hχ.2.2.1 hχ.2.2.2 hT hT' hNlo hr
  have hL : ∀ j : ℕ, Continuous fun r => rhoEps ρ ε (s - r) * dyadicCutoffN χ ((2 : ℝ) ^ j) r :=
    fun j => ((continuous_rhoEps_of_mem hρ ε).comp (continuous_const.sub continuous_id)).mul
      (continuous_dyadicCutoffN hχ _)
  have hrw : rhoEpsIntegral ρ ε s = ∫ r in (0 : ℝ)..s, rhoEps ρ ε (s - r) := by
    have h := intervalIntegral.integral_comp_sub_left (fun u => rhoEps ρ ε u) (a := 0) (b := s) s
    simp only [sub_self, sub_zero] at h
    exact h.symm
  have key : HasSum (fun j : ℕ => ∫ r in (0 : ℝ)..s, J.indicator
        (fun j => rhoEps ρ ε (s - r) * dyadicCutoffN χ ((2 : ℝ) ^ j) r) j)
      (∫ r in (0 : ℝ)..s, rhoEps ρ ε (s - r)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (bound := fun (j : ℕ) (r : ℝ) => J.indicator (fun j => dyadicCutoffN χ ((2 : ℝ) ^ j) r) j)
      ?_ ?_ ?_ ?_ ?_
    · intro j
      by_cases hj : j ∈ J
      · simp only [Set.indicator_of_mem hj]; exact (hL j).aestronglyMeasurable
      · simp only [Set.indicator_of_notMem hj]; exact aestronglyMeasurable_const
    · intro j
      refine ae_of_all _ fun r hr => ?_
      rw [uIoc_of_le hs] at hr
      by_cases hj : j ∈ J
      · simp only [Set.indicator_of_mem hj]
        have ha := rhoEps_mem_Icc_of_nonneg_lag hρ (ε := ε) (sub_nonneg.2 hr.2)
        have hb := dyadicCutoffN_mem_Icc hχ ((2 : ℝ) ^ j) r
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha.1 hb.1)]
        exact mul_le_of_le_one_left hb.1 ha.2
      · simp only [Set.indicator_of_notMem hj, norm_zero, le_refl]
    · refine ae_of_all _ fun r hr => ?_
      rw [uIoc_of_le hs] at hr
      exact (hpart r ⟨hr.1, hr.2.trans hsT⟩).summable
    · refine intervalIntegrable_iff.2 ((intervalIntegrable_iff.1
        (intervalIntegrable_const (c := (1 : ℝ)))).congr_fun (fun r hr => ?_) measurableSet_uIoc)
      rw [uIoc_of_le hs] at hr
      exact ((hpart r ⟨hr.1, hr.2.trans hsT⟩).tsum_eq).symm
    · refine ae_of_all _ fun r hr => ?_
      rw [uIoc_of_le hs] at hr
      have h := (hpart r ⟨hr.1, hr.2.trans hsT⟩).mul_left (rhoEps ρ ε (s - r))
      rw [mul_one] at h
      convert h using 1
      funext j
      by_cases hj : j ∈ J <;> simp [hj]
  rw [hrw]
  convert key using 1
  funext j
  by_cases hj : j ∈ J
  · simp only [Set.indicator_of_mem hj]; rfl
  · simp only [Set.indicator_of_notMem hj, intervalIntegral.integral_zero]

/-- For fixed `L > 0`, the `j`-sum of the pair integrals equals
`∫₀ᵗ (∫₀ˢ ρ_ε) (ρ_ε χ_L)(s) s⁻²`. Uses dominated convergence with the summable majorant
`16 (K_j²)⁻¹ · χ_L(s) (max s (16L²)⁻¹)⁻²`. -/
private theorem hasSum_indicator_rhoEpsBandPairIntegral {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : χ ∈ dyadicCutoffClass) {ε T t Nlo L : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 128)
    (hNlo : IsGreatest {N : ℝ | N ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) ∧
      N ≤ (32 * T) ^ (-(1 / 2 : ℝ))} Nlo) (hL : 0 < L) (ht : 0 ≤ t) (htT : t ≤ T) :
    HasSum ({j : ℕ | Nlo ≤ (2 : ℝ) ^ j}.indicator fun j =>
      rhoEpsBandPairIntegral ρ χ ε ((2 : ℝ) ^ j) L t)
      (∫ s in (0 : ℝ)..t,
        rhoEpsIntegral ρ ε s * (rhoEps ρ ε s * dyadicCutoffN χ L s) * (s ^ 2)⁻¹) := by
  classical
  set J : Set ℕ := {j : ℕ | Nlo ≤ (2 : ℝ) ^ j} with hJ
  set a : ℝ := (16 * L ^ 2)⁻¹ with ha_def
  have ha : 0 < a := inv_pos.2 (by positivity)
  have hmax : ∀ s, 0 < max s a := fun s => ha.trans_le (le_max_right s a)
  set W : ℝ → ℝ := fun s => dyadicCutoffN χ L s * ((max s a) ^ 2)⁻¹ with hW_def
  have hWc : Continuous W := (continuous_dyadicCutoffN hχ L).mul
    (((continuous_id.max continuous_const).pow 2).inv₀ fun s => (pow_pos (hmax s) 2).ne')
  have hcP : Continuous (rhoEpsIntegral ρ ε) :=
    intervalIntegral.continuous_primitive
      (fun a b => (continuous_rhoEps_of_mem hρ ε).intervalIntegrable a b) 0
  have hFm : ∀ j : ℕ, Measurable fun s : ℝ => rhoEpsDyadicCutoffConv ρ ε χ ((2 : ℝ) ^ j) s *
      (rhoEps ρ ε s * dyadicCutoffN χ L s) * (s ^ 2)⁻¹ := fun j =>
    (((continuous_rhoEpsDyadicCutoffConv hρ hχ ε _).mul
      ((continuous_rhoEps_of_mem hρ ε).mul (continuous_dyadicCutoffN hχ L))).measurable).mul
      (measurable_id.pow_const 2).inv
  have key : HasSum (fun j : ℕ => ∫ s in (0 : ℝ)..t, J.indicator (fun j =>
        rhoEpsDyadicCutoffConv ρ ε χ ((2 : ℝ) ^ j) s * (rhoEps ρ ε s * dyadicCutoffN χ L s) *
          (s ^ 2)⁻¹) j)
      (∫ s in (0 : ℝ)..t, rhoEpsIntegral ρ ε s * (rhoEps ρ ε s * dyadicCutoffN χ L s) *
        (s ^ 2)⁻¹) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (bound := fun (j : ℕ) (s : ℝ) => (16 * (((2 : ℝ) ^ j) ^ 2)⁻¹) * W s) ?_ ?_ ?_ ?_ ?_
    · intro j
      by_cases hj : j ∈ J
      · simp only [Set.indicator_of_mem hj]; exact (hFm j).aestronglyMeasurable
      · simp only [Set.indicator_of_notMem hj]; exact aestronglyMeasurable_const
    · intro j
      refine ae_of_all _ fun s hs => ?_
      rw [uIoc_of_le ht] at hs
      by_cases hj : j ∈ J
      · simp only [Set.indicator_of_mem hj]
        have hr := rhoEps_mem_Icc_of_nonneg_lag hρ (ε := ε) hs.1.le
        have hχs := dyadicCutoffN_mem_Icc hχ L s
        have hw := dyadicCutoffN_mul_inv_sq_eq_max hχ hL s
        have hinv : 0 ≤ ((max s a) ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg _)
        have hc := abs_rhoEpsDyadicCutoffConv_le hρ hχ (ε := ε)
          (show 0 < (2 : ℝ) ^ j by positivity) hs.1.le
        have e : rhoEpsDyadicCutoffConv ρ ε χ ((2 : ℝ) ^ j) s *
            (rhoEps ρ ε s * dyadicCutoffN χ L s) * (s ^ 2)⁻¹ =
            (rhoEpsDyadicCutoffConv ρ ε χ ((2 : ℝ) ^ j) s * rhoEps ρ ε s) * W s := by
          simp only [hW_def, ha_def, ← hw]
          ring
        rw [Real.norm_eq_abs, e, abs_mul, abs_of_nonneg (mul_nonneg hχs.1 hinv)]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hχs.1 hinv)
        rw [abs_mul, abs_of_nonneg hr.1]
        exact (mul_le_mul hc hr.2 hr.1 (by positivity)).trans_eq (mul_one _)
      · simp only [Set.indicator_of_notMem hj, norm_zero]
        exact mul_nonneg (by positivity)
          (mul_nonneg (dyadicCutoffN_mem_Icc hχ L s).1 (inv_nonneg.mpr (sq_nonneg _)))
    · exact ae_of_all _ fun s _ => (summable_inv_sq_two_pow.mul_left 16).mul_right (W s)
    · have e : (fun s => ∑' j : ℕ, (16 * (((2 : ℝ) ^ j) ^ 2)⁻¹) * W s) =
          fun s => (∑' j : ℕ, 16 * (((2 : ℝ) ^ j) ^ 2)⁻¹) * W s := funext fun s => tsum_mul_right
      rw [e]; exact (continuous_const.mul hWc).intervalIntegrable 0 t
    · refine ae_of_all _ fun s hs => ?_
      rw [uIoc_of_le ht] at hs
      have h := (hasSum_indicator_rhoEpsDyadicCutoffConv (ε := ε) hρ hχ hT hT' hNlo hs.1.le
        (hs.2.trans htT)).mul_right ((rhoEps ρ ε s * dyadicCutoffN χ L s) * (s ^ 2)⁻¹)
      rw [← hJ, ← mul_assoc] at h
      convert h using 1
      funext j
      by_cases hj : j ∈ J
      · simp only [Set.indicator_of_mem hj, mul_assoc]
      · simp only [Set.indicator_of_notMem hj, zero_mul]
  convert key using 1
  funext j
  by_cases hj : j ∈ J
  · simp only [Set.indicator_of_mem hj]; rfl
  · simp only [Set.indicator_of_notMem hj, intervalIntegral.integral_zero]

/-- The all-pair cutoff partition identity (TeX L11844–11853, scalar part of
`object:lem-explicit-integrals#flat-coefficient`). -/
theorem tsum_indicator_rhoEpsBandPairIntegral_eq {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : χ ∈ dyadicCutoffClass) {ε T t : ℝ} (hε : 0 < ε) (hT : 0 < T) (hT' : T ≤ 1 / 128)
    (ht : 0 ≤ t) (htT : t ≤ T) :
    (∑' p : ℕ × ℕ, (lowScalePairIndex (lowDyadicScale T)).indicator (fun p =>
        rhoEpsBandPairIntegral ρ χ ε ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) t) p) =
      ∫ s in (0 : ℝ)..t, (∫ u in (0 : ℝ)..s, rhoEps ρ ε u) * rhoEps ρ ε s * (s ^ 2)⁻¹ := by
  classical
  have hNlo := isGreatest_lowDyadicScale hT hT'
  set Nlo := lowDyadicScale T with hNlo_def
  set J : Set ℕ := {j : ℕ | Nlo ≤ (2 : ℝ) ^ j} with hJ
  set A : ℕ × ℕ → ℝ := (lowScalePairIndex Nlo).indicator (fun p =>
    rhoEpsBandPairIntegral ρ χ ε ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) t) with hA
  have hsum : Summable A := summable_indicator_rhoEpsBandPairIntegral hρ hχ hε ht _
  have hAjk : ∀ j k : ℕ, A (j, k) = J.indicator (fun k => J.indicator
      (fun j => rhoEpsBandPairIntegral ρ χ ε ((2 : ℝ) ^ j) ((2 : ℝ) ^ k) t) j) k := by
    intro j k
    by_cases hk : k ∈ J
    · by_cases hj : j ∈ J
      · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hj]
        exact Set.indicator_of_mem (show (j, k) ∈ lowScalePairIndex Nlo from ⟨hj, hk⟩) _
      · rw [Set.indicator_of_mem hk, Set.indicator_of_notMem hj]
        exact Set.indicator_of_notMem (fun (hp : (j, k) ∈ lowScalePairIndex Nlo) => hj hp.1) _
    · rw [Set.indicator_of_notMem hk]
      exact Set.indicator_of_notMem (fun (hp : (j, k) ∈ lowScalePairIndex Nlo) => hk hp.2) _
  have hswap : (∑' p, A p) = ∑' k : ℕ, ∑' j : ℕ, A (j, k) := by
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq A]
    exact ((Equiv.prodComm ℕ ℕ).summable_iff.2 hsum).tsum_prod
  set g : ℕ → ℝ → ℝ := fun k s => rhoEpsIntegral ρ ε s *
    (rhoEps ρ ε s * dyadicCutoffN χ ((2 : ℝ) ^ k) s) * (s ^ 2)⁻¹ with hg_def
  have hinner : ∀ k : ℕ, (∑' j : ℕ, A (j, k)) =
      J.indicator (fun k => ∫ s in (0 : ℝ)..t, g k s) k := by
    intro k
    by_cases hk : k ∈ J
    · simp only [hAjk, Set.indicator_of_mem hk]
      exact (hasSum_indicator_rhoEpsBandPairIntegral (ε := ε) hρ hχ hT hT' hNlo
        (show 0 < (2 : ℝ) ^ k by positivity) ht htT).tsum_eq
    · simp only [hAjk, Set.indicator_of_notMem hk, tsum_zero]
  rw [hswap, tsum_congr hinner]
  obtain ⟨k0, hlarge⟩ := exists_nat_sixteen_le_sq hε
  have hzero_g : ∀ k : ℕ, k0 ≤ k → ∀ s, g k s = 0 := fun k hk s => by
    have h : rhoEps ρ ε s * dyadicCutoffN χ ((2 : ℝ) ^ k) s = 0 :=
      rhoEps_mul_chi_sq_eq_zero_of_sixteen_le_sq hρ hχ.2.2.1 hε (hlarge k hk) s
    simp only [hg_def, h, mul_zero, zero_mul]
  have hzero : ∀ k ∉ Finset.range k0,
      J.indicator (fun k => ∫ s in (0 : ℝ)..t, g k s) k = 0 := by
    intro k hk
    have hkk : k0 ≤ k := Nat.le_of_not_gt fun h => hk (Finset.mem_range.mpr h)
    by_cases hkJ : k ∈ J
    · rw [Set.indicator_of_mem hkJ]
      simp only [hzero_g k hkk, intervalIntegral.integral_zero]
    · exact Set.indicator_of_notMem hkJ _
  rw [tsum_eq_sum hzero]
  have hP : Continuous (rhoEpsIntegral ρ ε) :=
    intervalIntegral.continuous_primitive
      (fun a b => (continuous_rhoEps_of_mem hρ ε).intervalIntegrable a b) 0
  have hgint : ∀ k : ℕ,
      IntervalIntegrable (fun s => J.indicator (fun k => g k s) k) volume 0 t := by
    intro k
    by_cases hkJ : k ∈ J
    · simp only [Set.indicator_of_mem hkJ]
      have hInt := intervalIntegrable_mul_dyadicCutoffN_inv_sq hχ
        (A := fun s => rhoEpsIntegral ρ ε s * rhoEps ρ ε s)
        (hP.mul (continuous_rhoEps_of_mem hρ ε)) (L := (2 : ℝ) ^ k) (by positivity) 0 t
      simpa only [hg_def, mul_assoc] using hInt
    · simp only [Set.indicator_of_notMem hkJ]; exact intervalIntegrable_const
  calc ∑ k ∈ Finset.range k0, J.indicator (fun k => ∫ s in (0 : ℝ)..t, g k s) k
      = ∑ k ∈ Finset.range k0, ∫ s in (0 : ℝ)..t, J.indicator (fun k => g k s) k :=
        Finset.sum_congr rfl fun k _ => by
          by_cases hkJ : k ∈ J <;> simp [hkJ]
    _ = ∫ s in (0 : ℝ)..t, ∑ k ∈ Finset.range k0, J.indicator (fun k => g k s) k :=
        (intervalIntegral.integral_finsetSum fun k _ => hgint k).symm
    _ = ∫ s in (0 : ℝ)..t, rhoEpsIntegral ρ ε s * rhoEps ρ ε s * (s ^ 2)⁻¹ := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le ht] at hs
        rcases hs.1.eq_or_lt with h0 | hpos
        · have hP0 : rhoEpsIntegral ρ ε s = 0 := by
            rw [← h0]; exact intervalIntegral.integral_same
          simp [hg_def, hP0]
        · have hpart : HasSum (J.indicator (fun k => dyadicCutoffN χ ((2 : ℝ) ^ k) s)) 1 :=
            hasSum_indicator_chi_sq_ge_lowScale hχ.2.2.1 hχ.2.2.2 hT hT' hNlo
              (u := s) ⟨hpos, hs.2.trans htT⟩
          have h := hpart.mul_left (rhoEpsIntegral ρ ε s * rhoEps ρ ε s * (s ^ 2)⁻¹)
          rw [mul_one] at h
          have hz : ∀ k ∉ Finset.range k0, J.indicator (fun k => g k s) k = 0 := fun k hk => by
            by_cases hkJ : k ∈ J
            · rw [Set.indicator_of_mem hkJ]
              exact hzero_g k (Nat.le_of_not_gt fun h => hk (Finset.mem_range.mpr h)) s
            · exact Set.indicator_of_notMem hkJ _
          have hfin : HasSum (fun k => J.indicator (fun k => g k s) k)
              (∑ k ∈ Finset.range k0, J.indicator (fun k => g k s) k) :=
            hasSum_sum_of_ne_finset_zero hz
          apply hfin.unique
          convert h using 1
          funext k
          by_cases hkJ : k ∈ J
          · simp only [Set.indicator_of_mem hkJ, hg_def]
            ring
          · simp only [Set.indicator_of_notMem hkJ, mul_zero]

end YangMillsGlobal

end
