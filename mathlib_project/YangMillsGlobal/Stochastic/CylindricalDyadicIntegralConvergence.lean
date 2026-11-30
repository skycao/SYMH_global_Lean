/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalCutoffComparison

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Convergence of the time-integrated dyadic linear bands

For each fixed band the coarse cutoffs give zero and the fine cutoffs
give the common plateau value. Five consecutive cutoff indices
therefore dominate the absolute value uniformly over all cutoffs.
Integrating their first moments gives a geometric, summable bound.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

private theorem dyadic_inv_sq (n : ℕ) :
    (((2 : ℝ) ^ n) ^ 2)⁻¹ = (((1 / 2 : ℝ) ^ n) ^ 2) := by
  rw [← inv_pow ((2 : ℝ) ^ n) 2, ← inv_pow (2 : ℝ) n]
  norm_num

private theorem dyadic_cutoff_plateau {k n : ℕ} (h : n + 3 ≤ k) :
    2 * ((1 / 2 : ℝ) ^ k) ^ 2 ≤ (((2 : ℝ) ^ n) ^ 2)⁻¹ / 16 := by
  have hp := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num) h
  have hq := pow_le_pow_left₀ (by positivity : 0 ≤ (1 / 2 : ℝ) ^ k) hp 2
  rw [dyadic_inv_sq]
  rw [pow_add (1 / 2 : ℝ) n 3] at hq
  norm_num at hq
  nlinarith only [hq, sq_nonneg ((1 / 2 : ℝ) ^ n)]

private theorem dyadic_cutoff_high {k n : ℕ} (h : k + 2 ≤ n) :
    16 * (((2 : ℝ) ^ n) ^ 2)⁻¹ ≤ ((1 / 2 : ℝ) ^ k) ^ 2 := by
  have hp := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num) h
  have hq := pow_le_pow_left₀ (by positivity : 0 ≤ (1 / 2 : ℝ) ^ n) hp 2
  rw [dyadic_inv_sq]
  rw [pow_add (1 / 2 : ℝ) k 2] at hq
  norm_num at hq
  nlinarith only [hq]

/-- The cutoff at index `k` removes every band at index at least `k + 2`. -/
theorem lagLocalizedCovariantHeatKernel_dyadic_eq_zero
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (q : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    {k j : ℕ} (hk : k + 2 ≤ j) (t : ℝ) (x : Torus2) :
    lagLocalizedCovariantHeatKernel q ρ χ ((1 / 2 : ℝ) ^ k) ((2 : ℝ) ^ j) t x = 0 :=
  lagLocalizedCovariantHeatKernel_eq_zero_of_high_scale q hρ hχ
    (by positivity) (by positivity) (dyadic_cutoff_high hk) t x

/-- At the fine cutoff indices the localized kernel is the dyadic band
with its temporal regularizer removed. -/
theorem lagLocalizedCovariantHeatKernel_dyadic_eq_unregulated
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (q : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    {k j : ℕ} (hk : j + 3 ≤ k) (t : ℝ) (x : Torus2) :
    lagLocalizedCovariantHeatKernel q ρ χ ((1 / 2 : ℝ) ^ k) ((2 : ℝ) ^ j) t x =
      fun s y => χ (((2 : ℝ) ^ j) ^ 2 * (t - s)) • q s y t x := by
  funext s y
  let N := (2 : ℝ) ^ j
  let η := (1 / 2 : ℝ) ^ k
  change (rhoEps ρ η (t - s) * χ (N ^ 2 * (t - s))) • q s y t x =
    χ (N ^ 2 * (t - s)) • q s y t x
  by_cases h : χ (N ^ 2 * (t - s)) = 0
  · rw [h, mul_zero]
  · have hN : 0 < N := by dsimp only [N]; positivity
    have hn := (hχ h).1
    have hl : (N ^ 2)⁻¹ / 16 ≤ t - s := by
      rw [show (N ^ 2)⁻¹ / 16 = (1 / 16 : ℝ) / N ^ 2 by field_simp [hN.ne']]
      exact (div_le_iff₀ (pow_pos hN _)).2 (by simpa only [mul_comm] using hn)
    have hp : 2 * η ^ 2 ≤ (N ^ 2)⁻¹ / 16 := dyadic_cutoff_plateau hk
    rw [rhoEps_eq_one_of_two_sq_le_lag hρ (by dsimp only [η]; positivity)
      (hp.trans hl), one_mul]

private theorem tsum_ofReal_geometric_half (A : ℝ) (hA : 0 ≤ A) (m : ℕ) :
    (∑' n : ℕ, ENNReal.ofReal (A * (1 / 2 : ℝ) ^ (m + n))) =
      ENNReal.ofReal (2 * A * (1 / 2 : ℝ) ^ m) := by
  simp only [pow_add, ← mul_assoc]
  have hSum := (summable_geometric_of_lt_one
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)).mul_left (A * (1 / 2 : ℝ) ^ m)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hSum, tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)]
  congr 1
  ring

private theorem ae_convergence_and_tail_of_dyadic_band_bounds
    {Ω Y : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup Y] [CompleteSpace Y]
    (A : ℕ → ℕ → Ω → Y) (M : ℝ) (hM : 0 ≤ M)
    (hMeas : ∀ k n, AEStronglyMeasurable (A k n) P)
    (hL1 : ∀ k n, (∫⁻ ω, ‖A k n ω‖ₑ ∂P) ≤ ENNReal.ofReal (M * (1 / 2 : ℝ) ^ n))
    (hZero : ∀ k n, k + 2 ≤ n → A k n =ᵐ[P] 0)
    (hPlateau : ∀ k n, n + 3 ≤ k → A k n =ᵐ[P] A (n + 3) n) :
    (∀ᵐ ω ∂P,
      (∀ k n, k + 2 ≤ n → A k n ω = 0) ∧
      (∀ k n, n + 3 ≤ k → A k n ω = A (n + 3) n ω) ∧
      Summable (fun n => ‖A (n + 3) n ω‖) ∧
      Tendsto (fun k => ∑ n ∈ Finset.range (k + 2), A k n ω)
        atTop (𝓝 (∑' n, A (n + 3) n ω)) ∧
      Tendsto (fun m => ⨆ k, ∑' n, ‖A k (m + n) ω‖ₑ) atTop (𝓝 0)) ∧
    ∀ m {z : ℝ}, 0 < z →
      P {ω | ENNReal.ofReal z ≤ ⨆ k, ∑' n, ‖A k (m + n) ω‖ₑ} ≤
        ENNReal.ofReal (10 * M * (1 / 2 : ℝ) ^ m / z) := by
  let E (n : ℕ) (ω : Ω) : ℝ≥0 := ∑ j ∈ Finset.range 5, ‖A (n - 1 + j) n ω‖₊
  let R (m : ℕ) (ω : Ω) : ℝ≥0∞ := ∑' n, (E (m + n) ω : ℝ≥0∞)
  let U (m : ℕ) (ω : Ω) : ℝ≥0∞ := ⨆ k, ∑' n, ‖A k (m + n) ω‖ₑ
  have hE (n : ℕ) (ω : Ω) :
      (E n ω : ℝ≥0∞) = ∑ j ∈ Finset.range 5, ‖A (n - 1 + j) n ω‖ₑ := by
    simp only [E, ENNReal.ofNNReal_finsetSum, enorm_eq_nnnorm]
  have hEmeas (n : ℕ) : AEMeasurable (fun ω => (E n ω : ℝ≥0∞)) P := by
    simp only [hE]
    exact Finset.aemeasurable_fun_sum _ (fun j _ => (hMeas (n - 1 + j) n).enorm)
  have hEbound (n : ℕ) :
      (∫⁻ ω, (E n ω : ℝ≥0∞) ∂P) ≤ ENNReal.ofReal (5 * M * (1 / 2 : ℝ) ^ n) := by
    simp_rw [hE]
    rw [lintegral_finsetSum' _ (fun j _ => (hMeas (n - 1 + j) n).enorm)]
    calc
      _ ≤ ∑ _j ∈ Finset.range 5, ENNReal.ofReal (M * (1 / 2 : ℝ) ^ n) :=
        Finset.sum_le_sum fun j _ => hL1 (n - 1 + j) n
      _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          show ((5 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (5 : ℝ) by norm_num,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
  have hRmeas (m : ℕ) : AEMeasurable (R m) P :=
    AEMeasurable.tsum (fun n => hEmeas (m + n))
  have hRbound (m : ℕ) :
      (∫⁻ ω, R m ω ∂P) ≤ ENNReal.ofReal (10 * M * (1 / 2 : ℝ) ^ m) := by
    change (∫⁻ ω, ∑' n, (E (m + n) ω : ℝ≥0∞) ∂P) ≤ _
    rw [lintegral_tsum (fun n => hEmeas (m + n))]
    refine (tsum_le_tsum (fun n => hEbound (m + n))).trans_eq ?_
    rw [tsum_ofReal_geometric_half _ (by positivity)]
    congr 1
    ring
  have hZ : ∀ᵐ ω ∂P, ∀ k n, k + 2 ≤ n → A k n ω = 0 := by
    refine ae_all_iff.2 fun k => ae_all_iff.2 fun n => ?_
    by_cases h : k + 2 ≤ n
    · exact (hZero k n h).mono (fun _ hz _ => hz)
    · exact ae_of_all _ fun _ hn => (h hn).elim
  have hP : ∀ᵐ ω ∂P, ∀ k n, n + 3 ≤ k → A k n ω = A (n + 3) n ω := by
    refine ae_all_iff.2 fun k => ae_all_iff.2 fun n => ?_
    by_cases h : n + 3 ≤ k
    · exact (hPlateau k n h).mono (fun _ hp _ => hp)
    · exact ae_of_all _ fun _ hk => (h hk).elim
  have hBound : ∀ᵐ ω ∂P, ∀ k n, ‖A k n ω‖ₑ ≤ (E n ω : ℝ≥0∞) := by
    filter_upwards [hZ, hP] with ω hz hp
    intro k n
    by_cases h : k + 2 ≤ n
    · rw [hz k n h, enorm_zero]
      exact zero_le
    let k' := min k (n + 3)
    have hlow : n - 1 ≤ k' := le_min (by omega) (by omega)
    have hhigh : k' ≤ n + 3 := min_le_right _ _
    have he : A k n ω = A k' n ω := by
      by_cases hk : k ≤ n + 3
      · simp only [k', min_eq_left hk]
      · simpa only [k', min_eq_right (le_of_not_ge hk)] using hp k n (le_of_not_ge hk)
    let j := k' - (n - 1)
    have hj : j ∈ Finset.range 5 := Finset.mem_range.2 (by dsimp only [j]; omega)
    have hk' : n - 1 + j = k' := by dsimp only [j]; omega
    rw [he, hE, ← hk']
    exact Finset.single_le_sum (f := fun i => ‖A (n - 1 + i) n ω‖ₑ)
      (fun _ _ => zero_le) hj
  have hUR (ω : Ω) (hω : ∀ k n, ‖A k n ω‖ₑ ≤ (E n ω : ℝ≥0∞)) (m : ℕ) :
      U m ω ≤ R m ω :=
    iSup_le fun k => tsum_le_tsum (fun n => hω k (m + n))
  have hFinite : ∀ᵐ ω ∂P, (∑' n, (E n ω : ℝ≥0∞)) < ∞ := by
    have h := ae_lt_top' (hRmeas 0) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hRbound 0))
    simpa only [R, zero_add] using h
  refine ⟨?_, ?_⟩
  · filter_upwards [hZ, hP, hBound, hFinite] with ω hz hp hω hfin
    have hs : Summable (fun n => (E n ω : ℝ)) :=
      ENNReal.tsum_coe_ne_top_iff_summable_coe.1 hfin.ne
    have hn (k n : ℕ) : ‖A k n ω‖ ≤ (E n ω : ℝ) := by
      have h : ‖A k n ω‖₊ ≤ E n ω :=
        ENNReal.coe_le_coe.1 (by simpa only [enorm_eq_nnnorm] using hω k n)
      exact NNReal.coe_le_coe.2 h
    have hsum : Summable (fun n => ‖A (n + 3) n ω‖) :=
      hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hn (n + 3) n)
    refine ⟨hz, hp, hsum, ?_, ?_⟩
    · have ht (n : ℕ) : Tendsto (fun k => A k n ω) atTop (𝓝 (A (n + 3) n ω)) := by
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop (n + 3)] with k hk
        exact (hp k n hk).symm
      have hlim := tendsto_tsum_of_dominated_convergence hs ht (Eventually.of_forall hn)
      have he (k : ℕ) : (∑' n, A k n ω) = ∑ n ∈ Finset.range (k + 2), A k n ω :=
        tsum_eq_sum (fun n hn => hz k n (le_of_not_gt (fun h => hn (Finset.mem_range.2 h))))
      simpa only [he] using hlim
    · have hlim := ENNReal.tendsto_sum_nat_add (fun n => (E n ω : ℝ≥0∞)) hfin.ne
      have hR : Tendsto (fun m => R m ω) atTop (𝓝 0) := by
        simpa only [R, add_comm] using hlim
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds hR (fun _ => zero_le) (hUR ω hω)
  · intro m z hz
    have hm : AEMeasurable (U m) P :=
      AEMeasurable.iSup (fun k => AEMeasurable.tsum (fun n => (hMeas k (m + n)).enorm))
    have hInt : (∫⁻ ω, U m ω ∂P) ≤ ENNReal.ofReal (10 * M * (1 / 2 : ℝ) ^ m) :=
      (lintegral_mono_ae (hBound.mono (fun ω hω => hUR ω hω m))).trans (hRbound m)
    exact (meas_ge_le_lintegral_div hm (ENNReal.ofReal_pos.2 hz).ne' ENNReal.ofReal_ne_top).trans
      (by rw [ENNReal.ofReal_div_of_pos hz]; gcongr)

private theorem gaussian_dyadic_bound
    {C dT G : ℝ} (hC : 0 ≤ C) (hdT : 0 ≤ dT) (hG : 0 ≤ G) (d n : ℕ) :
    Real.sqrt (4 * (d : ℝ) * C * dT * min dT (((2 : ℝ) ^ n) ^ 2)⁻¹) * G ≤
      (Real.sqrt (4 * (d : ℝ) * C * dT) * G) * (1 / 2 : ℝ) ^ n := by
  let K := 4 * (d : ℝ) * C * dT
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  change Real.sqrt (K * min dT (((2 : ℝ) ^ n) ^ 2)⁻¹) * G ≤
    (Real.sqrt K * G) * (1 / 2 : ℝ) ^ n
  calc
    _ ≤ Real.sqrt (K * (((2 : ℝ) ^ n) ^ 2)⁻¹) * G :=
      mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (min_le_right _ _) hK)) hG
    _ = _ := by
      rw [Real.sqrt_mul hK, dyadic_inv_sq, Real.sqrt_sq (by positivity)]
      ring

section Curvature

variable {n : ℕ} {𝔤 E Ω : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- For a fixed spatial point and deterministic time interval, the finite
sum of the time-integrated localized linear bands has an almost-sure limit
as the dyadic cutoff is removed. The limit is the absolutely convergent
series of the stabilized bands. The absolute tail is uniform over the
countable dyadic cutoffs, with a geometric first-moment Markov bound. -/
theorem IsInitialClassFlow.exists_ae_dyadic_integrated_curvatureBands_tendsto
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
    {w : Ω → ℝ → TestDual (OneFormVal 𝔤)} (hW : IsCylindricalWiener 𝓕 P w)
    {S : YMHSetting n 𝔤 E} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) :
    let G := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
      (∫ r in 0..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖))
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass →
      ContDiff ℝ (⊤ : ℕ∞) χ → (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) →
      Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∀ (x : Torus2) {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T →
      let M := Real.sqrt (4 * (Module.finrank ℝ (OneFormVal 𝔤) : ℝ) * C * (b - a)) * G
      ∃ X : ℕ → ℕ → ℝ × Ω → OneFormVal 𝔤,
        (∀ k j, Measurable (X k j)) ∧
        (∀ k j, ∀ t ∈ Ioc (0 : ℝ) T, ∀ᵐ ω ∂P,
          Tendsto (fun r => noisePathIntegral (w ω)
            (lagLocalizedCovariantHeatKernel q ρ χ ((1 / 2 : ℝ) ^ k) ((2 : ℝ) ^ j) t x) r t)
              (𝓝[>] (0 : ℝ)) (𝓝 (X k j (t, ω)))) ∧
        (∀ j, ∀ t ∈ Ioc (0 : ℝ) T, ∀ᵐ ω ∂P,
          Tendsto (fun r => noisePathIntegral (w ω)
            (fun s y => χ (((2 : ℝ) ^ j) ^ 2 * (t - s)) • q s y t x) r t)
              (𝓝[>] (0 : ℝ)) (𝓝 (X (j + 3) j (t, ω)))) ∧
        let A (k j : ℕ) (ω : Ω) := ∫ t in a..b, X k j (t, ω)
        (AEMeasurable (fun ω => ∑' j, A (j + 3) j ω) P) ∧
        (∀ᵐ ω ∂P,
          (∀ k j, IntervalIntegrable (fun t => X k j (t, ω)) volume a b) ∧
          (∀ k j, k + 2 ≤ j → A k j ω = 0) ∧
          (∀ k j, j + 3 ≤ k → A k j ω = A (j + 3) j ω) ∧
          Summable (fun j => ‖A (j + 3) j ω‖) ∧
          Tendsto (fun k => ∑ j ∈ Finset.range (k + 2), A k j ω)
            atTop (𝓝 (∑' j, A (j + 3) j ω)) ∧
          Tendsto (fun m => ⨆ k, ∑' j, ‖A k (m + j) ω‖ₑ) atTop (𝓝 0)) ∧
        ∀ m {z : ℝ}, 0 < z →
          P {ω | ENNReal.ofReal z ≤ ⨆ k, ∑' j, ‖A k (m + j) ω‖ₑ} ≤
            ENNReal.ofReal (10 * M * (1 / 2 : ℝ) ^ m / z) := by
  intro G
  obtain ⟨C, hC, hBand⟩ :=
    hI.exists_measurable_timeIntegral_lagLocalizedCurvature_le hW hκ hT hq
  refine ⟨C, hC, ?_⟩
  intro ρ χ hρ hχsmooth hχ hSupp x a b ha hab hb M
  let Y := OneFormVal 𝔤
  let I := Fin (Module.finrank ℝ Y)
  let : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  let ε (k : ℕ) := (1 / 2 : ℝ) ^ k
  let N (j : ℕ) := (2 : ℝ) ^ j
  have hε (k : ℕ) : 0 < ε k := by dsimp only [ε]; positivity
  have hN (j : ℕ) : 0 < N j := by dsimp only [N]; positivity
  choose F X hMeas hRow _hFixed hPath hTime using
    (fun k j : ℕ => hBand hρ hχsmooth hχ hSupp (ε k) (N j) (hN j) x)
  let A (k j : ℕ) (ω : Ω) := ∫ t in a..b, X k j (t, ω)
  let D (k j : ℕ) (i : I) := ∫ t in Ioc a b, F k j t i
  have hInterval (k j : ℕ) : ∀ᵐ ω ∂P,
      IntervalIntegrable (fun t => X k j (t, ω)) volume a b ∧
      A k j ω = hW.cylindricalVectorIntegral (D k j) ω :=
    (hTime k j ha hab hb).2.1
  have hEq (k j : ℕ) : A k j =ᵐ[P] hW.cylindricalVectorIntegral (D k j) :=
    (hInterval k j).mono (fun _ h => h.2)
  have hm (k j : ℕ) : AEStronglyMeasurable (A k j) P :=
    (hW.stronglyMeasurable_cylindricalVectorIntegral (D k j)).aestronglyMeasurable.congr
      (hEq k j).symm
  have hL1 (k j : ℕ) : (∫⁻ ω, ‖A k j ω‖ₑ ∂P) ≤
      ENNReal.ofReal (M * (1 / 2 : ℝ) ^ j) := by
    rw [← eLpNorm_one_eq_lintegral_enorm (hm k j)]
    refine (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
    have h₂ := (hTime k j ha hab hb).2.2 2 le_rfl
    rw [show (2 : ℝ) + 2 = 4 by norm_num, show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] at h₂
    refine h₂.trans (ENNReal.ofReal_le_ofReal ?_)
    exact gaussian_dyadic_bound hC.le (sub_nonneg.2 hab) (Real.exp_nonneg _) _ _
  have hPhys (t : ℝ) (ht : t ∈ Ioc a b) : t ∈ Icc (0 : ℝ) T :=
    ⟨ha.trans ht.1.le, ht.2.trans hb⟩
  have hAE₀ : hW.cylindricalVectorIntegral (fun _ => 0) =ᵐ[P] 0 := by
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)] with ω hw
    simp only [IsCylindricalWiener.cylindricalVectorIntegral, map_zero, hw, Pi.zero_apply,
      zero_smul, Finset.sum_const_zero]
  have hZero (k j : ℕ) (h : k + 2 ≤ j) : A k j =ᵐ[P] 0 := by
    have hD : D k j = fun _ => 0 := by
      funext i
      calc
        _ = ∫ t in Ioc a b, (0 : cylindricalIntervalClosure Y) := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))]
            with t ht
          have hK := lagLocalizedCovariantHeatKernel_dyadic_eq_zero q hρ hSupp h t x
          have hr := hRow k j t (hPhys t ht) i
          rw [hK] at hr
          have hz : cylindricalKernelRowOn
              (0 : ℝ → Torus2 → Y →L[ℝ] Y) i 0 t = 0 := by
            funext z
            let V : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) t
            change V.indicator (cylindricalKernelRow 0 i) z = 0
            by_cases hV : z ∈ V
            · rw [indicator_of_mem hV, cylindricalKernelRow_eq_adjoint]
              simp
            · exact indicator_of_notMem hV _
          rw [hz] at hr
          exact Subtype.ext (Lp.ext (hr.trans (Lp.coeFn_zero (E := Y) (p := 2)
            (μ := (volume : Measure (ℝ × Torus2)))).symm))
        _ = _ := integral_zero ℝ (cylindricalIntervalClosure Y)
    have hA := hEq k j
    rw [hD] at hA
    exact hA.trans hAE₀
  have hPlateau (k j : ℕ) (h : j + 3 ≤ k) : A k j =ᵐ[P] A (j + 3) j := by
    have hD : D k j = D (j + 3) j := by
      funext i
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))]
        with t ht
      have hP : 2 * max (ε k ^ 2) (ε (j + 3) ^ 2) ≤ (N j ^ 2)⁻¹ / 16 := by
        rcases le_total (ε k ^ 2) (ε (j + 3) ^ 2) with hl | hl
        · rw [max_eq_right hl]
          exact dyadic_cutoff_plateau (k := j + 3) le_rfl
        · rw [max_eq_left hl]
          exact dyadic_cutoff_plateau h
      have hk := lagLocalizedCovariantHeatKernel_eq_of_plateau q hρ hρ hSupp
        (hε k) (hε (j + 3)) (hN j) hP t x
      have hr := hRow k j t (hPhys t ht) i
      rw [hk] at hr
      exact Subtype.ext (Lp.ext (hr.trans (hRow (j + 3) j t (hPhys t ht) i).symm))
    have hA := hEq k j
    rw [hD] at hA
    exact hA.trans (hEq (j + 3) j).symm
  have hM : 0 ≤ M := mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)
  obtain ⟨hConv, hTail⟩ :=
    ae_convergence_and_tail_of_dyadic_band_bounds A M hM hm hL1 hZero hPlateau
  refine ⟨X, hMeas, hPath, ?_, ?_, ?_, hTail⟩
  · intro j t ht
    have h := hPath (j + 3) j t ht
    change ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (w ω)
      (lagLocalizedCovariantHeatKernel q ρ χ ((1 / 2 : ℝ) ^ (j + 3)) ((2 : ℝ) ^ j) t x) r t)
      (𝓝[>] (0 : ℝ)) (𝓝 (X (j + 3) j (t, ω))) at h
    rwa [lagLocalizedCovariantHeatKernel_dyadic_eq_unregulated q hρ hSupp le_rfl t x] at h
  · exact AEMeasurable.tsum (fun j => (hm (j + 3) j).aemeasurable)
  · have hAll : ∀ᵐ ω ∂P, ∀ k j, IntervalIntegrable (fun t => X k j (t, ω)) volume a b :=
      ae_all_iff.2 fun k => ae_all_iff.2 fun j => (hInterval k j).mono (fun _ h => h.1)
    exact hAll.and hConv

end Curvature

end YangMillsGlobal
