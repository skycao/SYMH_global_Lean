/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalDyadicIntegralConvergence

import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Interval.Finset.Nat

/-!
# Independence of the cutoff profile for integrated curvature bands

Two profiles with the same cutoff scale agree away from the common
transition interval. At most four dyadic bands can contribute to their
finite-sum difference. Both limiting sums use the same unregulated rows
and the same Wiener process.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

private theorem ae_eq_intervalIntegral_of_ae_eq_sections
    {Ω Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] {X Z : ℝ × Ω → Y} (hX : Measurable X) (hZ : Measurable Z)
    {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Ioc a b, (fun ω => X (t, ω)) =ᵐ[P] fun ω => Z (t, ω)) :
    (fun ω => ∫ t in a..b, X (t, ω)) =ᵐ[P] fun ω => ∫ t in a..b, Z (t, ω) := by
  let η : Measure ℝ := volume.restrict (Ioc a b)
  have hp : MeasurableSet {p : ℝ × Ω | X p = Z p} := measurableSet_eq_fun hX hZ
  have hSec : ∀ᵐ t ∂η, ∀ᵐ ω ∂P, X (t, ω) = Z (t, ω) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))]
      with t ht
    exact h t ht
  have hSwapped : ∀ᵐ ω ∂P, ∀ᵐ t ∂η, X (t, ω) = Z (t, ω) :=
    (Measure.ae_ae_comm (p := fun t ω => X (t, ω) = Z (t, ω)) hp).1 hSec
  filter_upwards [hSwapped] with ω hω
  simpa only [intervalIntegral.integral_of_le hab] using integral_congr_ae hω

private theorem ae_eq_intervalIntegral_of_common_limits
    {Ω Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] {X Z : ℝ × Ω → Y} (hX : Measurable X) (hZ : Measurable Z)
    {a b : ℝ} (hab : a ≤ b) (A : ℝ → Ω → ℝ → Y)
    (hA : ∀ t ∈ Ioc a b, ∀ᵐ ω ∂P, Tendsto (A t ω) (𝓝[>] (0 : ℝ)) (𝓝 (X (t, ω))))
    (hB : ∀ t ∈ Ioc a b, ∀ᵐ ω ∂P, Tendsto (A t ω) (𝓝[>] (0 : ℝ)) (𝓝 (Z (t, ω)))) :
    (fun ω => ∫ t in a..b, X (t, ω)) =ᵐ[P] fun ω => ∫ t in a..b, Z (t, ω) := by
  apply ae_eq_intervalIntegral_of_ae_eq_sections hX hZ hab
  intro t ht
  filter_upwards [hA t ht, hB t ht] with ω h₁ h₂
  exact tendsto_nhds_unique h₁ h₂

private theorem eLpNorm_dyadic_profile_sub_sum_le
    {Ω Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup Y]
    (A B : ℕ → Ω → Y) (k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {D : ℝ}
    (hLow : ∀ j, j + 3 ≤ k → A j =ᵐ[P] B j)
    (hBand : ∀ j, eLpNorm (fun ω => A j ω - B j ω) p P ≤ ENNReal.ofReal D) :
    eLpNorm (fun ω => (∑ j ∈ Finset.range (k + 2), A j ω) -
      ∑ j ∈ Finset.range (k + 2), B j ω) p P ≤ ENNReal.ofReal (4 * D) := by
  let s := Finset.Ico (k - 2) (k + 2)
  have hs : s ⊆ Finset.range (k + 2) :=
    fun j hj => Finset.mem_range.2 (Finset.mem_Ico.1 hj).2
  have hc : s.card ≤ 4 := by
    change (Finset.Ico (k - 2) (k + 2)).card ≤ _
    rw [Nat.card_Ico]
    omega
  have hl : ∀ᵐ ω ∂P, ∀ j, j + 3 ≤ k → A j ω = B j ω := by
    refine ae_all_iff.2 fun j => ?_
    by_cases h : j + 3 ≤ k
    · exact (hLow j h).mono (fun _ h' _ => h')
    · exact ae_of_all _ fun _ h' => (h h').elim
  have he :
      (fun ω => (∑ j ∈ Finset.range (k + 2), A j ω) -
        ∑ j ∈ Finset.range (k + 2), B j ω) =ᵐ[P]
        fun ω => ∑ j ∈ s, (A j ω - B j ω) := by
    filter_upwards [hl] with ω hω
    rw [← Finset.sum_sub_distrib]
    symm
    apply Finset.sum_subset hs
    intro j hj hj'
    have hjlt := Finset.mem_range.1 hj
    have hjlo : ¬ k - 2 ≤ j := fun h => hj' (Finset.mem_Ico.2 ⟨h, hjlt⟩)
    exact sub_eq_zero.2 (hω j (by omega))
  rw [eLpNorm_congr_ae he]
  calc
    _ ≤ ∑ j ∈ s, eLpNorm (fun ω => A j ω - B j ω) p P := by
      have hsum : (fun ω => ∑ j ∈ s, (A j ω - B j ω)) =
          ∑ j ∈ s, fun ω => A j ω - B j ω := by
        funext ω
        rw [Finset.sum_apply]
      rw [hsum]
      exact eLpNorm_sum_le hp
    _ ≤ ∑ _j ∈ s, ENNReal.ofReal D := Finset.sum_le_sum (fun j _ => hBand j)
    _ = (s.card : ℝ≥0∞) * ENNReal.ofReal D := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((4 : ℕ) : ℝ≥0∞) * ENNReal.ofReal D :=
      mul_le_mul' (by exact_mod_cast hc) le_rfl
    _ = _ := by
      rw [show ((4 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (4 : ℝ) by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]

private theorem profile_band_moment_le
    {C G dT p ε N : ℝ} (hC : 0 ≤ C) (hG : 0 ≤ G) (hdT : 0 ≤ dT)
    (hp : 2 ≤ p) (hε : 0 < ε) (d : ℕ) :
    let l := max ((N ^ 2)⁻¹ / 16) (min (ε ^ 2) (ε ^ 2))
    let u := min (16 * (N ^ 2)⁻¹) (2 * max (ε ^ 2) (ε ^ 2))
    let width := max 0 (u - l)
    Real.sqrt ((p + 2) * (d : ℝ) * (dT * min dT (2 * width) *
      (C * G ^ 2 * (width / l)))) ≤
      Real.sqrt (2 * (p + 2) * (d : ℝ) * C * dT) * G * ε := by
  intro l u width
  have hl : 0 < l := (pow_pos hε 2).trans_le
    (by dsimp only [l]; rw [min_self]; exact le_max_right _ _)
  have hl' : ε ^ 2 ≤ l := by dsimp only [l]; rw [min_self]; exact le_max_right _ _
  have hu : u ≤ 2 * ε ^ 2 := by dsimp only [u]; rw [max_self]; exact min_le_right _ _
  have hw : 0 ≤ width := le_max_left _ _
  have hw' : width ≤ ε ^ 2 := max_le (sq_nonneg _) (by linarith)
  have hdiv : width / l ≤ 1 := (div_le_one₀ hl).2 (hw'.trans hl')
  have hmin : min dT (2 * width) ≤ 2 * ε ^ 2 :=
    (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hw' (by norm_num))
  have hmul : dT * min dT (2 * width) * (C * G ^ 2 * (width / l)) ≤
      dT * (2 * ε ^ 2) * (C * G ^ 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hmin hdT)
      (mul_le_of_le_one_right (by positivity) hdiv) (by positivity) (by positivity)
  calc
    _ ≤ Real.sqrt ((p + 2) * (d : ℝ) * (dT * (2 * ε ^ 2) * (C * G ^ 2))) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hmul (by positivity))
    _ = _ := by
      rw [show (p + 2) * (d : ℝ) * (dT * (2 * ε ^ 2) * (C * G ^ 2)) =
          (2 * (p + 2) * (d : ℝ) * C * dT) * (G ^ 2 * ε ^ 2) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg G), Real.sqrt_sq hG,
        Real.sqrt_sq hε.le]
      ring

section Curvature

variable {n : ℕ} {𝔤 E Ω : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- For two admissible profiles driven by the same Wiener process, the
integrated dyadic curvature sums converge to the same limit at a fixed
spatial point and deterministic time interval. Their finite-cutoff
difference has an (L^p) bound proportional to the cutoff scale. -/
theorem IsInitialClassFlow.exists_sameNoise_dyadic_integrated_curvature_profile_independence
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
    {w : Ω → ℝ → TestDual (OneFormVal 𝔤)} (hW : IsCylindricalWiener 𝓕 P w)
    {S : YMHSetting n 𝔤 E} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) :
    let G := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
      (∫ r in 0..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖))
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ σ χ : ℝ → ℝ}, ρ ∈ mollifierClass → σ ∈ mollifierClass →
      ContDiff ℝ (⊤ : ℕ∞) χ → (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) →
      Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∀ (x : Torus2) {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T →
      ∃ X Z : ℕ → ℕ → ℝ × Ω → OneFormVal 𝔤,
        (∀ k j, Measurable (X k j) ∧ Measurable (Z k j)) ∧
        (∀ k j, ∀ t ∈ Ioc (0 : ℝ) T,
          (∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (w ω)
            (lagLocalizedCovariantHeatKernel q ρ χ ((1 / 2 : ℝ) ^ k) ((2 : ℝ) ^ j) t x) r t)
              (𝓝[>] (0 : ℝ)) (𝓝 (X k j (t, ω)))) ∧
          (∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (w ω)
            (lagLocalizedCovariantHeatKernel q σ χ ((1 / 2 : ℝ) ^ k) ((2 : ℝ) ^ j) t x) r t)
              (𝓝[>] (0 : ℝ)) (𝓝 (Z k j (t, ω))))) ∧
        let A (k j : ℕ) (ω : Ω) := ∫ t in a..b, X k j (t, ω)
        let D (k j : ℕ) (ω : Ω) := ∫ t in a..b, Z k j (t, ω)
        let L (ω : Ω) := ∑' j, A (j + 3) j ω
        AEMeasurable L P ∧
        (∀ᵐ ω ∂P,
          (∀ k j, IntervalIntegrable (fun t => X k j (t, ω)) volume a b ∧
            IntervalIntegrable (fun t => Z k j (t, ω)) volume a b) ∧
          (∀ k j, k + 2 ≤ j → A k j ω = 0 ∧ D k j ω = 0) ∧
          (∀ k j, j + 3 ≤ k → A k j ω = D k j ω) ∧
          (∀ j, A (j + 3) j ω = D (j + 3) j ω) ∧
          Summable (fun j => ‖A (j + 3) j ω‖) ∧ Summable (fun j => ‖D (j + 3) j ω‖) ∧
          Tendsto (fun k => ∑ j ∈ Finset.range (k + 2), A k j ω) atTop (𝓝 (L ω)) ∧
          Tendsto (fun k => ∑ j ∈ Finset.range (k + 2), D k j ω) atTop (𝓝 (L ω))) ∧
        ∀ (k : ℕ) (p : ℝ), 2 ≤ p →
          eLpNorm (fun ω => (∑ j ∈ Finset.range (k + 2), A k j ω) -
            ∑ j ∈ Finset.range (k + 2), D k j ω) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (4 * (Real.sqrt
              (2 * (p + 2) * (Module.finrank ℝ (OneFormVal 𝔤) : ℝ) * C * (b - a)) *
                G * (1 / 2 : ℝ) ^ k)) := by
  intro G
  obtain ⟨C, hC, hCompare⟩ := hI.exists_sameNoise_lagLocalizedCurvature_comparison hW hκ hT hq
  obtain ⟨_, _, hDyadic⟩ := hI.exists_ae_dyadic_integrated_curvatureBands_tendsto hW hκ hT hq
  refine ⟨C, hC, ?_⟩
  intro ρ σ χ hρ hσ hχsmooth hχ hSupp x a b ha hab hb
  obtain ⟨X, hX, hPathX, hUncutX, hMeasL, hConvX, _⟩ :=
    hDyadic hρ hχsmooth hχ hSupp x ha hab hb
  obtain ⟨Z, hZ, hPathZ, hUncutZ, _, hConvZ, _⟩ :=
    hDyadic hσ hχsmooth hχ hSupp x ha hab hb
  let Y := OneFormVal 𝔤
  let A (k j : ℕ) (ω : Ω) := ∫ t in a..b, X k j (t, ω)
  let D (k j : ℕ) (ω : Ω) := ∫ t in a..b, Z k j (t, ω)
  let L (ω : Ω) := ∑' j, A (j + 3) j ω
  let ε (k : ℕ) := (1 / 2 : ℝ) ^ k
  let N (j : ℕ) := (2 : ℝ) ^ j
  have hPhys (t : ℝ) (ht : t ∈ Ioc a b) : t ∈ Ioc (0 : ℝ) T :=
    ⟨ha.trans_lt ht.1, ht.2.trans hb⟩
  have hUncut (j : ℕ) : A (j + 3) j =ᵐ[P] D (j + 3) j :=
    ae_eq_intervalIntegral_of_common_limits (hX _ _) (hZ _ _) hab
      (fun t ω r => noisePathIntegral (w ω)
        (fun s y => χ ((N j) ^ 2 * (t - s)) • q s y t x) r t)
      (fun t ht => hUncutX j t (hPhys t ht)) (fun t ht => hUncutZ j t (hPhys t ht))
  have hLow (k j : ℕ) (h : j + 3 ≤ k) : A k j =ᵐ[P] D k j := by
    filter_upwards [hConvX, hConvZ, hUncut j] with ω hx hz he
    exact (hx.2.2.1 k j h).trans (he.trans (hz.2.2.1 k j h).symm)
  have hBand (k j : ℕ) (p : ℝ) (hp : 2 ≤ p) :
      eLpNorm (fun ω => A k j ω - D k j ω) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Real.sqrt (2 * (p + 2) * (Module.finrank ℝ Y : ℝ) * C * (b - a)) *
          G * ε k) := by
    have hε : 0 < ε k := by dsimp only [ε]; positivity
    have hN : 0 < N j := by dsimp only [N]; positivity
    obtain ⟨X', Z', hX', hZ', hPath', _, hTime', _⟩ :=
      hCompare hρ hσ hχsmooth hχ hSupp hε hε hN x
    have hEqInt :
        (fun ω => ∫ t in a..b, X k j (t, ω) - Z k j (t, ω)) =ᵐ[P]
          fun ω => ∫ t in a..b, X' (t, ω) - Z' (t, ω) := by
      apply ae_eq_intervalIntegral_of_ae_eq_sections ((hX k j).sub (hZ k j))
        (hX'.sub hZ') hab
      intro t ht
      have hp' := hPath' t (hPhys t ht)
      filter_upwards [hPathX k j t (hPhys t ht), hPathZ k j t (hPhys t ht), hp'.1, hp'.2]
        with ω hx hz hx' hz'
      exact congrArg₂ (· - ·) (tendsto_nhds_unique hx hx') (tendsto_nhds_unique hz hz')
    have hDiff : (fun ω => A k j ω - D k j ω) =ᵐ[P]
        fun ω => ∫ t in a..b, X k j (t, ω) - Z k j (t, ω) := by
      filter_upwards [hConvX, hConvZ] with ω hx hz
      exact (intervalIntegral.integral_sub (hx.1 k j) (hz.1 k j)).symm
    rw [eLpNorm_congr_ae (hDiff.trans hEqInt)]
    refine ((hTime' ha hab hb).2 p hp).trans (ENNReal.ofReal_le_ofReal ?_)
    exact profile_band_moment_le hC.le (Real.exp_nonneg _) (sub_nonneg.2 hab) hp hε
      (Module.finrank ℝ Y)
  refine ⟨X, Z, fun k j => ⟨hX k j, hZ k j⟩, fun k j t ht =>
    ⟨hPathX k j t ht, hPathZ k j t ht⟩, hMeasL, ?_, ?_⟩
  · filter_upwards [hConvX, hConvZ, ae_all_iff.2 hUncut] with ω hx hz hu
    obtain ⟨hIntX, hZeroX, hPlateauX, hSumX, hLimX, _⟩ := hx
    obtain ⟨hIntZ, hZeroZ, hPlateauZ, hSumZ, hLimZ, _⟩ := hz
    have hL : (∑' j, D (j + 3) j ω) = L ω := tsum_congr (fun j => (hu j).symm)
    rw [hL] at hLimZ
    exact ⟨fun k j => ⟨hIntX k j, hIntZ k j⟩, fun k j h => ⟨hZeroX k j h, hZeroZ k j h⟩,
      fun k j h => (hPlateauX k j h).trans ((hu j).trans (hPlateauZ k j h).symm),
      hu, hSumX, hSumZ, hLimX, hLimZ⟩
  · intro k p hp
    have hp' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (one_le_two.trans hp)
    exact eLpNorm_dyadic_profile_sub_sum_le (A k) (D k) k hp' (hLow k) (fun j => hBand k j p hp)

end Curvature

end YangMillsGlobal
