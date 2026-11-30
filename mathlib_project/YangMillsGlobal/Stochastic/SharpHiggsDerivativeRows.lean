/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.HiggsDerivativeClosedRows
public import YangMillsGlobal.Stochastic.SharpDerivativeBandRows

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Prod
import YangMillsGlobal.Heat.KernelRowBounds
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeL1Smoothing
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.YMFlow.FlatHeat.Fourier
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

/-! # Sharp operator and tested-row bounds for the Higgs derivative bands -/

public section

open ENNReal Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace YangMillsGlobal

open Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem contDiff_higgsBackground_slice
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) T) : ContDiff ℝ 1 (B s ∘ torusProj) := by
  have hf : ContDiff ℝ 1 (fun x : Fin 2 → ℝ => (s, x)) :=
    contDiff_const.prodMk contDiff_id
  exact contDiffOn_univ.mp ((hI.1.2.1.1.of_le (by simp)).comp hf.contDiffOn
    (fun _ _ => ⟨hs, mem_univ _⟩))

private theorem lintegral_sq_lagLocalized_le_of_heat_majorant
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    {A : ℝ} (hA : 0 ≤ A) (ε : ℝ) {N : ℝ} (hN : 0 < N) (t : ℝ) (x : Torus2)
    (hK : ∀ s ∈ Ioc (0 : ℝ) t, s < t → ∀ y : Torus2,
      ‖K s y t x‖ ^ 2 ≤ A * torusHeatKernel (t - s) (x - y) / (t - s) ^ 2) :
    (∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2,
      ‖lagLocalizedCovariantHeatKernel K ρ χ ε N t x s y‖ₑ ^ 2) ≤
      ENNReal.ofReal (4096 * A * N ^ 2) := by
  let J := lagLocalizedCovariantHeatKernel K ρ χ ε N t x
  let V := Icc (t - 16 * (N ^ 2)⁻¹) t
  let M := A * (16 * N ^ 2) ^ 2
  have hN₂ : 0 < N ^ 2 := pow_pos hN _
  have hM : 0 ≤ M := mul_nonneg hA (sq_nonneg _)
  have hV : MeasurableSet V := measurableSet_Icc
  have hInner (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) t) :
      (∫⁻ y : Torus2, ‖J s y‖ₑ ^ 2) ≤ V.indicator (fun _ => ENNReal.ofReal M) s := by
    by_cases hband : N ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16
    · have hlag : 0 < t - s := by
        by_contra! h
        exact (not_le_of_gt (by norm_num : 0 < (1 / 16 : ℝ)))
          (hband.1.trans (mul_nonpos_of_nonneg_of_nonpos hN₂.le h))
      have hlagU : t - s ≤ 16 * (N ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv]
        exact (le_div_iff₀ hN₂).2 (by simpa only [mul_comm] using hband.2)
      have hsV : s ∈ V := ⟨by linarith, hs.2⟩
      have hInv : 1 / (t - s) ≤ 16 * N ^ 2 :=
        (div_le_iff₀ hlag).2 (by nlinarith only [hband.1])
      let k (y : Torus2) := torusHeatKernel (t - s) (x - y)
      have hk (y : Torus2) : 0 ≤ k y := (torusHeatKernel_pos hlag _).le
      have hkC : Continuous k :=
        (continuous_torusHeatKernel hlag).comp (continuous_const.sub continuous_id)
      have hkInt : Integrable k volume :=
        hkC.integrable_of_hasCompactSupport (.of_compactSpace _)
      rw [indicator_of_mem hsV]
      calc
        _ ≤ ∫⁻ y : Torus2, ENNReal.ofReal (M * k y) := by
          apply lintegral_mono
          intro y
          change ‖J s y‖ₑ ^ (2 : ℕ) ≤ ENNReal.ofReal (M * k y)
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          apply ENNReal.ofReal_le_ofReal
          calc
            ‖J s y‖ ^ 2 ≤ ‖K s y t x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
              (norm_lagLocalizedCovariantHeatKernel_le K hρ hχ ε N t s hs.2 x y) 2
            _ ≤ A * k y / (t - s) ^ 2 := hK s hs (sub_pos.1 hlag) y
            _ = (A * (1 / (t - s)) ^ 2) * k y := by
              rw [div_pow, one_pow]
              ring
            _ ≤ M * k y := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by positivity) hInv 2) hA) (hk y)
        _ = ENNReal.ofReal M := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hkInt.const_mul M)
              (ae_of_all _ fun y => mul_nonneg hM (hk y)),
            integral_const_mul]
          have hMass : (∫ y : Torus2, k y) = 1 := by
            let τ := (t - s).toNNReal
            have hτ : (τ : ℝ) = t - s := Real.coe_toNNReal _ hlag.le
            have h := flatHeatEvolution_apply_pos_kernel_sub (t := τ)
              (show (0 : ℝ) < τ by rw [hτ]; exact hlag) (ContinuousMap.const Torus2 (1 : ℝ)) x
            rw [flatHeatEvolution_const] at h
            simpa only [ContinuousMap.const_apply, smul_eq_mul, mul_one, hτ, k] using h.symm
          rw [hMass, mul_one]
    · have hz : ∀ y, J s y = 0 := fun y =>
        lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hSupp ρ ε N t x s y hband
      have hzero : ‖(0 : Y →L[ℝ] Y)‖ₑ ^ (2 : ℕ) = 0 := by
        rw [← ofReal_norm, norm_zero, ENNReal.ofReal_zero, zero_pow (by decide)]
      simp only [hz, hzero, lintegral_zero, zero_le]
  change (∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2, ‖J s y‖ₑ ^ 2) ≤ _
  calc
    _ ≤ ∫⁻ s in Ioc (0 : ℝ) t, V.indicator (fun _ => ENNReal.ofReal M) s := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t))]
        with s hs
      exact hInner s hs
    _ ≤ ∫⁻ s, V.indicator (fun _ => ENNReal.ofReal M) s :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal (4096 * A * N ^ 2) := by
      rw [lintegral_indicator_const hV]
      have hv : volume V = ENNReal.ofReal (16 * (N ^ 2)⁻¹) := by
        change volume (Icc (t - 16 * (N ^ 2)⁻¹) t) = _
        rw [Real.volume_Icc, _root_.sub_sub_cancel]
      rw [hv, ← ENNReal.ofReal_mul hM]
      congr 1
      dsimp only [M]
      field_simp [hN.ne']
      ring


/-- The actual differentiated Higgs band has squared operator-row mass of order N². -/
theorem exists_lintegral_sq_lagLocalizedHiggsGradient_le_fullInterval :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {κ T : ℝ}
      {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsInitialClassFlow S κ T A₀ B → κ < 1 → T ≤ 1 →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
      let L := 2 * ‖(((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)).toContinuousBilinearMap‖
      ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) →
        Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
        ∀ (ε : ℝ) {N : ℝ}, 0 < N → ∀ t ∈ Icc (0 : ℝ) T, ∀ (j : Fin 2) (x : Torus2),
        (∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2,
          ‖lagLocalizedCovariantHeatKernel (higgsTerminalGradientKernel S B p j)
            ρ χ ε N t x s y‖ₑ ^ 2) ≤
          ENNReal.ofReal (C * (1 + L ^ 2 * weightedCurvature01L2Sq S B 0 T) * N ^ 2) := by
  obtain ⟨C, hC, hGrad⟩ := exists_norm_sq_higgsTerminalGradientKernel_le
    (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨4096 * C, by positivity, ?_⟩
  intro S κ T A₀ B hI hκ hT p hp L ρ χ hρ hχ hSupp ε N hN t ht j x
  obtain ⟨_, _, _, _, _, hFull, hLoss⟩ := hI.curvatureLoss_le_fullInterval hκ
  let A := C * (1 + L ^ 2 * weightedCurvature01L2Sq S B 0 T)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hK (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) t) (hst : s < t) (y : Torus2) :
      ‖higgsTerminalGradientKernel S B p j s y t x‖ ^ 2 ≤
        A * torusHeatKernel (t - s) (x - y) / (t - s) ^ 2 := by
    have hLag : t - s ≤ 1 := (sub_le_self _ hs.1.le).trans (ht.2.trans hT)
    have hW := (hLoss hs.1 hst ht.2).2.1
    have hFactor : C * (1 + L ^ 2 * weightedCurvature01L2Sq S B s t) ≤ A :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hW (sq_nonneg L))) hC.le
    exact (hGrad S hI.1.2.1 hp hs.1 hst ht.2 hLag j y x).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hFactor (torusHeatKernel_pos (sub_pos.2 hst) _).le)
        (sq_nonneg _))
  refine (lintegral_sq_lagLocalized_le_of_heat_majorant _ hρ hχ hSupp hA ε hN t x hK).trans_eq ?_
  congr 1
  dsimp only [A]
  ring

private theorem bounds_of_mem_dyadicLag {N d : ℝ} (hN : 0 < N)
    (h : N ^ 2 * d ∈ Icc (1 / 16 : ℝ) 16) :
    (N ^ 2)⁻¹ / 16 ≤ d ∧ d ≤ 16 * (N ^ 2)⁻¹ := by
  have hN₂ : 0 < N ^ 2 := pow_pos hN 2
  constructor
  · rw [show (N ^ 2)⁻¹ / 16 = (1 / 16) / N ^ 2 by ring, div_le_iff₀ hN₂, mul_comm]
    exact h.1
  · rw [← div_eq_mul_inv, le_div_iff₀ hN₂, mul_comm]
    exact h.2

private noncomputable def circleGaussianTerm (d x : ℝ) (j : ℤ) : ℝ :=
  Real.exp (-((x + (j : ℝ) * (2 * Real.pi)) ^ 2) / (4 * d))

private theorem summable_circleGaussianTerm {d : ℝ} (hd : 0 < d) (x : ℝ) :
    Summable (circleGaussianTerm d x) := by
  by_contra h
  have hpos := circleHeatKernel_pos d hd (x : AddCircle (2 * Real.pi))
  rw [circleHeatKernel_coe d x hd] at hpos
  change 0 < (Real.sqrt (4 * Real.pi * d))⁻¹ * ∑' j, circleGaussianTerm d x j at hpos
  rw [tsum_eq_zero_of_not_summable h, mul_zero] at hpos
  exact (lt_irrefl 0) hpos

private theorem circleGaussianTerm_nonneg (d x : ℝ) (j : ℤ) :
    0 ≤ circleGaussianTerm d x j := Real.exp_nonneg _

private theorem circleHeatKernel_le_sqrt_ratio_mul {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (z : AddCircle (2 * Real.pi)) :
    circleHeatKernel a z ≤ (Real.sqrt b / Real.sqrt a) * circleHeatKernel b z := by
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    have hb : 0 < b := ha.trans_le hab
    have hterm (j : ℤ) : circleGaussianTerm a x j ≤ circleGaussianTerm b x j := by
      unfold circleGaussianTerm
      apply Real.exp_le_exp.mpr
      simp only [neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [hab])
    have hsum :=
      (summable_circleGaussianTerm ha x).tsum_le_tsum hterm (summable_circleGaussianTerm hb x)
    rw [circleHeatKernel_coe a x ha, circleHeatKernel_coe b x hb]
    change (Real.sqrt (4 * Real.pi * a))⁻¹ * (∑' j, circleGaussianTerm a x j) ≤
      (Real.sqrt b / Real.sqrt a) *
        ((Real.sqrt (4 * Real.pi * b))⁻¹ * ∑' j, circleGaussianTerm b x j)
    calc
      _ ≤ (Real.sqrt (4 * Real.pi * a))⁻¹ * (∑' j, circleGaussianTerm b x j) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi),
          Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi)]
        field_simp [ne_of_gt (Real.sqrt_pos.2 ha), ne_of_gt (Real.sqrt_pos.2 hb),
          show Real.sqrt (4 * Real.pi) ≠ 0 by positivity]

private theorem torusHeatKernel_le_ratio_mul {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (z : Torus2) : torusHeatKernel a z ≤ (b / a) * torusHeatKernel b z := by
  have hb := ha.trans_le hab
  rw [torusHeatKernel, Fin.prod_univ_two, torusHeatKernel, Fin.prod_univ_two]
  calc
    _ ≤ ((Real.sqrt b / Real.sqrt a) * circleHeatKernel b (z 0)) *
          ((Real.sqrt b / Real.sqrt a) * circleHeatKernel b (z 1)) :=
      mul_le_mul (circleHeatKernel_le_sqrt_ratio_mul ha hab _)
        (circleHeatKernel_le_sqrt_ratio_mul ha hab _) (circleHeatKernel_pos a ha _).le
        (mul_nonneg (by positivity) (circleHeatKernel_pos b hb _).le)
    _ = _ := by
      rw [show (Real.sqrt b / Real.sqrt a) * circleHeatKernel b (z 0) *
          (Real.sqrt b / Real.sqrt a * circleHeatKernel b (z 1)) =
        (Real.sqrt b / Real.sqrt a) ^ 2 * (circleHeatKernel b (z 0) * circleHeatKernel b (z 1))
        by ring, div_pow, Real.sq_sqrt hb.le, Real.sq_sqrt ha.le]

private theorem circleHeatKernel_le_squared_double {d : ℝ} (hd : 0 < d)
    (z : AddCircle (2 * Real.pi)) :
    circleHeatKernel d z ≤ 4 * Real.sqrt (Real.pi * d) * (circleHeatKernel (2 * d) z) ^ 2 := by
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    let g := circleGaussianTerm (2 * d) x
    have hd₂ : 0 < 2 * d := by positivity
    have hg : Summable g := summable_circleGaussianTerm hd₂ x
    have hgn (j : ℤ) : 0 ≤ g j := circleGaussianTerm_nonneg _ _ _
    have hsq (j : ℤ) : circleGaussianTerm d x j = g j * g j := by
      dsimp only [g, circleGaussianTerm]
      rw [← Real.exp_add]
      congr 1
      field_simp [ne_of_gt hd]
      ring
    have hterm (j : ℤ) : circleGaussianTerm d x j ≤ (∑' l, g l) * g j := by
      rw [hsq]
      exact mul_le_mul_of_nonneg_right (hg.le_tsum j (fun _ _ => hgn _)) (hgn j)
    have hsum := (summable_circleGaussianTerm hd x).tsum_le_tsum hterm (hg.mul_left _)
    rw [tsum_mul_left, ← pow_two] at hsum
    rw [circleHeatKernel_coe d x hd, circleHeatKernel_coe (2 * d) x hd₂]
    change (Real.sqrt (4 * Real.pi * d))⁻¹ * (∑' j, circleGaussianTerm d x j) ≤
      4 * Real.sqrt (Real.pi * d) * ((Real.sqrt (4 * Real.pi * (2 * d)))⁻¹ * ∑' j, g j) ^ 2
    calc
      _ ≤ (Real.sqrt (4 * Real.pi * d))⁻¹ * (∑' j, g j) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by
        rw [show 4 * Real.pi * d = 4 * (Real.pi * d) by ring,
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), mul_pow, inv_pow,
          Real.sq_sqrt (by positivity : 0 ≤ 4 * Real.pi * (2 * d))]
        rw [show Real.sqrt (4 : ℝ) = 2 by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
        have hp : 0 < Real.pi * d := by positivity
        have hsq := Real.sq_sqrt hp.le
        field_simp [ne_of_gt hd, Real.pi_ne_zero, ne_of_gt (Real.sqrt_pos.2 hp)]
        linear_combination -((∑' j, g j) ^ 2) * hsq

private theorem sqrt_torusHeatKernel_le_mul_double {d : ℝ} (hd : 0 < d) (z : Torus2) :
    Real.sqrt (torusHeatKernel d z) ≤ 4 * Real.sqrt (Real.pi * d) * torusHeatKernel (2 * d) z := by
  have hd₂ : 0 < 2 * d := by positivity
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by positivity)
    (torusHeatKernel_pos hd₂ _).le)).1
  rw [Real.sq_sqrt (torusHeatKernel_pos hd _).le, torusHeatKernel, Fin.prod_univ_two,
    torusHeatKernel, Fin.prod_univ_two]
  calc
    _ ≤ (4 * Real.sqrt (Real.pi * d) * circleHeatKernel (2 * d) (z 0) ^ 2) *
        (4 * Real.sqrt (Real.pi * d) * circleHeatKernel (2 * d) (z 1) ^ 2) :=
      mul_le_mul (circleHeatKernel_le_squared_double hd _) (circleHeatKernel_le_squared_double hd _)
        (circleHeatKernel_pos d hd _).le (by positivity)
    _ = _ := by ring

private theorem flat_heat_convolution_translate {d e : ℝ} (hd : 0 < d) (he : 0 < e)
    (x y : Torus2) :
    (∫ z, torusHeatKernel e (x - z) * torusHeatKernel d (z - y)) =
      torusHeatKernel (d + e) (x - y) := by
  rw [← integral_add_right_eq_self
    (fun z : Torus2 => torusHeatKernel e (x - z) * torusHeatKernel d (z - y)) y]
  calc
    _ = ∫ z, torusHeatKernel d z * torusHeatKernel e ((x - y) - z) := by
      apply integral_congr_ae
      filter_upwards with z
      rw [add_sub_cancel_right, mul_comm]
      congr 1
      abel_nf
    _ = _ := integral_torusHeatKernel_mul_sub hd he (x - y)

private theorem norm_higgsTerminalGrad_smul_le {T s t M W C : ℝ}
    (S : YMHSetting n 𝔤 V) {B : ℝ → Torus2 → OneFormVal 𝔤}
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hp : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p)
    (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    (hM : 0 < M) {χ : ℝ → ℝ} (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
    (hband : M ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16)
    (hGrad : ∀ (y x : Torus2) (w : V),
      ‖covariantGradient ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t)
        (fun z => p s y t z w) x‖ ≤
        C * W * ‖w‖ * Real.sqrt (torusHeatKernel (t - s) (x - y)) / (t - s))
    (hCW : 0 ≤ C * W) (k : Fin 2) (y x : Torus2) :
    ‖χ (M ^ 2 * (t - s)) • higgsTerminalGradientKernel S B p k s y t x‖ ≤
        (16 * Real.sqrt Real.pi * (C * W) * M) * torusHeatKernel (2 * (t - s)) (x - y) := by
  let d := t - s
  have hd : 0 < d := sub_pos.2 hst
  have hsqd : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
  have hScale : 1 / Real.sqrt d ≤ 4 * M := by
    rw [div_le_iff₀ hsqd]
    apply (sq_le_sq₀ (by norm_num) (by positivity)).1
    rw [mul_pow, mul_pow, Real.sq_sqrt hd.le]
    exact (show (1 : ℝ) ^ 2 ≤ (4 : ℝ) ^ 2 * M ^ 2 * d by
      have h := hband.1
      change 1 / 16 ≤ M ^ 2 * d at h
      nlinarith only [h])
  have hCoeff :
      C * W * Real.sqrt (torusHeatKernel d (x - y)) / d ≤
        (16 * Real.sqrt Real.pi * (C * W) * M) * torusHeatKernel (2 * d) (x - y) := by
    have hK : 0 ≤ torusHeatKernel (2 * d) (x - y) :=
      (torusHeatKernel_pos (by positivity) _).le
    calc
      _ ≤ C * W * (4 * Real.sqrt (Real.pi * d) * torusHeatKernel (2 * d) (x - y)) / d :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sqrt_torusHeatKernel_le_mul_double hd _) hCW) hd.le
      _ = (4 * Real.sqrt Real.pi * (C * W) * torusHeatKernel (2 * d) (x - y)) *
          (Real.sqrt d / d) := by rw [Real.sqrt_mul Real.pi_pos.le]; ring
      _ = (4 * Real.sqrt Real.pi * (C * W) * torusHeatKernel (2 * d) (x - y)) *
          (1 / Real.sqrt d) := by
        congr 1
        apply (div_eq_div_iff hd.ne' hsqd.ne').2
        simp only [← pow_two, Real.sq_sqrt hd.le, one_mul]
      _ ≤ (4 * Real.sqrt Real.pi * (C * W) * torusHeatKernel (2 * d) (x - y)) * (4 * M) :=
        mul_le_mul_of_nonneg_left hScale (mul_nonneg
          (mul_nonneg (by positivity) hCW) hK)
      _ = _ := by ring
  let G := higgsTerminalGradientKernel S B p k s y t x
  have hRaw : ‖G‖ ≤ C * W * Real.sqrt (torusHeatKernel d (x - y)) / d := by
    apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg
      (mul_nonneg hCW (Real.sqrt_nonneg _)) hd.le)
    intro w
    have hComp : ‖G w‖ ≤ ‖covariantGradient ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t)
        (fun z => p s y t z w) x‖ := by
      dsimp only [G]
      rw [higgsTerminalGradientKernel_apply S hp hs hst ht]
      exact PiLp.norm_apply_le _ k
    exact (hComp.trans (hGrad y x w)).trans_eq (by ring)
  have hc := hχ (M ^ 2 * d) (mul_nonneg (sq_nonneg _) hd.le)
  change ‖χ (M ^ 2 * d) • G‖ ≤ _
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
  rw [Real.norm_eq_abs, abs_of_nonneg hc.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc.2).trans
    (hRaw.trans hCoeff)

/-- Pointwise flat heat majorant for the actual differentiated Higgs Duhamel kernel. -/
theorem exists_norm_derivativeDuhamelHiggsKernel_le_fullInterval :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {κ T : ℝ}
      {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsInitialClassFlow S κ T A₀ B → κ < 1 → T ≤ 1 →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
      let L := 2 * ‖(((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)).toContinuousBilinearMap‖
      let W := Real.sqrt (weightedCurvature01L2Sq S B 0 T)
      ∀ (k : Fin 2) {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
        ∀ (ε : ℝ) {M N s₁ t : ℝ}, 0 < M → 0 < N → 0 < s₁ → s₁ < t → t ≤ T →
        ∀ y₁ x : Torus2, ‖derivativeDuhamelHiggsKernel S B p k ρ χ ε M N s₁ y₁ t x‖ ≤
          C * (1 + L * W) * M * (max M N ^ 2)⁻¹ *
            torusHeatKernel (2 * (t - s₁)) (x - y₁) := by
  obtain ⟨C, hC, hGrad⟩ := exists_norm_covariantGradient_isCovHeatKernel_le_weightedCurvature01L2
    (𝔨 := 𝔤) (E := V) (V := V) (n := n)
  refine ⟨512 * Real.sqrt Real.pi * C, by positivity, ?_⟩
  intro S κ T A₀ B hI hκ hT p hp Lcurv Wcurv
  obtain ⟨_, _, _, _, _, _, hLoss⟩ := hI.curvatureLoss_le_fullInterval hκ
  let W₀ := 1 + Lcurv * Wcurv
  have hL : 0 ≤ Lcurv := by dsimp only [Lcurv]; positivity
  have hW : 0 < W₀ := by
    dsimp only [W₀]
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hL (Real.sqrt_nonneg _))
  intro k ρ χ hρ hχ hSupp ε M N s₁ t hM hN hs₁ hs₁t ht y₁ x
  let d := t - s₁
  have hd : 0 < d := sub_pos.2 hs₁t
  let K := duhamelLagWindow M N s₁ t
  let F (s : ℝ) (y : Torus2) :=
    (χ (M ^ 2 * (t - s)) • higgsTerminalGradientKernel S B p k s y t x).comp
      (lagLocalizedCovariantHeatKernel p ρ χ ε N s y s₁ y₁)
  let P := 16 * Real.sqrt Real.pi * (C * W₀) * M
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hK : MeasurableSet K := measurableSet_duhamelLagWindow M N s₁ t
  have hBound (s : ℝ) (hs : s ∈ K) : ‖∫ y : Torus2, F s y‖ ≤
      2 * P * torusHeatKernel (2 * d) (x - y₁) := by
    let d₀ := t - s
    let d₁ := s - s₁
    have hd₀ : 0 < d₀ := (by positivity : 0 < (M ^ 2)⁻¹ / 16).trans_le
      (bounds_of_mem_dyadicLag hM hs.1).1
    have hd₁ : 0 < d₁ := (by positivity : 0 < (N ^ 2)⁻¹ / 16).trans_le
      (bounds_of_mem_dyadicLag hN hs.2).1
    have hs₁s := sub_pos.1 hd₁
    have hst := sub_pos.1 hd₀
    have hs₀ := hs₁.trans hs₁s
    have hsT := hst.le.trans ht
    have hGrad' (y z : Torus2) (w : V) :
        ‖covariantGradient ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t)
          (fun u => p s y t u w) z‖ ≤
          C * W₀ * ‖w‖ * Real.sqrt (torusHeatKernel d₀ (z - y)) / d₀ := by
      have hl : t - s ≤ 1 := (sub_le_self _ hs₀.le).trans (ht.trans hT)
      have hW' : 1 + Lcurv * Real.sqrt (weightedCurvature01L2Sq S B s t) ≤ W₀ :=
        add_le_add_right (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt ((hLoss hs₀ hst ht).2.1)) hL) 1
      exact (hGrad S ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) S.ρStar_act S.inner_rhoStar_left
        hI.1.2.1 hp hs₀ hst ht hl y z w).trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hW' hC.le) (norm_nonneg w)) (Real.sqrt_nonneg _)) hd₀.le)
    let H (y : Torus2) := torusHeatKernel (2 * d₀) (x - y) * torusHeatKernel d₁ (y - y₁)
    have hCont : Continuous H :=
      ((continuous_torusHeatKernel (by positivity : 0 < 2 * d₀)).comp
        (continuous_const.sub continuous_id)).mul
        ((continuous_torusHeatKernel hd₁).comp (continuous_id.sub continuous_const))
    have hBochner : Integrable (fun y : Torus2 => P * H y) volume :=
      (hCont.const_mul P).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hPoint (y : Torus2) : ‖F s y‖ ≤ P * H y := by
      have hp' := norm_higgsTerminalGrad_smul_le S hp hs₀ hst ht hM hχ hs.1
        hGrad' (mul_nonneg hC.le hW.le) k y x
      have hq' : ‖lagLocalizedCovariantHeatKernel p ρ χ ε N s y s₁ y₁‖ ≤
          torusHeatKernel d₁ (y - y₁) :=
        (norm_lagLocalizedCovariantHeatKernel_le p hρ hχ ε N s s₁ hs₁s.le y y₁).trans
          (norm_isCovHeatKernel_le_torusHeatKernel_of_skew
            ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) S.inner_rhoStar_left hp hs₁ hs₁s hsT
            (fun _ hr => contDiff_higgsBackground_slice hI ⟨hs₁.trans hr.1, hr.2.le.trans hsT⟩)
            y₁ y)
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (le_trans (mul_le_mul hp' hq'
        (norm_nonneg _) (mul_nonneg (by positivity)
          (torusHeatKernel_pos (by positivity : 0 < 2 * d₀) _).le)) ?_)
      apply le_of_eq
      dsimp only [P, H]
      ring
    have hTime : d₁ + 2 * d₀ ≤ 2 * d := by dsimp only [d, d₀, d₁] at *; linarith only [hd₁]
    have hRatio : (2 * d) / (d₁ + 2 * d₀) ≤ 2 := by
      apply (div_le_iff₀ (by positivity)).2
      dsimp only [d, d₀, d₁] at *
      linarith only [hd₀]
    calc
      _ ≤ ∫ y : Torus2, P * H y := norm_integral_le_of_norm_le hBochner (ae_of_all _ hPoint)
      _ = P * torusHeatKernel (d₁ + 2 * d₀) (x - y₁) := by
        rw [integral_const_mul]
        congr 1
        exact flat_heat_convolution_translate hd₁ (by positivity) x y₁
      _ ≤ P * (((2 * d) / (d₁ + 2 * d₀)) * torusHeatKernel (2 * d) (x - y₁)) :=
        mul_le_mul_of_nonneg_left (torusHeatKernel_le_ratio_mul (by positivity) hTime _) hP
      _ ≤ 2 * P * torusHeatKernel (2 * d) (x - y₁) := by
        rw [← mul_assoc, mul_comm 2 P]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRatio hP)
          (torusHeatKernel_pos (by positivity : 0 < 2 * d) _).le
  have hVol := volume_duhamelLagWindow_le hM hN (s₁ := s₁) (t := t)
  let μ := (volume : Measure ℝ).restrict K
  have : IsFiniteMeasure μ := ⟨by
    change (volume : Measure ℝ).restrict K univ < ∞
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact hVol.trans_lt ENNReal.ofReal_lt_top⟩
  have hReal : μ.real univ ≤ 16 * (max M N ^ 2)⁻¹ := by
    change ((volume : Measure ℝ).restrict K).real univ ≤ _
    rw [measureReal_restrict_apply_univ, measureReal_def]
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 16 * (max M N ^ 2)⁻¹)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hVol
  rw [derivativeDuhamelHiggsKernel_eq_setIntegral S B p k ρ hSupp ε hM hN s₁ y₁ t x]
  calc
    _ ≤ (2 * P * torusHeatKernel (2 * d) (x - y₁)) * μ.real univ :=
      norm_integral_le_of_norm_le_const (ae_restrict_of_forall_mem hK hBound)
    _ ≤ (2 * P * torusHeatKernel (2 * d) (x - y₁)) * (16 * (max M N ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left hReal ((mul_nonneg (by positivity)
        (torusHeatKernel_pos (by positivity : 0 < 2 * d) _).le))
    _ = _ := by dsimp only [P, d, W₀]; ring

private theorem integral_torusHeatKernel_sub (d : ℝ) (hd : 0 < d) (x : Torus2) :
    (∫ y : Torus2, torusHeatKernel d (x - y)) = 1 := by
  let τ := d.toNNReal
  have hτ : (τ : ℝ) = d := Real.coe_toNNReal _ hd.le
  have h := flatHeatEvolution_apply_pos_kernel_sub (t := τ)
    (show (0 : ℝ) < τ by rw [hτ]; exact hd) (ContinuousMap.const Torus2 (1 : ℝ)) x
  rw [flatHeatEvolution_const] at h
  simpa only [ContinuousMap.const_apply, smul_eq_mul, mul_one, hτ] using h.symm

private theorem exists_torusHeatKernel_four_mul_zero_le_div :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℝ}, 0 < d → d ≤ 1 → torusHeatKernel (4 * d) 0 ≤ C / d := by
  obtain ⟨C, hC, hG⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  refine ⟨C, hC, fun {d} hd hD => ?_⟩
  have h₃ : 0 < 3 * d := by positivity
  let f (z : Torus2) := torusHeatKernel (3 * d) ((0 : Torus2) - z)
  have hf : Continuous f := by
    simpa only [f, zero_sub, Function.comp_def] using
      (continuous_torusHeatKernel h₃).comp (continuous_neg : Continuous fun z : Torus2 => -z)
  have hG' (z : Torus2) : torusHeatKernel d z ≤ C / d :=
    (hG hd hD z).trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))) hd.le)
  calc
    _ = ∫ z : Torus2, torusHeatKernel d z * f z := by
      change _ = ∫ z : Torus2, torusHeatKernel d z * torusHeatKernel (3 * d) (0 - z)
      rw [integral_torusHeatKernel_mul_sub hd h₃, show d + 3 * d = 4 * d by ring]
    _ ≤ ∫ z : Torus2, (C / d) * f z :=
      integral_mono_of_nonneg
        (ae_of_all _ fun z => mul_nonneg (torusHeatKernel_pos hd _).le
          (torusHeatKernel_pos h₃ _).le)
        ((hf.const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _))
        (ae_of_all _ fun z => mul_le_mul_of_nonneg_right (hG' z) (torusHeatKernel_pos h₃ _).le)
    _ = _ := by
      rw [integral_const_mul]
      change (C / d) * (∫ z : Torus2, torusHeatKernel (3 * d) (0 - z)) = C / d
      rw [integral_torusHeatKernel_sub (3 * d) h₃, mul_one]

/-- The composed Higgs operator kernel has the sharp inverse-band squared row mass. -/
theorem exists_lintegral_sq_derivativeDuhamelHiggsKernel_le_fullInterval :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {κ T : ℝ}
      {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsInitialClassFlow S κ T A₀ B → κ < 1 → T ≤ 1 →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
      let L := 2 * ‖(((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)).toContinuousBilinearMap‖
      let W := Real.sqrt (weightedCurvature01L2Sq S B 0 T)
      ∀ (k : Fin 2) {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
        ∀ (ε : ℝ) {M N : ℝ}, 0 < M → 0 < N → ∀ t ∈ Icc 0 T, ∀ x : Torus2,
        (∫⁻ r in Ioc (0 : ℝ) t, ∫⁻ y : Torus2,
          ‖derivativeDuhamelHiggsKernel S B p k ρ χ ε M N r y t x‖ₑ ^ 2) ≤
          ENNReal.ofReal (C * (1 + L * W) ^ 2 / max M N ^ 2) := by
  obtain ⟨C, hC, hPoint⟩ := exists_norm_derivativeDuhamelHiggsKernel_le_fullInterval
    (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨D, hD₀, hHeat⟩ := exists_torusHeatKernel_four_mul_zero_le_div
  refine ⟨256 * C ^ 2 * D, by positivity, ?_⟩
  intro S κ T A₀ B hI hκ hT p hp Lcurv Wcurv k ρ χ hρ hχ hSupp ε M N hM hN t ht x
  let A := C * (1 + Lcurv * Wcurv)
  have hA : 0 ≤ A := by dsimp only [A, Lcurv, Wcurv]; positivity
  have hD := hPoint S hI hκ hT hp
  let L := (M ^ 2)⁻¹ + (N ^ 2)⁻¹
  let W := (max M N ^ 2)⁻¹
  let Dlag := Icc (t - 16 * L) t
  let K := A * M * W
  let J := K ^ 2 * (D / (L / 16))
  let F (r : ℝ) (y : Torus2) := derivativeDuhamelHiggsKernel S B p k ρ χ ε M N r y t x
  have hL : 0 < L := by dsimp only [L]; positivity
  have hW : 0 < W := by dsimp only [W]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hDlag : MeasurableSet Dlag := measurableSet_Icc
  have hInner (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) t) :
      (∫⁻ y : Torus2, ‖F r y‖ₑ ^ 2) ≤
        Dlag.indicator (fun _ => ENNReal.ofReal J) r := by
    by_cases hb : t - r ∈ Icc (L / 16) (16 * L)
    · have hd : 0 < t - r := (by positivity : 0 < L / 16).trans_le hb.1
      have hD' := (sub_le_self t hr.1.le).trans (ht.2.trans hT)
      have hrV : r ∈ Dlag := ⟨by linarith only [hb.2], hr.2⟩
      let g (y : Torus2) := torusHeatKernel (2 * (t - r)) (x - y)
      have hgc : Continuous g :=
        (continuous_torusHeatKernel (by positivity : 0 < 2 * (t - r))).comp
          (continuous_const.sub continuous_id)
      have hgi : Integrable (fun y => K ^ 2 * g y ^ 2) (volume : Measure Torus2) :=
        ((hgc.pow 2).const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)
      rw [indicator_of_mem hrV]
      calc
        _ ≤ ∫⁻ y : Torus2, ENNReal.ofReal (K ^ 2 * g y ^ 2) := by
          apply lintegral_mono
          intro y
          change ‖F r y‖ₑ ^ (2 : ℕ) ≤ ENNReal.ofReal (K ^ 2 * g y ^ 2)
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← mul_pow]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
            (hD k hρ hχ hSupp ε hM hN hr.1 (sub_pos.1 hd) ht.2 y x) 2)
        _ = ENNReal.ofReal (K ^ 2 * torusHeatKernel (4 * (t - r)) 0) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hgi
            (ae_of_all _ fun y => mul_nonneg (sq_nonneg _) (sq_nonneg _)),
            integral_const_mul]
          have := integral_torusHeatKernel_sub_sq (show 0 < 2 * (t - r) by positivity) x
          change (∫ y : Torus2, g y ^ 2) = _ at this
          rw [this, show 2 * (2 * (t - r)) = 4 * (t - r) by ring]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          ((hHeat hd hD').trans (div_le_div_of_nonneg_left hD₀.le (by positivity) hb.1))
          (sq_nonneg _))
    · have hz (y : Torus2) : F r y = 0 :=
        derivativeDuhamelHiggsKernel_eq_zero_outside_lag S B p k ρ hSupp ε hM hN y x hb
      have hzero : ‖(0 : V →L[ℝ] V)‖ₑ ^ (2 : ℕ) = 0 := by
        rw [← ofReal_norm, ContinuousLinearMap.opNorm_zero, ENNReal.ofReal_zero,
          zero_pow (by decide)]
      simp only [hz, hzero, lintegral_zero, zero_le]
  calc
    _ ≤ ∫⁻ r in Ioc (0 : ℝ) t, Dlag.indicator (fun _ => ENNReal.ofReal J) r := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t))]
        with r hr
      exact hInner r hr
    _ ≤ ∫⁻ r, Dlag.indicator (fun _ => ENNReal.ofReal J) r :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal (256 * (K ^ 2 * D)) := by
      rw [lintegral_indicator_const hDlag]
      have hv : volume Dlag = ENNReal.ofReal (16 * L) := by
        change volume (Icc (t - 16 * L) t) = _
        rw [Real.volume_Icc, _root_.sub_sub_cancel]
      rw [hv, ← ENNReal.ofReal_mul hJ]
      congr 1
      dsimp only [J]
      field_simp [hL.ne']
      ring
    _ ≤ ENNReal.ofReal (256 * A ^ 2 * D * W) := by
      have hM' : M ^ 2 * W ≤ 1 := by
        dsimp only [W]
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        exact pow_le_pow_left₀ hM.le (le_max_left M N) 2
      have h' : K ^ 2 ≤ A ^ 2 * W := by
        calc
          _ = (M ^ 2 * W) * (A ^ 2 * W) := by dsimp only [K]; ring
          _ ≤ _ := mul_le_of_le_one_left (by positivity) hM'
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ 256 * ((A ^ 2 * W) * D) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h' hD₀.le) (by norm_num)
        _ = _ := by ring
    _ = _ := by
      congr 1
      dsimp only [A, W]
      rw [mul_pow]
      ring


section ClosedTestNorm

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

private theorem lintegral_enorm_sq_indicator_adjoint_le
    (K : ℝ → Torus2 → Y →L[ℝ] Y) (t : ℝ) (u : Y) :
    let R := (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun z => (K z.1 z.2).adjoint u)
    (∫⁻ z : ℝ × Torus2, ‖R z‖ₑ ^ (2 : ℕ)) ≤
      ENNReal.ofReal (‖u‖ ^ 2) * ∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2, ‖K s y‖ₑ ^ (2 : ℕ) := by
  intro R
  let D := Ioc (0 : ℝ) t
  let c := ENNReal.ofReal (‖u‖ ^ 2)
  let F (s : ℝ) := ∫⁻ y : Torus2, ‖K s y‖ₑ ^ (2 : ℕ)
  have hc : c ≠ ∞ := ENNReal.ofReal_ne_top
  rw [Measure.volume_eq_prod]
  refine (lintegral_prod_le (fun z : ℝ × Torus2 => ‖R z‖ₑ ^ (2 : ℕ))).trans ?_
  calc
    _ ≤ ∫⁻ s, D.indicator (fun s => c * F s) s := by
      apply lintegral_mono
      intro s
      by_cases hs : s ∈ D
      · rw [indicator_of_mem hs, ← lintegral_const_mul' c _ hc]
        apply lintegral_mono
        intro y
        change ‖R (s, y)‖ₑ ^ (2 : ℕ) ≤ c * ‖K s y‖ₑ ^ (2 : ℕ)
        have ha : R (s, y) = (K s y).adjoint u :=
          indicator_of_mem (show (s, y) ∈ Prod.fst ⁻¹' D from hs) _
        rw [ha, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_pow (norm_nonneg _)]
        dsimp only [c]
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, mul_comm ‖u‖]
        apply ENNReal.ofReal_le_ofReal
        apply pow_le_pow_left₀ (norm_nonneg _)
        simpa only [ContinuousLinearMap.adjoint.norm_map] using (K s y).adjoint.le_opNorm u
      · rw [indicator_of_notMem hs]
        have hz (y : Torus2) : R (s, y) = 0 :=
          indicator_of_notMem (show (s, y) ∉ Prod.fst ⁻¹' D from hs) _
        simp only [hz, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), lintegral_zero, le_refl]
    _ = _ := by rw [lintegral_indicator measurableSet_Ioc, lintegral_const_mul' c _ hc]

private theorem norm_sq_closed_test_le
    (K : ℝ → Torus2 → Y →L[ℝ] Y) (t : ℝ) (u : Y)
    (a : cylindricalIntervalClosure Y)
    (ha : (a : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun z => (K z.1 z.2).adjoint u))
    {C : ℝ} (hC : 0 ≤ C)
    (hK : (∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2, ‖K s y‖ₑ ^ (2 : ℕ)) ≤ ENNReal.ofReal C) :
    ‖a‖ ^ 2 ≤ ‖u‖ ^ 2 * C := by
  let μ : Measure (ℝ × Torus2) := volume
  let f : Lp Y 2 μ := a
  let R := (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun z => (K z.1 z.2).adjoint u)
  have hR : AEStronglyMeasurable R μ := (Lp.aestronglyMeasurable f).congr ha
  have hF₂ : ‖f‖ₑ ^ (2 : ℕ) = ∫⁻ z, ‖R z‖ₑ ^ (2 : ℕ) ∂μ := by
    rw [Lp.enorm_def, eLpNorm_congr_ae ha,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hR,
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul_natCast,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one]
    exact lintegral_congr fun z => by exact_mod_cast ENNReal.rpow_natCast ‖R z‖ₑ 2
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) hC)).1
  change ENNReal.ofReal (‖f‖ ^ 2) ≤ _
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, hF₂, ENNReal.ofReal_mul (sq_nonneg _)]
  exact (lintegral_enorm_sq_indicator_adjoint_le K t u).trans (by gcongr)

end ClosedTestNorm


/-- The standard test of an actual differentiated Higgs band inherits its sharp squared mass. -/
theorem exists_norm_sq_closed_lagLocalizedHiggsGradient_test_le_fullInterval :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {κ T : ℝ}
      {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsInitialClassFlow S κ T A₀ B → κ < 1 → T ≤ 1 →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
      let L := 2 * ‖((ContinuousLinearMap.coeLM ℝ).comp S.ρStar).toContinuousBilinearMap‖
      ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
        ∀ (ε : ℝ) {N : ℝ}, 0 < N → ∀ t ∈ Icc 0 T, ∀ (j : Fin 2) (x : Torus2) (u : V),
        let K := lagLocalizedCovariantHeatKernel (higgsTerminalGradientKernel S B p j) ρ χ ε N t x
        ∀ a : cylindricalIntervalClosure V,
          (a : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun z => (K z.1 z.2).adjoint u) →
          ‖a‖ ^ 2 ≤ ‖u‖ ^ 2 * (C * (1 + L ^ 2 * weightedCurvature01L2Sq S B 0 T) * N ^ 2) := by
  obtain ⟨C, hC, hMass⟩ := exists_lintegral_sq_lagLocalizedHiggsGradient_le_fullInterval
    (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨C, hC, ?_⟩
  intro S κ T A₀ B hI hκ hT p hp L ρ χ hρ hχ hSupp ε N hN t ht j x u K a ha
  obtain ⟨_, _, _, _, _, hFull, _⟩ := hI.curvatureLoss_le_fullInterval hκ
  exact norm_sq_closed_test_le K t u a ha (by positivity)
    (hMass S hI hκ hT hp hρ hχ hSupp ε hN t ht j x)

/-- The genuine Duhamel Higgs Wiener test inherits the inverse-band squared rate. -/
theorem exists_norm_sq_closed_derivativeDuhamelHiggs_test_le_fullInterval :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {κ T : ℝ}
      {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsInitialClassFlow S κ T A₀ B → κ < 1 → T ≤ 1 →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
      let L := 2 * ‖((ContinuousLinearMap.coeLM ℝ).comp S.ρStar).toContinuousBilinearMap‖
      let W := Real.sqrt (weightedCurvature01L2Sq S B 0 T)
      ∀ (k : Fin 2) {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
        ∀ (ε : ℝ) {M N : ℝ}, 0 < M → 0 < N → ∀ t ∈ Icc 0 T, ∀ (x : Torus2) (u : V),
        let K (s : ℝ) (y : Torus2) := derivativeDuhamelHiggsKernel S B p k ρ χ ε M N s y t x
        ∀ a : cylindricalIntervalClosure V,
          (a : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun z => (K z.1 z.2).adjoint u) →
          ‖a‖ ^ 2 ≤ ‖u‖ ^ 2 * (C * (1 + L * W) ^ 2 / max M N ^ 2) := by
  obtain ⟨C, hC, hMass⟩ := exists_lintegral_sq_derivativeDuhamelHiggsKernel_le_fullInterval
    (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨C, hC, ?_⟩
  intro S κ T A₀ B hI hκ hT p hp L W k ρ χ hρ hχ hSupp ε M N hM hN t ht x u K a ha
  exact norm_sq_closed_test_le K t u a ha (by positivity)
    (hMass S hI hκ hT hp k hρ hχ hSupp ε hM hN t ht x)

end YangMillsGlobal
