/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.DerivativeCurvatureBandMoments

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Prod
import YangMillsGlobal.Heat.KernelRowBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.FlatHeat.Fourier
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.FlowCalculus

/-!
# A differentiated Duhamel band followed by a curvature band

The outer kernel is the componentwise covariant heat kernel without
the curvature potential. The inner kernel is the regularized curvature
kernel. Their two physical lag windows delimit both the intermediate
integration time and the original noise time.
-/

public section

open ENNReal Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace YangMillsGlobal

section Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A scalar operator acting on each coordinate of a one-form. -/
@[expose] noncomputable def oneFormDiagonalKernel
    (A : E →L[ℝ] E) : OneFormVal E →L[ℝ] OneFormVal E :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => E)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => A.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i))

theorem oneFormDiagonalKernel_apply (A : E →L[ℝ] E) (u : OneFormVal E) (i : Fin 2) :
    oneFormDiagonalKernel A u i = A (u i) := rfl

theorem norm_oneFormDiagonalKernel_le (A : E →L[ℝ] E) :
    ‖oneFormDiagonalKernel A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [oneFormDiagonalKernel_apply, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm (u i)) 2

end Operator

section Kernel

variable {n : ℕ} {𝔤 V : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The regulator occurs only on the inner curvature band. The outer
terminal gradient acts after the inner kernel. -/
@[expose] noncomputable def derivativeDuhamelCurvatureKernel (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤)
    (p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤)
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (k : Fin 2) (ρ χ : ℝ → ℝ) (ε M N s₁ : ℝ) (y₁ : Torus2) (t : ℝ) (x : Torus2) :
    OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤 :=
  ∫ s in Ioc s₁ t, ∫ y : Torus2,
    (χ (M ^ 2 * (t - s)) • oneFormDiagonalKernel
      (covDTerminalKernel (kernelConnection S.bracket (B t) k) k (p s y t) x)).comp
        (lagLocalizedCovariantHeatKernel q ρ χ ε N s y s₁ y₁)

end Kernel

/-- The intermediate times at which both spatial operators can contribute. -/
@[expose] def duhamelLagWindow (M N s₁ t : ℝ) : Set ℝ :=
  {s | M ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16 ∧
    N ^ 2 * (s - s₁) ∈ Icc (1 / 16 : ℝ) 16}

theorem measurableSet_duhamelLagWindow (M N s₁ t : ℝ) :
    MeasurableSet (duhamelLagWindow M N s₁ t) :=
  (measurableSet_Icc.preimage (by fun_prop : Measurable (fun s => M ^ 2 * (t - s)))).inter
    (measurableSet_Icc.preimage (by fun_prop : Measurable (fun s => N ^ 2 * (s - s₁))))

private theorem bounds_of_mem_dyadicLag {N d : ℝ} (hN : 0 < N)
    (h : N ^ 2 * d ∈ Icc (1 / 16 : ℝ) 16) :
    (N ^ 2)⁻¹ / 16 ≤ d ∧ d ≤ 16 * (N ^ 2)⁻¹ := by
  have hN₂ : 0 < N ^ 2 := pow_pos hN 2
  constructor
  · rw [show (N ^ 2)⁻¹ / 16 = (1 / 16) / N ^ 2 by ring, div_le_iff₀ hN₂, mul_comm]
    exact h.1
  · rw [← div_eq_mul_inv, le_div_iff₀ hN₂, mul_comm]
    exact h.2

theorem duhamelLagWindow_subset_Ioc {M N s₁ t : ℝ} (hM : 0 < M) (hN : 0 < N) :
    duhamelLagWindow M N s₁ t ⊆ Ioc s₁ t := by
  intro s hs
  have h₀ := (bounds_of_mem_dyadicLag hM hs.1).1
  have h₁ := (bounds_of_mem_dyadicLag hN hs.2).1
  exact ⟨sub_pos.1 ((by positivity : 0 < (N ^ 2)⁻¹ / 16).trans_le h₁),
    (sub_pos.1 ((by positivity : 0 < (M ^ 2)⁻¹ / 16).trans_le h₀)).le⟩

/-- The intermediate integration has the narrower of the two time widths. -/
theorem volume_duhamelLagWindow_le {M N s₁ t : ℝ} (hM : 0 < M) (hN : 0 < N) :
    volume (duhamelLagWindow M N s₁ t) ≤ ENNReal.ofReal (16 * (max M N ^ 2)⁻¹) := by
  rcases le_total M N with h | h
  · rw [max_eq_right h]
    have hsub : duhamelLagWindow M N s₁ t ⊆ Icc s₁ (s₁ + 16 * (N ^ 2)⁻¹) := by
      intro s hs
      have h₁ := bounds_of_mem_dyadicLag hN hs.2
      exact ⟨by linarith only [h₁.1, (by positivity : 0 ≤ (N ^ 2)⁻¹ / 16)],
        by linarith only [h₁.2]⟩
    exact (measure_mono hsub).trans_eq (by rw [Real.volume_Icc, add_sub_cancel_left])
  · rw [max_eq_left h]
    have hsub : duhamelLagWindow M N s₁ t ⊆ Icc (t - 16 * (M ^ 2)⁻¹) t := by
      intro s hs
      have h₀ := bounds_of_mem_dyadicLag hM hs.1
      exact ⟨by linarith only [h₀.2],
        by linarith only [h₀.1, (by positivity : 0 ≤ (M ^ 2)⁻¹ / 16)]⟩
    exact (measure_mono hsub).trans_eq (by rw [Real.volume_Icc, _root_.sub_sub_cancel])

/-- The original noise lag is the sum of the two localized lags. -/
theorem totalLag_of_mem_duhamelLagWindow {M N s₁ s t : ℝ} (hM : 0 < M) (hN : 0 < N)
    (hs : s ∈ duhamelLagWindow M N s₁ t) :
    t - s₁ ∈ Icc (((M ^ 2)⁻¹ + (N ^ 2)⁻¹) / 16)
      (16 * ((M ^ 2)⁻¹ + (N ^ 2)⁻¹)) := by
  have h₀ := bounds_of_mem_dyadicLag hM hs.1
  have h₁ := bounds_of_mem_dyadicLag hN hs.2
  exact ⟨by linarith only [h₀.1, h₁.1], by linarith only [h₀.2, h₁.2]⟩

section KernelSupport

variable {n : ℕ} {𝔤 V : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

private theorem derivativeDuhamel_integrand_eq_zero
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤)
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (k : Fin 2) (ρ : ℝ → ℝ) {χ : ℝ → ℝ}
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε M N s₁ : ℝ) (y₁ : Torus2) (t : ℝ) (x : Torus2) {s : ℝ} (y : Torus2)
    (hs : s ∉ duhamelLagWindow M N s₁ t) :
    (χ (M ^ 2 * (t - s)) • oneFormDiagonalKernel
      (covDTerminalKernel (kernelConnection S.bracket (B t) k) k (p s y t) x)).comp
        (lagLocalizedCovariantHeatKernel q ρ χ ε N s y s₁ y₁) = 0 := by
  by_cases h : M ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16
  · have h' : N ^ 2 * (s - s₁) ∉ Icc (1 / 16 : ℝ) 16 := fun h' => hs ⟨h, h'⟩
    rw [lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem q hSupp ρ ε N s y s₁ y₁ h']
    exact ContinuousLinearMap.comp_zero _
  · have hz : χ (M ^ 2 * (t - s)) = 0 := by
      by_contra hn
      exact h (hSupp hn)
    rw [hz, zero_smul, ContinuousLinearMap.zero_comp]

theorem derivativeDuhamelCurvatureKernel_eq_setIntegral
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤)
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (k : Fin 2) (ρ : ℝ → ℝ) {χ : ℝ → ℝ}
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {M N : ℝ} (hM : 0 < M) (hN : 0 < N)
    (s₁ : ℝ) (y₁ : Torus2) (t : ℝ) (x : Torus2) :
    derivativeDuhamelCurvatureKernel S B p q k ρ χ ε M N s₁ y₁ t x =
      ∫ s in duhamelLagWindow M N s₁ t, ∫ y : Torus2,
        (χ (M ^ 2 * (t - s)) • oneFormDiagonalKernel
          (covDTerminalKernel (kernelConnection S.bracket (B t) k) k (p s y t) x)).comp
            (lagLocalizedCovariantHeatKernel q ρ χ ε N s y s₁ y₁) := by
  classical
  rw [derivativeDuhamelCurvatureKernel, ← integral_indicator measurableSet_Ioc,
    ← integral_indicator (measurableSet_duhamelLagWindow M N s₁ t)]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs : s ∈ duhamelLagWindow M N s₁ t
  · rw [indicator_of_mem (duhamelLagWindow_subset_Ioc hM hN hs), indicator_of_mem hs]
  · have hz : (∫ y : Torus2,
        (χ (M ^ 2 * (t - s)) • oneFormDiagonalKernel
          (covDTerminalKernel (kernelConnection S.bracket (B t) k) k (p s y t) x)).comp
            (lagLocalizedCovariantHeatKernel q ρ χ ε N s y s₁ y₁)) = 0 :=
      integral_eq_zero_of_ae (ae_of_all _ fun y =>
        derivativeDuhamel_integrand_eq_zero S B p q k ρ hSupp ε M N s₁ y₁ t x y hs)
    rw [indicator_of_notMem hs]
    by_cases h : s ∈ Ioc s₁ t
    · rw [indicator_of_mem h, hz]
    · rw [indicator_of_notMem h]

/-- The actual composed kernel vanishes beyond the sum of the two lag bands. -/
theorem derivativeDuhamelCurvatureKernel_eq_zero_outside_lag
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤)
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (k : Fin 2) (ρ : ℝ → ℝ) {χ : ℝ → ℝ}
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {M N : ℝ} (hM : 0 < M) (hN : 0 < N)
    {s₁ t : ℝ} (y₁ x : Torus2)
    (h : t - s₁ ∉ Icc (((M ^ 2)⁻¹ + (N ^ 2)⁻¹) / 16)
      (16 * ((M ^ 2)⁻¹ + (N ^ 2)⁻¹))) :
    derivativeDuhamelCurvatureKernel S B p q k ρ χ ε M N s₁ y₁ t x = 0 := by
  rw [derivativeDuhamelCurvatureKernel_eq_setIntegral S B p q k ρ hSupp ε hM hN s₁ y₁ t x]
  have hEmpty : duhamelLagWindow M N s₁ t = ∅ :=
    eq_empty_iff_forall_notMem.2 (fun _ hs => h (totalLag_of_mem_duhamelLagWindow hM hN hs))
  rw [hEmpty, setIntegral_empty]

end KernelSupport

section FlatMajorant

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

end FlatMajorant

section CurvatureLoss

open Proofs

variable {n : ℕ} {𝔤 V : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

private theorem continuousOn_curvatureSup_slab (S : YMHSetting n 𝔤 V) {T s t : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
    ContinuousOn (fun r => ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) (Icc s t) := by
  have hslab : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s t ×ˢ univ) :=
    (hB.1.of_le (by simp)).mono (fun q hq => ⟨⟨hs.trans_le hq.1.1, hq.1.2.trans ht⟩, hq.2⟩)
  let H : C(Icc s t × Torus2, 𝔤) := ⟨_,
    continuous_torusLift_slab (f := fun r z => curvature S (B r) z 0 1)
      (contDiffOn_curvature S hst (m := 0) (by simpa only [zero_add] using hslab)).continuousOn⟩
  rw [continuousOn_iff_continuous_domRestrict]
  convert H.curry.continuous.norm using 1
  funext r
  exact (ContinuousMap.norm_eq_iSup_norm (H.curry r)).symm

/-- The weighted initial-class curvature bound controls the weighted
squared curvature loss for the scalar terminal gradient. -/
theorem IsInitialClassFlow.exists_weightedCurvature01L2Sq_le
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) :
    ∃ C : ℝ≥0, ∀ {s t : ℝ}, 0 < s → s < t → t ≤ T →
      weightedCurvature01L2Sq S B s t ≤ (C : ℝ) ^ 2 * T ^ (1 - κ) / (1 - κ) := by
  obtain ⟨c, hc⟩ := hI.2.1
  let C := c.toNNReal
  let α := (1 + κ) / 2
  let m (r : ℝ) := ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
  refine ⟨C, ?_⟩
  intro s t hs hst ht
  have hm : ContinuousOn m (Icc s t) := continuousOn_curvatureSup_slab S hI.1.2.1 hs hst ht
  have hp : ∀ a b : ℝ, IntervalIntegrable (fun r => (C : ℝ) ^ 2 * r ^ (-κ)) volume a b :=
    fun _ _ => (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -κ)).const_mul _
  have hi : IntervalIntegrable (fun r => (r - s) * m r ^ 2) volume s t :=
    ((continuous_id.sub continuous_const).continuousOn.mul (hm.pow 2)).intervalIntegrable_of_Icc
      hst.le
  calc
    weightedCurvature01L2Sq S B s t ≤ ∫ r in s..t, (C : ℝ) ^ 2 * r ^ (-κ) := by
      apply intervalIntegral.integral_mono_on hst.le hi (hp s t)
      intro r hr
      have hr₀ : 0 < r := hs.trans_le hr.1
      have hpow : 0 < r ^ α := Real.rpow_pos_of_pos hr₀ _
      have hz (z : Torus2) : ‖curvature S (B r) z 0 1‖ ≤ (C : ℝ) * r ^ (-α) := by
        rw [Real.rpow_neg hr₀.le, ← div_eq_mul_inv, le_div_iff₀ hpow, mul_comm]
        exact ((by simpa only [twoFormNorm_curvature_eq_norm] using hc r ⟨hr₀, hr.2.trans ht⟩ z) :
          r ^ α * ‖curvature S (B r) z 0 1‖ ≤ c).trans
          (Real.le_coe_toNNReal _)
      have hmb : m r ≤ (C : ℝ) * r ^ (-α) := ciSup_le hz
      have hb : BddAbove (range fun z : Torus2 => ‖curvature S (B r) z 0 1‖) := by
        refine ⟨(C : ℝ) * r ^ (-α), ?_⟩
        rintro _ ⟨z, rfl⟩
        exact hz z
      have hm₀ : 0 ≤ m r := (norm_nonneg _).trans (le_ciSup hb (0 : Torus2))
      have hrp : r * (r ^ (-α)) ^ (2 : ℕ) = r ^ (-κ) := by
        rw [← Real.rpow_mul_natCast hr₀.le, mul_comm r, ← Real.rpow_add_one hr₀.ne' _]
        congr 1
        norm_num [α]
      calc
        (r - s) * m r ^ 2 ≤ r * ((C : ℝ) * r ^ (-α)) ^ 2 :=
          mul_le_mul (sub_le_self _ hs.le) (pow_le_pow_left₀ hm₀ hmb 2)
            (sq_nonneg _) hr₀.le
        _ = _ := by rw [mul_pow, ← mul_left_comm, hrp]
    _ = (C : ℝ) ^ 2 * ((t ^ (1 - κ) - s ^ (1 - κ)) / (1 - κ)) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
        show -κ + 1 = 1 - κ by ring]
    _ ≤ _ := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((sub_le_self _ (Real.rpow_nonneg hs.le _)).trans
          (Real.rpow_le_rpow (hs.trans hst).le ht (by linarith))) (sq_nonneg _)) (by linarith)

private theorem norm_scalarTerminalGradientKernel_apply_le (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T s t : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hp : IsCovHeatKernel S.bracket T B p)
    (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (k : Fin 2) (y x : Torus2) (w : 𝔤) :
    ‖covDTerminalKernel (kernelConnection S.bracket (B t) k) k (p s y t) x w‖ ≤
      ‖covariantGradient S.bracket (B t) (fun z => p s y t z w) x‖ := by
  have hP : ContDiff ℝ 1 (p s y t ∘ torusProj) := by
    obtain ⟨η, rfl⟩ := torusProj_surjective y
    exact (hp.1.comp_contDiff
      (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
      (fun _ => ⟨hs, hst, ht⟩)).of_le (by simp)
  let A := ContinuousLinearMap.apply ℝ 𝔤 w
  have hApply : torusPartial k (fun z => p s y t z w) x = torusPartial k (p s y t) x w := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    have hD := (hP.differentiable (by simp) ξ).hasFDerivAt
    have h := A.hasFDerivAt.comp ξ hD
    change HasFDerivAt ((A ∘ p s y t) ∘ torusProj) _ ξ at h
    change torusPartial k (A ∘ p s y t) (torusProj ξ) = _
    rw [torusPartial_torusProj h.differentiableAt, torusPartial_torusProj hD.differentiableAt,
      h.fderiv]
    rfl
  rw [covDTerminalKernel, add_apply, ContinuousLinearMap.comp_apply, ← hApply]
  exact PiLp.norm_apply_le (covariantGradient S.bracket (B t) (fun z => p s y t z w) x) k

end CurvatureLoss

section DuhamelMajorant

open Proofs

variable {n : ℕ} {𝔤 V : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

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

omit [FiniteDimensional ℝ 𝔤] in
private theorem norm_lagLocalized_curvatureKernel_le
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) (ε N t s : ℝ) (hst : s ≤ t) (x y : Torus2) :
    ‖lagLocalizedCovariantHeatKernel q ρ χ ε N t x s y‖ ≤ ‖q s y t x‖ := by
  have hr : rhoEps ρ ε (t - s) ∈ Icc (0 : ℝ) 1 :=
    hρ.2.1 _ (by
      rw [zpow_neg, zpow_ofNat]
      exact mul_nonneg (inv_nonneg.2 (sq_nonneg ε)) (sub_nonneg.2 hst))
  have hc := hχ (N ^ 2 * (t - s)) (mul_nonneg (sq_nonneg N) (sub_nonneg.2 hst))
  rw [lagLocalizedCovariantHeatKernel, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hr.1 hc.1)]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_right hr.2 hc.1).trans (by simpa only [one_mul] using hc.2)

private theorem norm_oneFormDiagonal_terminalGrad_smul_le {T s t M W C : ℝ}
    (S : YMHSetting n 𝔤 V) {B : ℝ → Torus2 → OneFormVal 𝔤}
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hp : IsCovHeatKernel S.bracket T B p) (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    (hM : 0 < M) {χ : ℝ → ℝ} (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
    (hband : M ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16)
    (hGrad : ∀ (y x : Torus2) (w : 𝔤),
      ‖covariantGradient S.bracket (B t) (fun z => p s y t z w) x‖ ≤
        C * W * ‖w‖ * Real.sqrt (torusHeatKernel (t - s) (x - y)) / (t - s))
    (hCW : 0 ≤ C * W) (k : Fin 2) (y x : Torus2) :
    ‖χ (M ^ 2 * (t - s)) • oneFormDiagonalKernel
      (covDTerminalKernel (kernelConnection S.bracket (B t) k) k (p s y t) x)‖ ≤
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
  let G := covDTerminalKernel (kernelConnection S.bracket (B t) k) k (p s y t) x
  have hRaw : ‖G‖ ≤ C * W * Real.sqrt (torusHeatKernel d (x - y)) / d := by
    apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg
      (mul_nonneg hCW (Real.sqrt_nonneg _)) hd.le)
    intro w
    exact ((norm_scalarTerminalGradientKernel_apply_le S hp hs hst ht k y x w).trans
      (hGrad y x w)).trans_eq (by ring)
  have hc := hχ (M ^ 2 * d) (mul_nonneg (sq_nonneg _) hd.le)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc.2).trans
    ((norm_oneFormDiagonalKernel_le G).trans (hRaw.trans hCoeff))

/-- The differentiated Duhamel row is bounded by a flat heat profile.
The shorter intermediate time width is kept even when the two bands
have very different scales. Both kernel estimates follow from the
weighted initial-class curvature hypothesis. -/
theorem IsInitialClassFlow.exists_norm_derivativeDuhamelCurvatureKernel_le
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hp : IsCovHeatKernel S.bracket T B p) (hq : IsCovHeatKernelCurv S S.bracket T B q) :
    ∃ A : ℝ, 0 < A ∧ ∀ (k : Fin 2) {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass →
      (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∀ (ε : ℝ) {M N s₁ t : ℝ}, 0 < M → 0 < N → 0 < s₁ → s₁ < t → t ≤ T →
      ∀ y₁ x : Torus2, ‖derivativeDuhamelCurvatureKernel S B p q k ρ χ ε M N s₁ y₁ t x‖ ≤
        A * M * (max M N ^ 2)⁻¹ * torusHeatKernel (2 * (t - s₁)) (x - y₁) := by
  obtain ⟨C, hC, hGrad⟩ := exists_norm_covariantGradient_isCovHeatKernel_le_weightedCurvature01L2
    (𝔨 := 𝔤) (E := 𝔤) (V := V) (n := n)
  obtain ⟨G, hG⟩ := hI.exists_weightedCurvature01L2Sq_le hκ
  obtain ⟨J, _, hJ⟩ := hI.exists_integral_curvatureSup_le hκ
  let L := 2 * ‖S.bracket.toContinuousBilinearMap‖
  let α := (1 + κ) / 2
  let W := 1 + L * Real.sqrt ((G : ℝ) ^ 2 * T ^ (1 - κ) / (1 - κ))
  let D := Real.exp (L * ((J : ℝ) * T ^ (1 - α) / (1 - α)))
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hW : 0 < W := by
    dsimp only [W]
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hL (Real.sqrt_nonneg _))
  have hD : 0 < D := Real.exp_pos _
  let A := 512 * Real.sqrt Real.pi * (C * W) * D
  refine ⟨A, by dsimp only [A]; positivity, ?_⟩
  intro k ρ χ hρ hχ hSupp ε M N s₁ t hM hN hs₁ hs₁t ht y₁ x
  let d := t - s₁
  have hd : 0 < d := sub_pos.2 hs₁t
  let K := duhamelLagWindow M N s₁ t
  let F (s : ℝ) (y : Torus2) :=
    (χ (M ^ 2 * (t - s)) • oneFormDiagonalKernel
      (covDTerminalKernel (kernelConnection S.bracket (B t) k) k (p s y t) x)).comp
        (lagLocalizedCovariantHeatKernel q ρ χ ε N s y s₁ y₁)
  let P := 16 * Real.sqrt Real.pi * (C * W) * M * D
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
    have hGrad' (y z : Torus2) (w : 𝔤) :
        ‖covariantGradient S.bracket (B t) (fun u => p s y t u w) z‖ ≤
          C * W * ‖w‖ * Real.sqrt (torusHeatKernel d₀ (z - y)) / d₀ := by
      have hl : t - s ≤ 1 := (sub_le_self _ hs₀.le).trans (ht.trans hT)
      have hW' : 1 + L * Real.sqrt (weightedCurvature01L2Sq S B s t) ≤ W :=
        add_le_add_right (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (hG hs₀ hst ht)) hL) 1
      exact (hGrad S S.bracket S.bracket_act S.inner_bracket_left hI.1.2.1 hp
        hs₀ hst ht hl y z w).trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hW' hC.le) (norm_nonneg w)) (Real.sqrt_nonneg _)) hd₀.le)
    have hJ' :
        (∫ r in s₁..s, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ≤
          (J : ℝ) * T ^ (1 - α) / (1 - α) := by
      have hα : 0 < 1 - α := by dsimp only [α]; linarith
      exact (hJ s₁ s hs₁.le hs₁s.le hsT).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hs₀.le hsT hα.le) J.coe_nonneg) hα.le)
    let H (y : Torus2) := torusHeatKernel (2 * d₀) (x - y) * torusHeatKernel d₁ (y - y₁)
    have hCont : Continuous H :=
      ((continuous_torusHeatKernel (by positivity : 0 < 2 * d₀)).comp
        (continuous_const.sub continuous_id)).mul
        ((continuous_torusHeatKernel hd₁).comp (continuous_id.sub continuous_const))
    have hBochner : Integrable (fun y : Torus2 => P * H y) volume :=
      (hCont.const_mul P).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hPoint (y : Torus2) : ‖F s y‖ ≤ P * H y := by
      have hp' := norm_oneFormDiagonal_terminalGrad_smul_le S hp hs₀ hst ht hM hχ hs.1
        hGrad' (mul_nonneg hC.le hW.le) k y x
      have hq' : ‖lagLocalizedCovariantHeatKernel q ρ χ ε N s y s₁ y₁‖ ≤
          D * torusHeatKernel d₁ (y - y₁) :=
        (norm_lagLocalized_curvatureKernel_le q hρ hχ ε N s s₁ hs₁s.le y y₁).trans
          ((norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel S hI.1.2.1 hq
            hs₁ hs₁s hsT y₁ y).trans (mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hJ' hL))
              (torusHeatKernel_pos hd₁ _).le))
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
  rw [derivativeDuhamelCurvatureKernel_eq_setIntegral S B p q k ρ hSupp ε hM hN s₁ y₁ t x]
  calc
    _ ≤ (2 * P * torusHeatKernel (2 * d) (x - y₁)) * μ.real univ :=
      norm_integral_le_of_norm_le_const (ae_restrict_of_forall_mem hK hBound)
    _ ≤ (2 * P * torusHeatKernel (2 * d) (x - y₁)) * (16 * (max M N ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left hReal ((mul_nonneg (by positivity)
        (torusHeatKernel_pos (by positivity : 0 < 2 * d) _).le))
    _ = _ := by dsimp only [A, P, d]; ring

end DuhamelMajorant

section SquaredRow

open Proofs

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

variable {n : ℕ} {𝔤 V : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The squared `L²` mass of the genuine differentiated Duhamel kernel has
order `max(M,N)⁻²`, uniformly over the regularizer scale. The outer and
inner dyadic windows can be far apart. -/
theorem IsInitialClassFlow.exists_lintegral_sq_derivativeDuhamelCurvatureKernel_le
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hp : IsCovHeatKernel S.bracket T B p) (hq : IsCovHeatKernelCurv S S.bracket T B q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : Fin 2) {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass →
      (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∀ (ε : ℝ) {M N : ℝ}, 0 < M → 0 < N → ∀ t ∈ Icc 0 T, ∀ x : Torus2,
      (∫⁻ r in Ioc (0 : ℝ) t, ∫⁻ y : Torus2,
        ‖derivativeDuhamelCurvatureKernel S B p q k ρ χ ε M N r y t x‖ₑ ^ 2) ≤
          ENNReal.ofReal (C * (max M N ^ 2)⁻¹) := by
  obtain ⟨A, hA, hD⟩ := hI.exists_norm_derivativeDuhamelCurvatureKernel_le hκ hT hp hq
  obtain ⟨D, hD₀, hHeat⟩ := exists_torusHeatKernel_four_mul_zero_le_div
  refine ⟨256 * A ^ 2 * D, by positivity, ?_⟩
  intro k ρ χ hρ hχ hSupp ε M N hM hN t ht x
  let L := (M ^ 2)⁻¹ + (N ^ 2)⁻¹
  let W := (max M N ^ 2)⁻¹
  let V := Icc (t - 16 * L) t
  let K := A * M * W
  let J := K ^ 2 * (D / (L / 16))
  let F (r : ℝ) (y : Torus2) := derivativeDuhamelCurvatureKernel S B p q k ρ χ ε M N r y t x
  have hL : 0 < L := by dsimp only [L]; positivity
  have hW : 0 < W := by dsimp only [W]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hV : MeasurableSet V := measurableSet_Icc
  have hInner (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) t) :
      (∫⁻ y : Torus2, ‖F r y‖ₑ ^ 2) ≤
        V.indicator (fun _ => ENNReal.ofReal J) r := by
    by_cases hb : t - r ∈ Icc (L / 16) (16 * L)
    · have hd : 0 < t - r := (by positivity : 0 < L / 16).trans_le hb.1
      have hD' := (sub_le_self t hr.1.le).trans (ht.2.trans hT)
      have hrV : r ∈ V := ⟨by linarith only [hb.2], hr.2⟩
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
        derivativeDuhamelCurvatureKernel_eq_zero_outside_lag S B p q k ρ hSupp ε hM hN y x hb
      simp only [hz, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), lintegral_zero, zero_le]
  calc
    _ ≤ ∫⁻ r in Ioc (0 : ℝ) t, V.indicator (fun _ => ENNReal.ofReal J) r := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t))]
        with r hr
      exact hInner r hr
    _ ≤ ∫⁻ r, V.indicator (fun _ => ENNReal.ofReal J) r :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal (256 * (K ^ 2 * D)) := by
      rw [lintegral_indicator_const hV]
      have hv : volume V = ENNReal.ofReal (16 * L) := by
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

end SquaredRow

section TestedCovariance

variable {n : ℕ} {𝔤 V : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
  {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {w : Ω → ℝ → TestDual (OneFormVal 𝔤)}

/-- Two realized tests of the actual kernels at possibly different
terminal times. Their covariance pairs the adjoint rows on the common
part of the two positive-time slabs. -/
theorem IsCylindricalWiener.integral_mul_testedDuhamelGradient
    (hW : IsCylindricalWiener 𝓕 P w)
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤)
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (k j : Fin 2) (ρ χ : ℝ → ℝ) (ε M N₁ N₂ t t' : ℝ) (x x' : Torus2)
    (u v : OneFormVal 𝔤)
    (a b : cylindricalIntervalClosure (OneFormVal 𝔤))
    (ha : (a : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun z =>
        (derivativeDuhamelCurvatureKernel S B p q k ρ χ ε M N₁ z.1 z.2 t x).adjoint u))
    (hb : (b : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      (Prod.fst ⁻¹' Ioc (0 : ℝ) t').indicator (fun z =>
        (lagLocalizedCovariantHeatKernel (curvatureTerminalGradientKernel S B q j)
          ρ χ ε N₂ t' x' z.1 z.2).adjoint v)) :
    (∫ ω, hW.cylindricalIntegration a ω * hW.cylindricalIntegration b ω ∂P) =
      ∫ z in Prod.fst ⁻¹' Ioc (0 : ℝ) (min t t'),
        inner ℝ ((derivativeDuhamelCurvatureKernel S B p q k ρ χ ε M N₁ z.1 z.2 t x).adjoint u)
          ((lagLocalizedCovariantHeatKernel (curvatureTerminalGradientKernel S B q j)
            ρ χ ε N₂ t' x' z.1 z.2).adjoint v) := by
  rw [hW.integral_mul_cylindricalIntegration a b]
  change inner ℝ (a : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2)))
    (b : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) = _
  rw [L2.inner_def, ← integral_indicator (measurableSet_Ioc.preimage measurable_fst)]
  apply integral_congr_ae
  filter_upwards [ha, hb] with z hz hw
  rw [hz, hw]
  have hiff : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (min t t') ↔
      z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) t ∧ z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) t' := by
    change (0 < z.1 ∧ z.1 ≤ min t t') ↔ (0 < z.1 ∧ z.1 ≤ t) ∧ (0 < z.1 ∧ z.1 ≤ t')
    simp only [le_min_iff]
    tauto
  by_cases ht : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) t
  · by_cases ht' : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) t'
    · rw [indicator_of_mem ht, indicator_of_mem ht', indicator_of_mem (hiff.2 ⟨ht, ht'⟩)]
    · rw [indicator_of_notMem ht', inner_zero_right,
        indicator_of_notMem (fun h => ht' (hiff.1 h).2)]
  · rw [indicator_of_notMem ht, inner_zero_left, indicator_of_notMem (fun h => ht (hiff.1 h).1)]

/-- Disjoint time supports give zero covariance for the two realized
tests of the same cylindrical Wiener process. -/
theorem IsCylindricalWiener.integral_mul_testedDuhamelGradient_eq_zero
    (hW : IsCylindricalWiener 𝓕 P w)
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤)
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (k j : Fin 2) (ρ : ℝ → ℝ) {χ : ℝ → ℝ}
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {M N₁ N₂ : ℝ} (hM : 0 < M) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (t t' : ℝ) (x x' : Torus2) (u v : OneFormVal 𝔤)
    (a b : cylindricalIntervalClosure (OneFormVal 𝔤))
    (ha : (a : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun z =>
        (derivativeDuhamelCurvatureKernel S B p q k ρ χ ε M N₁ z.1 z.2 t x).adjoint u))
    (hb : (b : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      (Prod.fst ⁻¹' Ioc (0 : ℝ) t').indicator (fun z =>
        (lagLocalizedCovariantHeatKernel (curvatureTerminalGradientKernel S B q j)
          ρ χ ε N₂ t' x' z.1 z.2).adjoint v))
    (hsep : 16 * ((M ^ 2)⁻¹ + (N₁ ^ 2)⁻¹) < t - t' ∨ 16 * (N₂ ^ 2)⁻¹ < t' - t) :
    (∫ ω, hW.cylindricalIntegration a ω * hW.cylindricalIntegration b ω ∂P) = 0 := by
  rw [hW.integral_mul_testedDuhamelGradient S B p q k j ρ χ ε M N₁ N₂ t t' x x' u v a b ha hb]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (ℝ × Torus2)))
    (measurableSet_Ioc.preimage measurable_fst :
      MeasurableSet (Prod.fst ⁻¹' Ioc (0 : ℝ) (min t t')))]
    with z hz
  have hzt : z.1 ≤ min t t' := hz.2
  rcases hsep with hsep | hsep
  · have h := derivativeDuhamelCurvatureKernel_eq_zero_outside_lag S B p q k ρ hSupp ε hM hN₁
      (s₁ := z.1) (t := t) z.2 x (fun h => by
        linarith only [h.2, hsep, hzt.trans (min_le_right t t')])
    simp only [h, map_zero, zero_apply, inner_zero_left, Pi.zero_apply]
  · have hN := fun h => (not_le_of_gt hsep)
      ((sub_le_sub_left (hzt.trans (min_le_left t t')) _).trans (bounds_of_mem_dyadicLag hN₂ h).2)
    have h := lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem
      (curvatureTerminalGradientKernel S B q j) hSupp ρ ε N₂ t' x' z.1 z.2 hN
    simp only [h, map_zero, zero_apply, inner_zero_right, Pi.zero_apply]

end TestedCovariance

end YangMillsGlobal
