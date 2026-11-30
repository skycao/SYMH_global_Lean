/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.FlatHeat.CircleKernel
public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel
public import Mathlib.Analysis.Fourier.AddCircle
public import YangMillsGlobal.Frozen.Analysis.FreqAngle

import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Fourier expansion of the flat heat kernel -/

public section

open Asymptotics Complex Filter MeasureTheory
open scoped FourierTransform Real Topology

namespace YangMillsGlobal

/-- The circle kernel has the Fourier weights of the flat Laplacian, with the
inverse-period factor for unnormalized volume. -/
theorem circleHeatKernel_coe_eq_tsum_fourier {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (circleHeatKernel t (x : AddCircle (2 * Real.pi)) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * ∑' n : ℤ,
        (Real.exp (-t * (n : ℝ) ^ 2) : ℂ) * fourier n
          ((x / (2 * Real.pi)) : UnitAddCircle) := by
  let a : ℝ := Real.pi / t
  have ha : 0 < a := div_pos Real.pi_pos ht
  let f : ℝ → ℂ := fun y => Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * (y : ℂ) ^ 2)
  have hcoeff :
      (𝓕 f) = fun y : ℝ => (1 / Real.sqrt a : ℝ) * Complex.exp (-(t : ℂ) * (y : ℂ) ^ 2) := by
    have hpow : (a : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt a : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ha.le]
      norm_num
    have hparam : -(Real.pi : ℂ) / (a : ℂ) = -(t : ℂ) := by
      have hreal : -Real.pi / a = -t := by
        dsimp [a]
        field_simp [Real.pi_ne_zero]
      exact_mod_cast hreal
    simpa only [f, hpow, hparam, Complex.ofReal_div, Complex.ofReal_one] using
      (fourier_gaussian_pi (b := (a : ℂ)) (by simpa using ha))
  have hdecay (b : ℝ) (hb : 0 < b) :
      (fun y : ℝ => Complex.exp (-(b : ℂ) * (y : ℂ) ^ 2))
        =O[cocompact ℝ] (fun y : ℝ => |y| ^ (-2 : ℝ)) :=
    (isLittleO_exp_neg_mul_sq_cocompact (a := (b : ℂ)) (by simpa using hb) (-2)).isBigO
  have hf : f =O[cocompact ℝ] (fun y : ℝ => |y| ^ (-2 : ℝ)) := by
    simpa only [f, Complex.ofReal_mul, neg_mul] using hdecay (Real.pi * a) (mul_pos Real.pi_pos ha)
  have hFf : (𝓕 f) =O[cocompact ℝ] (fun y : ℝ => |y| ^ (-2 : ℝ)) := by
    rw [hcoeff]
    exact (hdecay t ht).const_mul_left _
  have hPoisson :=
    Real.tsum_eq_tsum_fourier_of_rpow_decay (f := f) (by dsimp [f]; fun_prop)
      (by norm_num : (1 : ℝ) < 2) hf hFf (x / (2 * Real.pi))
  have htranslate (n : ℤ) : f (x / (2 * Real.pi) + (n : ℝ)) =
      (Real.exp (-((x + (n : ℝ) * (2 * Real.pi)) ^ 2) / (4 * t)) : ℂ) := by
    dsimp only [f]
    rw [Complex.ofReal_exp]
    congr 1
    have hreal :
        -Real.pi * a * (x / (2 * Real.pi) + (n : ℝ)) ^ 2 =
          -((x + (n : ℝ) * (2 * Real.pi)) ^ 2) / (4 * t) := by
      dsimp [a]
      field_simp [Real.pi_ne_zero, ht.ne']
      ring
    simpa only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_add,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_intCast] using
      congrArg (fun y : ℝ => (y : ℂ)) hreal
  have hnorm : (Real.sqrt (4 * Real.pi * t))⁻¹ * (1 / Real.sqrt a) =
      (2 * Real.pi)⁻¹ := by
    rw [one_div, ← mul_inv, ← Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi * t)]
    have hprod : 4 * Real.pi * t * a = (2 * Real.pi) ^ 2 := by
      dsimp [a]
      field_simp [ht.ne']
      ring
    rw [hprod, Real.sqrt_sq (by positivity)]
  rw [circleHeatKernel_coe t x ht, Complex.ofReal_mul, Complex.ofReal_tsum]
  simp_rw [← htranslate]
  rw [hPoisson, hcoeff]
  simp_rw [mul_assoc, tsum_mul_left]
  have hexp (n : ℤ) : Complex.exp (-(t : ℂ) * ((n : ℝ) : ℂ) ^ 2) =
      (Real.exp (-t * (n : ℝ) ^ 2) : ℂ) := by
    push_cast
    rfl
  simp only [hexp]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← mul_assoc (4 : ℝ) Real.pi t, hnorm]
  norm_cast

/-- The circle expansion written in the characters of the period-(2π) quotient. -/
theorem circleHeatKernel_eq_tsum_fourier {t : ℝ} (ht : 0 < t)
    (x : AddCircle (2 * Real.pi)) :
    (circleHeatKernel t x : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * ∑' n : ℤ, (Real.exp (-t * (n : ℝ) ^ 2) : ℂ) * fourier n x := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [circleHeatKernel_coe_eq_tsum_fourier ht y]
  congr 1
  apply tsum_congr
  intro n
  congr 1
  rw [fourier_coe_apply (T := 1), fourier_coe_apply (T := 2 * Real.pi)]
  push_cast
  ring_nf

private theorem summable_norm_circleHeatFourier {t : ℝ} (ht : 0 < t)
    (x : AddCircle (2 * Real.pi)) :
    Summable fun n : ℤ => ‖(Real.exp (-t * (n : ℝ) ^ 2) : ℂ) * fourier n x‖ := by
  have hdecay : (fun y : ℝ => Complex.exp (-(t : ℂ) * (y : ℂ) ^ 2))
      =O[cocompact ℝ] (fun y : ℝ => |y| ^ (-2 : ℝ)) :=
    (isLittleO_exp_neg_mul_sq_cocompact (a := (t : ℂ)) (by simpa using ht) (-2)).isBigO
  have hnorm := summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
    (hdecay.norm_left.comp_tendsto Int.tendsto_coe_cofinite)
  refine hnorm.congr fun n => ?_
  simp only [Function.comp_apply, norm_mul, fourier_apply, Circle.norm_coe, mul_one,
    Complex.ofReal_exp]
  push_cast
  rfl

/-- On the two-torus, the Fourier expansion of the product kernel uses inverse
quotient volume as the prefactor. -/
theorem torusHeatKernel_eq_tsum_fourier {t : ℝ} (ht : 0 < t) (x : Torus2) :
    (torusHeatKernel t x : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ ^ 2 * ∑' n : Fin 2 → ℤ,
        (Real.exp (-t * ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2)) : ℂ) *
          (fourier (n 0) (x 0) * fourier (n 1) (x 1)) := by
  rw [torusHeatKernel, Fin.prod_univ_two, Complex.ofReal_mul,
    circleHeatKernel_eq_tsum_fourier ht (x 0), circleHeatKernel_eq_tsum_fourier ht (x 1),
    mul_mul_mul_comm, ← pow_two,
    tsum_mul_tsum_of_summable_norm (summable_norm_circleHeatFourier ht (x 0))
      (summable_norm_circleHeatFourier ht (x 1))]
  congr 1
  rw [← (finTwoArrowEquiv ℤ).tsum_eq]
  apply tsum_congr
  intro n
  change ((Real.exp (-t * (n 0 : ℝ) ^ 2) : ℂ) * fourier (n 0) (x 0)) *
      ((Real.exp (-t * (n 1 : ℝ) ^ 2) : ℂ) * fourier (n 1) (x 1)) = _
  rw [mul_mul_mul_comm, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  ring

/-- The Fourier weights of the two-torus heat kernel are summable at positive time. -/
theorem summable_torusHeatFourierWeight {t : ℝ} (ht : 0 < t) :
    Summable fun k : Fin 2 → ℤ => Real.exp (-t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) := by
  let a (n : ℤ) := Real.exp (-t * (n : ℝ) ^ 2)
  have ha : Summable a := by
    simpa only [a, fourier_eval_zero, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] using summable_norm_circleHeatFourier ht 0
  have hp : Summable (fun x : ℤ × ℤ => a x.1 * a x.2) :=
    ha.mul_of_nonneg ha (fun n => (Real.exp_pos _).le) (fun n => (Real.exp_pos _).le)
  refine (hp.comp_injective (finTwoArrowEquiv ℤ).injective).congr ?_
  intro k
  change a (k 0) * a (k 1) = _
  dsimp only [a]
  rw [← Real.exp_add]
  congr 1
  ring

private theorem addCircle_toCircle_twoPi (x : AddCircle (2 * Real.pi)) :
    AddCircle.toCircle x = Real.Angle.toCircle x := by
  induction x using QuotientAddGroup.induction_on with
  | _ y =>
    change AddCircle.toCircle (y : AddCircle (2 * Real.pi)) =
      Real.Angle.toCircle (y : Real.Angle)
    rw [AddCircle.toCircle_apply_mk, Real.Angle.toCircle_coe,
      div_self (by positivity : 2 * Real.pi ≠ 0), one_mul]

private theorem fourier_torus_eq_toCircle (k : Fin 2 → ℤ) (x : Torus2) :
    fourier (k 0) (x 0) * fourier (k 1) (x 1) = ((freqAngle k x).toCircle : ℂ) := by
  let θ : AddCircle (2 * Real.pi) := k 0 • x 0 + k 1 • x 1
  have hθ : freqAngle k x = θ := rfl
  rw [hθ, ← addCircle_toCircle_twoPi θ]
  dsimp only [θ]
  rw [AddCircle.toCircle_add, Circle.coe_mul, fourier_apply, fourier_apply]

/-- The real Fourier expansion of the heat kernel on the period-(2π) torus. -/
theorem torusHeatKernel_eq_tsum_cos {t : ℝ} (ht : 0 < t) (x : Torus2) :
    torusHeatKernel t x =
      (2 * Real.pi)⁻¹ ^ 2 * ∑' k : Fin 2 → ℤ,
        Real.exp (-t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) * (freqAngle k x).cos := by
  let A (k : Fin 2 → ℤ) := Real.exp (-t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2))
  let F (k : Fin 2 → ℤ) := (A k : ℂ) * (fourier (k 0) (x 0) * fourier (k 1) (x 1))
  have hF : Summable F := by
    apply Summable.of_norm
    simpa only [F, A, norm_mul, fourier_apply, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using summable_torusHeatFourierWeight ht
  calc
    torusHeatKernel t x = ((2 * Real.pi : ℂ)⁻¹ ^ 2 * ∑' k, F k).re :=
      congrArg Complex.re (torusHeatKernel_eq_tsum_fourier ht x)
    _ = _ := by
      have hscale : (2 * Real.pi : ℂ)⁻¹ ^ 2 = (((2 * Real.pi)⁻¹ ^ 2 : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hscale, Complex.re_ofReal_mul]
      congr 1
      change Complex.reCLM (∑' k, F k) = _
      rw [Complex.reCLM.map_tsum hF]
      apply tsum_congr
      intro k
      simp only [Complex.reCLM_apply, F, Complex.re_ofReal_mul, fourier_torus_eq_toCircle,
        Real.Angle.coe_toCircle, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
        Complex.ofReal_im, neg_zero, add_zero, A]

private theorem integral_fourier_neg_mul_fourier {P : ℝ} [hP : Fact (0 < P)] (m n : ℤ) :
    (∫ y : AddCircle P, fourier (-n) y * fourier m y) =
      if m = n then (P : ℂ) else 0 := by
  have hcoeff := congrFun (fourierCoeff_fourier (T := P) m) n
  change (∫ y : AddCircle P, fourier (-n) y * fourier m y ∂AddCircle.haarAddCircle) =
    (Pi.single m (1 : ℂ) : ℤ → ℂ) n at hcoeff
  calc
    _ = P • ∫ y : AddCircle P, fourier (-n) y * fourier m y ∂AddCircle.haarAddCircle := by
      rw [AddCircle.integral_haarAddCircle, smul_smul, mul_inv_cancel₀ hP.out.ne', one_smul]
    _ = _ := by
      rw [hcoeff]
      by_cases h : m = n
      · subst n
        simp [Algebra.smul_def]
      · simp [h, Ne.symm h]

/-- The unnormalized Fourier moment of the circle heat kernel is its heat weight. -/
theorem integral_fourier_neg_mul_circleHeatKernel {t : ℝ} (ht : 0 < t) (n : ℤ) :
    (∫ y : AddCircle (2 * Real.pi), fourier (-n) y * (circleHeatKernel t y : ℂ)) =
      (Real.exp (-t * (n : ℝ) ^ 2) : ℂ) := by
  let P : ℝ := 2 * Real.pi
  have hP : 0 < P := by dsimp [P]; positivity
  let _ : Fact (0 < P) := ⟨hP⟩
  let a (m : ℤ) : ℂ := (Real.exp (-t * (m : ℝ) ^ 2) : ℂ)
  let F (m : ℤ) (y : AddCircle P) : ℂ := a m * (fourier (-n) y * fourier m y)
  have hFi (m : ℤ) : Integrable (F m) := by
    have hcont : Continuous (F m) :=
      continuous_const.mul ((fourier (-n)).continuous.mul (fourier m).continuous)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ha : Summable fun m => ‖a m‖ := by
    simpa only [a, norm_mul, fourier_apply, Circle.norm_coe, mul_one] using
      summable_norm_circleHeatFourier ht 0
  have hFs : Summable fun m => ∫ y : AddCircle P, ‖F m y‖ := by
    simp_rw [F, norm_mul, fourier_apply, Circle.norm_coe, mul_one, integral_const, smul_eq_mul]
    exact ha.mul_left _
  have hsum (y : AddCircle P) :
      fourier (-n) y * (circleHeatKernel t y : ℂ) = (P : ℂ)⁻¹ * ∑' m, F m y := by
    rw [circleHeatKernel_eq_tsum_fourier ht y]
    simp only [P, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [mul_left_comm, ← tsum_mul_left]
    congr 1
    apply tsum_congr
    intro m
    dsimp [F, a]
    ring
  change (∫ y : AddCircle P, fourier (-n) y * (circleHeatKernel t y : ℂ)) = a n
  simp_rw [hsum]
  rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm hFi hFs]
  have hm (m : ℤ) : (∫ y, F m y) = if m = n then a n * (P : ℂ) else 0 := by
    simp only [F, integral_const_mul, integral_fourier_neg_mul_fourier]
    split_ifs with h
    · subst m
      rfl
    · exact mul_zero _
  simp_rw [hm]
  rw [tsum_ite_eq]
  have hPc : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP.ne'
  rw [mul_comm (a n), ← mul_assoc, inv_mul_cancel₀ hPc, one_mul]

private theorem continuous_circleHeatKernel {t : ℝ} (ht : 0 < t) :
    Continuous (circleHeatKernel t) := by
  apply QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp
  exact continuousOn_univ.mp
    (contDiffOn_circleHeatKernel_lift.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun _ _ => ⟨ht, Set.mem_univ _⟩)

private theorem heatFourier_sub {P : ℝ} (k : ℤ) (x y : AddCircle P) :
    fourier k (x - y) = fourier k x * fourier (-k) y := by
  simp only [fourier_apply, sub_eq_add_neg, zsmul_add, smul_neg, AddCircle.toCircle_add,
    Circle.coe_mul, neg_smul]

/-- Convolution of the two wrapped Gaussian kernels adds the elapsed times. -/
theorem integral_circleHeatKernel_mul_sub {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x : AddCircle (2 * Real.pi)) :
    (∫ y, circleHeatKernel s y * circleHeatKernel t (x - y)) =
      circleHeatKernel (s + t) x := by
  let P : ℝ := 2 * Real.pi
  let a (r : ℝ) (n : ℤ) : ℂ := (Real.exp (-r * (n : ℝ) ^ 2) : ℂ)
  let F (n : ℤ) (y : AddCircle P) : ℂ :=
    (a t n * fourier n x) * (fourier (-n) y * (circleHeatKernel s y : ℂ))
  have hFi (n : ℤ) : Integrable (F n) := by
    have hcont : Continuous (F n) := continuous_const.mul
      ((fourier (-n)).continuous.mul
        (Complex.continuous_ofReal.comp (continuous_circleHeatKernel hs)))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFnorm (n : ℤ) (y : AddCircle P) :
      ‖F n y‖ = ‖a t n * fourier n x‖ * circleHeatKernel s y := by
    simp only [F, norm_mul, fourier_apply, Circle.norm_coe, mul_one, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (circleHeatKernel_pos s hs y).le]
  have hFIntegral (n : ℤ) : (∫ y : AddCircle P, ‖F n y‖) = ‖a t n * fourier n x‖ := by
    simp_rw [hFnorm]
    rw [integral_const_mul]
    change ‖a t n * fourier n x‖ * (∫ y : AddCircle (2 * Real.pi), circleHeatKernel s y) = _
    rw [integral_circleHeatKernel s hs, mul_one]
  have hFs : Summable fun n => ∫ y : AddCircle P, ‖F n y‖ := by
    simpa only [hFIntegral] using summable_norm_circleHeatFourier ht x
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, circleHeatKernel_eq_tsum_fourier (add_pos hs ht) x]
  simp only [Complex.ofReal_mul]
  have hsum (y : AddCircle P) :
      (circleHeatKernel s y : ℂ) * (circleHeatKernel t (x - y) : ℂ) =
        (2 * Real.pi : ℂ)⁻¹ * ∑' n, F n y := by
    rw [circleHeatKernel_eq_tsum_fourier ht (x - y), mul_left_comm, ← tsum_mul_left]
    congr 1
    apply tsum_congr
    intro n
    rw [heatFourier_sub]
    dsimp [F, a]
    ring
  simp_rw [hsum]
  rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm hFi hFs]
  congr 1
  apply tsum_congr
  intro n
  dsimp only [F]
  rw [integral_const_mul, integral_fourier_neg_mul_circleHeatKernel hs]
  change (a t n * fourier n x) * a s n = a (s + t) n * fourier n x
  rw [mul_right_comm]
  dsimp [a]
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  ring

/-- The two-torus heat kernels have the convolution semigroup property. -/
theorem integral_torusHeatKernel_mul_sub {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : Torus2) :
    (∫ y, torusHeatKernel s y * torusHeatKernel t (x - y)) = torusHeatKernel (s + t) x := by
  let e := MeasurableEquiv.piFinTwo (fun _ => AddCircle (2 * Real.pi))
  have he : MeasurePreserving e (volume : Measure Torus2) (volume.prod volume) :=
    volume_preserving_piFinTwo (fun _ => AddCircle (2 * Real.pi))
  let g : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℝ :=
    fun z =>
      (circleHeatKernel s z.1 * circleHeatKernel t (x 0 - z.1)) *
        (circleHeatKernel s z.2 * circleHeatKernel t (x 1 - z.2))
  have hcomp : (fun y => torusHeatKernel s y * torusHeatKernel t (x - y)) = g ∘ e := by
    funext y
    rw [torusHeatKernel, torusHeatKernel, Fin.prod_univ_two, Fin.prod_univ_two]
    change (circleHeatKernel s (y 0) * circleHeatKernel s (y 1)) *
        (circleHeatKernel t (x 0 - y 0) * circleHeatKernel t (x 1 - y 1)) = _
    exact mul_mul_mul_comm _ _ _ _
  rw [hcomp]
  change (∫ y : Torus2, g (e y)) = _
  rw [he.integral_comp' g]
  change (∫ z, (circleHeatKernel s z.1 * circleHeatKernel t (x 0 - z.1)) *
    (circleHeatKernel s z.2 * circleHeatKernel t (x 1 - z.2)) ∂(volume.prod volume)) = _
  rw [integral_prod_mul (fun y => circleHeatKernel s y * circleHeatKernel t (x 0 - y))
    (fun y => circleHeatKernel s y * circleHeatKernel t (x 1 - y)),
    integral_circleHeatKernel_mul_sub hs ht,
    integral_circleHeatKernel_mul_sub hs ht, torusHeatKernel, Fin.prod_univ_two]

private theorem integral_circleHeatKernel_mul_re_fourier_one {t : ℝ} (ht : 0 < t) :
    (∫ y : AddCircle (2 * Real.pi), circleHeatKernel t y * (fourier 1 y).re) =
      Real.exp (-t) := by
  have hcont : Continuous (fun y : AddCircle (2 * Real.pi) =>
      fourier 1 y * (circleHeatKernel t y : ℂ)) :=
    (fourier 1).continuous.mul (Complex.continuous_ofReal.comp (continuous_circleHeatKernel ht))
  have hi : Integrable (fun y : AddCircle (2 * Real.pi) =>
      fourier 1 y * (circleHeatKernel t y : ℂ)) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmoment : (∫ y : AddCircle (2 * Real.pi), fourier 1 y * (circleHeatKernel t y : ℂ)) =
      (Real.exp (-t) : ℂ) := by
    simpa [fourier_one] using integral_fourier_neg_mul_circleHeatKernel ht (-1)
  calc
    _ = ∫ y : AddCircle (2 * Real.pi), Complex.re (fourier 1 y * (circleHeatKernel t y : ℂ)) := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)
    _ = Complex.re (∫ y : AddCircle (2 * Real.pi), fourier 1 y * (circleHeatKernel t y : ℂ)) :=
      Complex.reCLM.integral_comp_comm hi
    _ = _ := by rw [hmoment]; exact Complex.ofReal_re _

/-- Each coordinate's first real Fourier moment of the torus kernel is the
unit-frequency heat multiplier. -/
theorem integral_torusHeatKernel_mul_re_fourier_one {t : ℝ} (ht : 0 < t)
    (j : Fin 2) :
    (∫ y : Torus2, torusHeatKernel t y * (fourier 1 (y j)).re) = Real.exp (-t) := by
  let e := MeasurableEquiv.piFinTwo (fun _ => AddCircle (2 * Real.pi))
  have he : MeasurePreserving e (volume : Measure Torus2) (volume.prod volume) :=
    volume_preserving_piFinTwo (fun _ => AddCircle (2 * Real.pi))
  let k := circleHeatKernel t
  let m (x : AddCircle (2 * Real.pi)) := k x * (fourier 1 x).re
  fin_cases j
  · have h : (fun y : Torus2 => torusHeatKernel t y * (fourier 1 (y 0)).re) =
        (fun z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) => m z.1 * k z.2) ∘ e := by
      funext y
      rw [torusHeatKernel, Fin.prod_univ_two]
      change k (y 0) * k (y 1) * (fourier 1 (y 0)).re =
        k (y 0) * (fourier 1 (y 0)).re * k (y 1)
      exact mul_right_comm _ _ _
    change (∫ y : Torus2, torusHeatKernel t y * (fourier 1 (y 0)).re) = _
    rw [h]
    change (∫ y : Torus2, (fun z => m z.1 * k z.2) (e y)) = _
    rw [he.integral_comp' (fun z => m z.1 * k z.2), integral_prod_mul m k]
    dsimp only [m, k]
    rw [
      integral_circleHeatKernel_mul_re_fourier_one ht, integral_circleHeatKernel t ht, mul_one]
  · have h : (fun y : Torus2 => torusHeatKernel t y * (fourier 1 (y 1)).re) =
        (fun z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) => k z.1 * m z.2) ∘ e := by
      funext y
      rw [torusHeatKernel, Fin.prod_univ_two]
      change k (y 0) * k (y 1) * (fourier 1 (y 1)).re =
        k (y 0) * (k (y 1) * (fourier 1 (y 1)).re)
      exact mul_assoc _ _ _
    change (∫ y : Torus2, torusHeatKernel t y * (fourier 1 (y 1)).re) = _
    rw [h]
    change (∫ y : Torus2, (fun z => k z.1 * m z.2) (e y)) = _
    rw [he.integral_comp' (fun z => k z.1 * m z.2), integral_prod_mul k m]
    dsimp only [m, k]
    rw [
      integral_circleHeatKernel t ht, integral_circleHeatKernel_mul_re_fourier_one ht, one_mul]

end YangMillsGlobal
