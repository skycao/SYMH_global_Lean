/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel
public import YangMillsGlobal.Frozen.Setting.TorusPartial

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Fisher bound for the flat heat kernel on the two-torus -/

public section

open MeasureTheory Set
open scoped ContDiff

namespace YangMillsGlobal

private theorem convexOn_log_tsum_exp_affine (a b : ℤ → ℝ)
    (hs : ∀ x, Summable (fun k => Real.exp (a k * x + b k)))
    (hp : ∀ x, 0 < ∑' k, Real.exp (a k * x + b k)) :
    ConvexOn ℝ univ (fun x => Real.log (∑' k, Real.exp (a k * x + b k))) := by
  let E (x : ℝ) (k : ℤ) := Real.exp (a k * x + b k)
  let Z (x : ℝ) := ∑' k, E x k
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ p q hp₀ hq₀ hpq
  let w := p * x + q * y
  let N := Z x ^ p * Z y ^ q
  let u (k : ℤ) := E x k / Z x
  let v (k : ℤ) := E y k / Z y
  have hN : 0 < N := mul_pos (Real.rpow_pos_of_pos (hp x) p) (Real.rpow_pos_of_pos (hp y) q)
  have hu (k : ℤ) : 0 ≤ u k := div_nonneg (Real.exp_nonneg _) (hp x).le
  have hv (k : ℤ) : 0 ≤ v k := div_nonneg (Real.exp_nonneg _) (hp y).le
  have hpoint (k : ℤ) : E w k / N ≤ p * u k + q * v k := by
    have he : u k ^ p * v k ^ q = E w k / N := by
      dsimp only [u, v, N, E]
      rw [Real.div_rpow (Real.exp_nonneg _) (hp x).le,
        Real.div_rpow (Real.exp_nonneg _) (hp y).le,
        ← Real.exp_mul, ← Real.exp_mul, div_mul_div_comm, ← Real.exp_add]
      congr 2
      dsimp only [w]
      calc
        (a k * x + b k) * p + (a k * y + b k) * q =
          a k * (p * x + q * y) + b k * (p + q) := by ring
        _ = _ := by rw [hpq, mul_one]
    rw [← he]
    exact Real.geom_mean_le_arith_mean2_weighted hp₀ hq₀ (hu k) (hv k) hpq
  have hsu : Summable u := (hs x).div_const _
  have hsv : Summable v := (hs y).div_const _
  have hzu : (∑' k, u k) = 1 := by dsimp only [u]; rw [tsum_div_const]; exact div_self (hp x).ne'
  have hzv : (∑' k, v k) = 1 := by dsimp only [v]; rw [tsum_div_const]; exact div_self (hp y).ne'
  let z (k : ℤ) := E w k / N
  let s (k : ℤ) := p * u k + q * v k
  have hzs : Summable z := (hs w).div_const N
  have hss : Summable s := (hsu.mul_left p).add (hsv.mul_left q)
  have hmid : Z w / N ≤ 1 := calc
    _ = ∑' k, z k := tsum_div_const.symm
    _ ≤ ∑' k, s k := Summable.tsum_le_tsum hpoint hzs hss
    _ = 1 := by dsimp only [s]; rw [Summable.tsum_add (hsu.mul_left p) (hsv.mul_left q),
      tsum_mul_left, tsum_mul_left, hzu, hzv, mul_one, mul_one, hpq]
  have hlog : Real.log (Z w) ≤ Real.log (Z x ^ p * Z y ^ q) :=
    Real.log_le_log (hp w) ((div_le_iff₀ hN).mp hmid |>.trans_eq (one_mul N))
  have hx : 0 < Z x := hp x
  have hy : 0 < Z y := hp y
  change Real.log (Z w) ≤ p * Real.log (Z x) + q * Real.log (Z y)
  rwa [Real.log_mul (Real.rpow_pos_of_pos hx p).ne'
    (Real.rpow_pos_of_pos hy q).ne', Real.log_rpow hx, Real.log_rpow hy] at hlog

private theorem convexOn_log_circleHeatKernel_add_quadratic (r : ℝ) (hr : 0 < r)
    (c v : ℝ) :
    ConvexOn ℝ univ (fun x => Real.log (circleHeatKernel r
      ((c + v * x : ℝ) : AddCircle (2 * Real.pi))) + v ^ 2 * x ^ 2 / (4 * r)) := by
  let N := (Real.sqrt (4 * Real.pi * r))⁻¹
  let s (k : ℤ) := c + (k : ℝ) * (2 * Real.pi)
  let a (k : ℤ) := -(2 * v * s k) / (4 * r)
  let b (k : ℤ) := -(s k) ^ 2 / (4 * r) + Real.log N
  let f (x : ℝ) := circleHeatKernel r ((c + v * x : ℝ) : AddCircle (2 * Real.pi))
  let M (x : ℝ) := v ^ 2 * x ^ 2 / (4 * r)
  let G (x : ℝ) (k : ℤ) := Real.exp (-((c + v * x + (k : ℝ) * (2 * Real.pi)) ^ 2) / (4 * r))
  have hN : 0 < N := by dsimp only [N]; positivity
  have hf (x : ℝ) : 0 < f x := circleHeatKernel_pos r hr _
  have hfG (x : ℝ) : f x = N * ∑' k, G x k := circleHeatKernel_coe r _ hr
  have hGs (x : ℝ) : Summable (G x) := by
    by_contra hn
    have h := hf x
    rw [hfG, tsum_eq_zero_of_not_summable hn, mul_zero] at h
    exact (lt_irrefl 0) h
  have hPoint (x : ℝ) (k : ℤ) :
      Real.exp (a k * x + b k) = (N * Real.exp (M x)) * G x k := by
    dsimp only [a, b, s, M, G]
    conv_rhs => rw [← Real.exp_log hN, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hSum (x : ℝ) : Summable (fun k => Real.exp (a k * x + b k)) := by
    simpa only [hPoint] using (hGs x).mul_left (N * Real.exp (M x))
  have hExp (x : ℝ) : (∑' k, Real.exp (a k * x + b k)) = Real.exp (M x) * f x := by
    simp only [hPoint, tsum_mul_left, hfG]
    ring
  have hPos (x : ℝ) : 0 < ∑' k, Real.exp (a k * x + b k) := by
    rw [hExp]
    exact mul_pos (Real.exp_pos _) (hf x)
  have h := convexOn_log_tsum_exp_affine a b hSum hPos
  refine h.congr ?_
  intro x _
  change Real.log (∑' k, Real.exp (a k * x + b k)) = Real.log (f x) + M x
  rw [hExp, Real.log_mul (Real.exp_pos _).ne' (hf x).ne', Real.log_exp]
  exact add_comm _ _

private theorem sq_deriv_div_le_of_convex_log_add_quadratic {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hu₀ : ∀ x, 0 < u x) {r : ℝ}
    (hconv : ConvexOn ℝ univ (fun x => Real.log (u x) + x ^ 2 / (4 * r))) (x : ℝ) :
    deriv u x ^ 2 / u x ≤ deriv (deriv u) x + u x / (2 * r) := by
  let U (x : ℝ) := Real.log (u x) + x ^ 2 / (4 * r)
  have hd (y : ℝ) : DifferentiableAt ℝ u y := hu.differentiable (by norm_num) y
  have hU (y : ℝ) : HasDerivAt U (deriv u y / u y + y / (2 * r)) y := by
    have hp : HasDerivAt (fun s : ℝ => s ^ 2 / (4 * r)) (y / (2 * r)) y := by
      apply (((hasDerivAt_id y).pow 2).div_const (4 * r)).congr_deriv
      change (2 : ℝ) * y ^ 1 * 1 / (4 * r) = y / (2 * r)
      ring
    exact ((hd y).hasDerivAt.log (hu₀ y).ne').add hp
  have hm : Monotone (deriv U) := fun y z hyz =>
    hconv.monotoneOn_deriv (fun y _ => (hU y).differentiableAt) (mem_univ y) (mem_univ z) hyz
  have hu' : ContDiff ℝ 1 (fun y => fderiv ℝ u y 1) :=
    (ContinuousLinearMap.apply ℝ ℝ 1).contDiff.comp (hu.fderiv_right (by norm_num))
  have hdd : DifferentiableAt ℝ (deriv u) x := hu'.differentiable (by simp) x
  have hU' : deriv U = fun y => deriv u y / u y + y / (2 * r) :=
    funext fun y => (hU y).deriv
  have hU₂ : HasDerivAt (fun y => deriv u y / u y + y / (2 * r))
      ((deriv (deriv u) x * u x - deriv u x * deriv u x) / u x ^ 2 + 1 / (2 * r)) x :=
    (hdd.hasDerivAt.div (hd x).hasDerivAt (hu₀ x).ne').add
    ((hasDerivAt_id x).div_const (2 * r))
  have hp := hm.deriv_nonneg (x := x)
  rw [hU', hU₂.deriv] at hp
  have hcross := mul_nonneg hp (sq_nonneg (u x))
  rw [add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 (hu₀ x).ne')] at hcross
  refine (div_le_iff₀ (hu₀ x)).mpr ?_
  calc
    _ ≤ deriv (deriv u) x * u x + (1 / (2 * r)) * u x ^ 2 := by linarith only [hcross]
    _ = _ := by ring

private theorem torusHeatKernel_row_coordinate_curve {r : ℝ} (hr : 0 < r)
    (x y : Torus2) (j : Fin 2) :
    ∃ A c : ℝ, 0 < A ∧ ∀ s : ℝ,
      torusHeatKernel r (x - (y + Pi.single j (s : AddCircle (2 * Real.pi)))) =
        A * circleHeatKernel r ((c + (-1 : ℝ) * s : ℝ) : AddCircle (2 * Real.pi)) := by
  obtain ⟨ξ, hξ⟩ := torusProj_surjective (x - y)
  let v (s : ℝ) : Torus2 := Pi.single j (s : AddCircle (2 * Real.pi))
  have hsub (s : ℝ) (k : Fin 2) :
      (x - (y + v s) : Torus2) k = torusProj ξ k - v s k := by
    rw [sub_add_eq_sub_sub, ← hξ, Pi.sub_apply]
  fin_cases j
  · refine ⟨circleHeatKernel r (torusProj ξ 1), ξ 0, circleHeatKernel_pos r hr _, fun s => ?_⟩
    have h0 : v s 0 = (s : AddCircle (2 * Real.pi)) := Pi.single_eq_same _ _
    have h1 : v s 1 = 0 := Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0) _
    rw [torusHeatKernel, Fin.prod_univ_two, hsub, hsub, h0, h1, sub_zero, mul_comm]
    simp [torusProj, sub_eq_add_neg]
  · refine ⟨circleHeatKernel r (torusProj ξ 0), ξ 1, circleHeatKernel_pos r hr _, fun s => ?_⟩
    have h0 : v s 0 = 0 := Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1) _
    have h1 : v s 1 = (s : AddCircle (2 * Real.pi)) := Pi.single_eq_same _ _
    rw [torusHeatKernel, Fin.prod_univ_two, hsub, hsub, h0, h1, sub_zero]
    simp [torusProj, sub_eq_add_neg]

private theorem torusPartial_torus_line_eq_deriv {f : Torus2 → ℝ} (y : Torus2) (j : Fin 2)
    (s : ℝ) :
    torusPartial j f (y + Pi.single j (s : AddCircle (2 * Real.pi))) =
      deriv (fun z : ℝ => f (y + Pi.single j (z : AddCircle (2 * Real.pi)))) s := by
  let g (s : ℝ) := f (y + Pi.single j (s : AddCircle (2 * Real.pi)))
  have hshift :
      (fun z : ℝ => f (y + Pi.single j (s : AddCircle (2 * Real.pi)) +
        Pi.single j (z : AddCircle (2 * Real.pi)))) = (fun z => g (s + z)) := by
    funext z
    simp only [g, AddCircle.coe_add, Pi.single_add, add_assoc]
  rw [torusPartial, hshift, deriv_comp_const_add, add_zero]

/-- One coordinate of the positive Gaussian heat row satisfies the
square-gradient bound with the exact reciprocal-lag constant. -/
theorem sq_torusPartial_torusHeatKernel_row_div_le {r : ℝ} (hr : 0 < r)
    (x y : Torus2) (j : Fin 2) :
    let K (y : Torus2) := torusHeatKernel r (x - y)
    torusPartial j K y ^ 2 / K y ≤ torusPartial j (torusPartial j K) y + K y / (2 * r) := by
  let K (z : Torus2) := torusHeatKernel r (x - z)
  let U (s : ℝ) := torusHeatKernel r (x - (y + Pi.single j (s : AddCircle (2 * Real.pi))))
  obtain ⟨A, c, hA, hU⟩ := torusHeatKernel_row_coordinate_curve hr x y j
  have hUA (s : ℝ) :
      U s = A * circleHeatKernel r ((c + (-1 : ℝ) * s : ℝ) : AddCircle (2 * Real.pi)) := hU s
  have hC : ContDiff ℝ 2 (fun s : ℝ =>
      circleHeatKernel r ((c + (-1 : ℝ) * s : ℝ) : AddCircle (2 * Real.pi))) := by
    exact (contDiffOn_circleHeatKernel_lift.comp_contDiff
      (contDiff_const.prodMk (contDiff_const.add (contDiff_const.mul contDiff_id)))
      (fun _ => ⟨hr, mem_univ _⟩)).of_le (by simp)
  have hU₂ : ContDiff ℝ 2 U := by
    rw [funext hUA]
    exact contDiff_const.mul hC
  have hu₀ (s : ℝ) : 0 < U s := torusHeatKernel_pos hr _
  have hCvx := (convexOn_log_circleHeatKernel_add_quadratic r hr c (-1)).add
    (convexOn_const (c := Real.log A) convex_univ)
  have hCvx' : ConvexOn ℝ univ (fun s => Real.log (U s) + s ^ 2 / (4 * r)) := by
    refine hCvx.congr ?_
    intro s _
    change (Real.log (circleHeatKernel r ((c + (-1 : ℝ) * s : ℝ) :
      AddCircle (2 * Real.pi))) + (-1) ^ 2 * s ^ 2 / (4 * r)) + Real.log A =
        Real.log (U s) + s ^ 2 / (4 * r)
    rw [hUA, Real.log_mul hA.ne' (circleHeatKernel_pos r hr _).ne']
    ring
  have hD := sq_deriv_div_le_of_convex_log_add_quadratic hU₂ hu₀ hCvx' 0
  have hU₀ : U 0 = K y := by simp [U, K]
  have h1 : deriv U 0 = torusPartial j K y := by rfl
  have h2 : deriv (deriv U) 0 = torusPartial j (torusPartial j K) y := by
    rw [show deriv U = fun s : ℝ => torusPartial j K
        (y + Pi.single j (s : AddCircle (2 * Real.pi))) from
      funext fun s => (torusPartial_torus_line_eq_deriv (f := K) y j s).symm]
    rfl
  simpa only [hU₀, h1, h2] using hD

private theorem contDiff_torusHeatKernel_row {r : ℝ} (hr : 0 < r) (x : Torus2) :
    ContDiff ℝ 2 ((fun y => torusHeatKernel r (x - y)) ∘ torusProj) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have hξ (z : Fin 2 → ℝ) : torusProj ξ - torusProj z = torusProj (ξ - z) := by
    ext j
    simp [torusProj]
  rw [show (fun y => torusHeatKernel r (torusProj ξ - y)) ∘ torusProj =
    (fun z => torusHeatKernel r (torusProj (ξ - z))) from
    funext fun z => congrArg (torusHeatKernel r) (hξ z)]
  exact (contDiffOn_torusHeatKernel_lift.comp_contDiff
    (contDiff_const.prodMk (contDiff_const.sub contDiff_id))
    (fun _ => ⟨hr, mem_univ _⟩)).of_le (by simp)

private theorem contDiff_torusPartial_row {K : Torus2 → ℝ}
    (hK : ContDiff ℝ 2 (K ∘ torusProj)) (j : Fin 2) :
    ContDiff ℝ 1 (torusPartial j K ∘ torusProj) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ (K ∘ torusProj)) := hK.fderiv_right (by norm_num)
  rw [show torusPartial j K ∘ torusProj =
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘ fderiv ℝ (K ∘ torusProj) from
    funext fun y => torusPartial_torusProj (hK.differentiable (by norm_num) y) j]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).contDiff.comp hD

/-- The Fisher integral of one coordinate of the heat row is bounded by
`1/(2r)` for unnormalized torus volume and mass-one heat kernel. -/
theorem integral_sq_torusPartial_torusHeatKernel_row_div_le {r : ℝ} (hr : 0 < r)
    (x : Torus2) (j : Fin 2) :
    let K (y : Torus2) := torusHeatKernel r (x - y)
    (∫ y, torusPartial j K y ^ 2 / K y) ≤ 1 / (2 * r) := by
  let K (y : Torus2) := torusHeatKernel r (x - y)
  have hK : ContDiff ℝ 2 (K ∘ torusProj) := contDiff_torusHeatKernel_row hr x
  have hKc := continuous_of_continuous_comp_torusProj hK.continuous
  have hK₀ (y : Torus2) : 0 < K y := torusHeatKernel_pos hr _
  have hK' := continuous_torusPartial (hK.of_le (by norm_num)) j
  have hK'' := continuous_torusPartial (contDiff_torusPartial_row hK j) j
  have hI : Integrable (fun y => torusPartial j K y ^ 2 / K y) volume :=
    ((hK'.pow 2).div hKc (fun y => (hK₀ y).ne')).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hI₂ : Integrable (torusPartial j (torusPartial j K)) volume :=
    hK''.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hIK : Integrable (fun y => K y / (2 * r)) volume :=
    (hKc.div_const _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hMass : (∫ y, K y) = 1 := by
    dsimp only [K]
    rw [integral_sub_left_eq_self _ _ x, integral_torusHeatKernel hr]
  calc
    _ ≤ ∫ y, torusPartial j (torusPartial j K) y + K y / (2 * r) :=
      integral_mono hI (hI₂.add hIK) (fun y => sq_torusPartial_torusHeatKernel_row_div_le hr x y j)
    _ = _ := by
      rw [integral_add hI₂ hIK, integral_torusPartial_eq_zero (contDiff_torusPartial_row hK j),
        integral_div, hMass, zero_add]

/-- In dimension two the total Fisher integral of the flat heat row is
at most the reciprocal of its positive time lag. -/
theorem integral_torusHeatKernel_row_fisher_le {r : ℝ} (hr : 0 < r) (x : Torus2) :
    let K (y : Torus2) := torusHeatKernel r (x - y)
    (∫ y, ∑ j : Fin 2, torusPartial j K y ^ 2 / K y) ≤ 1 / r := by
  let K (y : Torus2) := torusHeatKernel r (x - y)
  have hI (j : Fin 2) : Integrable (fun y => torusPartial j K y ^ 2 / K y) volume := by
    have hK := contDiff_torusHeatKernel_row hr x
    have hKc : Continuous K := continuous_of_continuous_comp_torusProj hK.continuous
    exact (((continuous_torusPartial (hK.of_le (by norm_num)) j).pow 2).div hKc
      (fun y => (torusHeatKernel_pos hr (x - y)).ne')).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  change (∫ y, ∑ j : Fin 2, torusPartial j K y ^ 2 / K y) ≤ 1 / r
  simp only [Fin.sum_univ_two]
  rw [integral_add (hI 0) (hI 1)]
  exact (add_le_add (integral_sq_torusPartial_torusHeatKernel_row_div_le hr x 0)
    (integral_sq_torusPartial_torusHeatKernel_row_div_le hr x 1)).trans_eq (by ring)

end YangMillsGlobal

end
