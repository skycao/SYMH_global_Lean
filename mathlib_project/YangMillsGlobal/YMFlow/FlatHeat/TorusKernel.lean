/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.FlatHeat.CircleKernel
public import YangMillsGlobal.Frozen.Section9.TorusHeatKernel

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The flat heat kernel on the two-torus
-/

public section

open MeasureTheory Set

namespace YangMillsGlobal

local instance : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

/-- The product kernel is strictly positive for positive elapsed time. -/
theorem torusHeatKernel_pos {t : ℝ} (ht : 0 < t) (x : Torus2) :
    0 < torusHeatKernel t x := by
  rw [torusHeatKernel, Fin.prod_univ_two]
  exact mul_pos (circleHeatKernel_pos t ht _) (circleHeatKernel_pos t ht _)

/-- The torus heat kernel equals the periodization of the two-dimensional Gaussian
at every representative and every positive time (TeX L2579–2586). -/
theorem torusHeatKernel_torusProj_eq_tsum {t : ℝ} (ht : 0 < t) (v : Fin 2 → ℝ) :
    torusHeatKernel t (torusProj v) =
      (4 * Real.pi * t)⁻¹ * ∑' n : Fin 2 → ℤ,
        Real.exp (-(∑ j : Fin 2, (v j + (n j : ℝ) * (2 * Real.pi)) ^ 2) / (4 * t)) := by
  have hNorm (x : ℝ) : Summable fun n : ℤ =>
      ‖Real.exp (-((x + (n : ℝ) * (2 * Real.pi)) ^ 2) / (4 * t))‖ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using
      summable_periodizedGaussian t x ht
  rw [torusHeatKernel, Fin.prod_univ_two]
  simp only [torusProj]
  rw [circleHeatKernel_coe t _ ht, circleHeatKernel_coe t _ ht,
    mul_mul_mul_comm, tsum_mul_tsum_of_summable_norm (hNorm (v 0)) (hNorm (v 1))]
  congr 1
  · rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  · rw [← (finTwoArrowEquiv ℤ).symm.tsum_eq]
    refine tsum_congr fun n => ?_
    rw [← Real.exp_add, Fin.sum_univ_two]
    congr 1
    change -((v 0 + (n.1 : ℝ) * (2 * Real.pi)) ^ 2) / (4 * t) +
      -((v 1 + (n.2 : ℝ) * (2 * Real.pi)) ^ 2) / (4 * t) =
      -((v 0 + (n.1 : ℝ) * (2 * Real.pi)) ^ 2 +
        (v 1 + (n.2 : ℝ) * (2 * Real.pi)) ^ 2) / (4 * t)
    ring

/-- Integration uses the unnormalized quotient volume on each circle. -/
theorem integral_torusHeatKernel {t : ℝ} (ht : 0 < t) :
    (∫ x, torusHeatKernel t x) = 1 := by
  let e := MeasurableEquiv.piFinTwo (fun _ => AddCircle (2 * Real.pi))
  have he : MeasurePreserving e (volume : Measure Torus2) (volume.prod volume) :=
    volume_preserving_piFinTwo (fun _ => AddCircle (2 * Real.pi))
  let g : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℝ :=
    fun z => circleHeatKernel t z.1 * circleHeatKernel t z.2
  have hcomp : (fun x => torusHeatKernel t x) = g ∘ e := by
    funext x
    rw [torusHeatKernel, Fin.prod_univ_two]
    rfl
  rw [hcomp]
  change (∫ x : Torus2, g (e x)) = 1
  rw [he.integral_comp' g]
  change (∫ x, circleHeatKernel t x.1 * circleHeatKernel t x.2
      ∂(volume.prod volume)) = 1
  simp only [integral_prod_mul, integral_circleHeatKernel t ht, one_mul]

/-- The heat kernel is jointly smooth in positive time and the periodic lift. -/
theorem contDiffOn_torusHeatKernel_lift :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => torusHeatKernel q.1 (torusProj q.2))
      (Ioi (0 : ℝ) ×ˢ univ) := by
  have hfactor (j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => circleHeatKernel q.1
        (q.2 j : AddCircle (2 * Real.pi))) (Ioi (0 : ℝ) ×ˢ univ) := by
    have hproj : ContDiff ℝ (⊤ : ℕ∞)
        (fun q : ℝ × (Fin 2 → ℝ) => (q.1, q.2 j)) :=
      contDiff_fst.prodMk ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) j).comp contDiff_snd)
    exact contDiffOn_circleHeatKernel_lift.comp hproj.contDiffOn
      (fun q hq => ⟨hq.1, mem_univ _⟩)
  simpa only [torusHeatKernel, Fin.prod_univ_two, torusProj] using (hfactor 0).mul (hfactor 1)

private theorem differentiableAt_circleHeatKernel_time {t : ℝ} (ht : 0 < t) (x : ℝ) :
    DifferentiableAt ℝ (fun s => circleHeatKernel s (x : AddCircle (2 * Real.pi))) t := by
  have hcurve : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => (s, x)) :=
    contDiff_id.prodMk contDiff_const
  have h : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun s => circleHeatKernel s (x : AddCircle (2 * Real.pi))) (Ioi 0) :=
    contDiffOn_circleHeatKernel_lift.comp hcurve.contDiffOn
      (fun s hs => ⟨hs, mem_univ _⟩)
  exact (h.differentiableOn (by simp) t ht).differentiableAt (Ioi_mem_nhds ht)

/-- On the periodic lift, the time derivative is the sum of the second spatial derivatives. -/
theorem deriv_torusHeatKernel {t : ℝ} (ht : 0 < t) (x : Fin 2 → ℝ) :
    deriv (fun s => torusHeatKernel s (torusProj x)) t =
      ∑ j : Fin 2, iteratedDeriv 2
        (fun y => torusHeatKernel t (torusProj (Function.update x j y))) (x j) := by
  have h0 : (fun y => torusHeatKernel t (torusProj (Function.update x 0 y))) =
      (fun y : ℝ => circleHeatKernel t (y : AddCircle (2 * Real.pi)) *
        circleHeatKernel t (x 1 : AddCircle (2 * Real.pi))) := by
    funext y
    simp [torusHeatKernel, Fin.prod_univ_two, torusProj]
  have h1 : (fun y => torusHeatKernel t (torusProj (Function.update x 1 y))) =
      (fun y : ℝ => circleHeatKernel t (x 0 : AddCircle (2 * Real.pi)) *
        circleHeatKernel t (y : AddCircle (2 * Real.pi))) := by
    funext y
    simp [torusHeatKernel, Fin.prod_univ_two, torusProj]
  rw [Fin.sum_univ_two, h0, h1]
  simp only [torusHeatKernel, Fin.prod_univ_two, torusProj]
  rw [deriv_fun_mul (differentiableAt_circleHeatKernel_time ht (x 0))
    (differentiableAt_circleHeatKernel_time ht (x 1)),
    deriv_circleHeatKernel t (x 0) ht, deriv_circleHeatKernel t (x 1) ht,
    iteratedDeriv_mul_const_field, iteratedDeriv_const_mul_field]

/-- Mixed derivatives of the lifted two-torus kernel separate into the circle factors. -/
theorem iteratedDeriv_torusHeatKernel_lift (m n : ℕ) (t x y : ℝ) :
    iteratedDeriv m (fun u => iteratedDeriv n
      (fun v => torusHeatKernel t (torusProj ![u, v])) y) x =
      iteratedDeriv m (fun u : ℝ => circleHeatKernel t (u : AddCircle (2 * Real.pi))) x *
      iteratedDeriv n (fun v : ℝ => circleHeatKernel t (v : AddCircle (2 * Real.pi))) y := by
  simp only [torusHeatKernel, Fin.prod_univ_two, torusProj, Matrix.cons_val_zero,
    Matrix.cons_val_one, iteratedDeriv_const_mul_field, iteratedDeriv_mul_const_field]

/-- The derivative's period-cell integral has the scaling of its total spatial order. -/
theorem exists_integral_norm_iteratedDeriv_torusHeatKernel_le (m n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 0 < t →
      (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
        ‖iteratedDeriv m (fun u => iteratedDeriv n
          (fun v => torusHeatKernel t (torusProj ![u, v])) y) x‖) ≤
        C * t ^ (-((m : ℝ) + (n : ℝ)) / 2) := by
  obtain ⟨C₀, hC₀, hb₀⟩ := exists_integral_norm_iteratedDeriv_circleHeatKernel_le m
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_integral_norm_iteratedDeriv_circleHeatKernel_le n
  refine ⟨C₀ * C₁, mul_nonneg hC₀ hC₁, fun t ht => ?_⟩
  simp_rw [iteratedDeriv_torusHeatKernel_lift, norm_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  have hnonneg :
      0 ≤ ∫ y in (0 : ℝ)..(2 * Real.pi),
        ‖iteratedDeriv n (fun v : ℝ => circleHeatKernel t (v : AddCircle (2 * Real.pi))) y‖ :=
    intervalIntegral.integral_nonneg (le_of_lt (mul_pos (by norm_num) Real.pi_pos))
      fun _ _ => norm_nonneg _
  refine (mul_le_mul (hb₀ t ht) (hb₁ t ht) hnonneg
    (mul_nonneg hC₀ (Real.rpow_nonneg (le_of_lt ht) _))).trans_eq ?_
  rw [mul_mul_mul_comm, ← Real.rpow_add ht]
  congr 2
  ring

/-- The Euclidean Gaussian derivative identity on a short lift of the
periodic product kernel has a relative error of order `t ^ 10`. -/
theorem exists_abs_two_mul_torusPartial_torusHeatKernel_add_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ (z : Fin 2 → ℝ) (j : Fin 2),
      |z j| ≤ 1 / 10 →
      |2 * torusPartial j (torusHeatKernel t) (torusProj z) +
          torusHeatKernel t (torusProj z) * (z j / t)| ≤
        C * t ^ 10 * torusHeatKernel t (torusProj z) := by
  obtain ⟨C, hC, hc⟩ := exists_abs_two_mul_deriv_circleHeatKernel_add_le
  refine ⟨C, hC, ?_⟩
  intro t ht ht₁ z j hz
  let k (x : ℝ) := circleHeatKernel t (x : AddCircle (2 * Real.pi))
  have hk (x : ℝ) : 0 ≤ k x := (circleHeatKernel_pos t ht _).le
  have hK : torusHeatKernel t (torusProj z) = k (z 0) * k (z 1) := by
    simp [torusHeatKernel, Fin.prod_univ_two, torusProj, k]
  fin_cases j
  · have hcurve : (fun s : ℝ => torusHeatKernel t
        (torusProj z + Pi.single (0 : Fin 2) (s : AddCircle (2 * Real.pi)))) =
        fun s => k (z 0 + s) * k (z 1) := by
      funext s
      simp [torusHeatKernel, Fin.prod_univ_two, torusProj, k]
    have hp : torusPartial 0 (torusHeatKernel t) (torusProj z) = deriv k (z 0) * k (z 1) := by
      rw [torusPartial, hcurve, deriv_mul_const_field, deriv_comp_const_add, add_zero]
    change |z 0| ≤ 1 / 10 at hz
    change |2 * torusPartial 0 (torusHeatKernel t) (torusProj z) +
      torusHeatKernel t (torusProj z) * (z 0 / t)| ≤ _
    rw [hp, hK, show 2 * (deriv k (z 0) * k (z 1)) + k (z 0) * k (z 1) * (z 0 / t) =
      (2 * deriv k (z 0) + k (z 0) * (z 0 / t)) * k (z 1) by ring,
      abs_mul, abs_of_nonneg (hk (z 1)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc t (z 0) ht ht₁ hz) (hk (z 1))
  · have hcurve : (fun s : ℝ => torusHeatKernel t
        (torusProj z + Pi.single (1 : Fin 2) (s : AddCircle (2 * Real.pi)))) =
        fun s => k (z 0) * k (z 1 + s) := by
      funext s
      simp [torusHeatKernel, Fin.prod_univ_two, torusProj, k]
    have hp : torusPartial 1 (torusHeatKernel t) (torusProj z) = k (z 0) * deriv k (z 1) := by
      rw [torusPartial, hcurve, deriv_const_mul_field, deriv_comp_const_add, add_zero]
    change |z 1| ≤ 1 / 10 at hz
    change |2 * torusPartial 1 (torusHeatKernel t) (torusProj z) +
      torusHeatKernel t (torusProj z) * (z 1 / t)| ≤ _
    rw [hp, hK, show 2 * (k (z 0) * deriv k (z 1)) + k (z 0) * k (z 1) * (z 1 / t) =
      k (z 0) * (2 * deriv k (z 1) + k (z 1) * (z 1 / t)) by ring,
      abs_mul, abs_of_nonneg (hk (z 0)),
      show C * t ^ 10 * (k (z 0) * k (z 1)) = k (z 0) * (C * t ^ 10 * k (z 1)) by ring]
    exact mul_le_mul_of_nonneg_left (hc t (z 1) ht ht₁ hz) (hk (z 0))

end YangMillsGlobal

end
