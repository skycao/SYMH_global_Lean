module

public import YangMillsGlobal.YMFlow.FlatHeat.CircleKernel

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The flat heat kernel on the two-torus
-/

public section

open MeasureTheory Set

namespace YangMillsGlobal

local instance : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

/-- The product of the two mass-one periodic Gaussian factors. -/
@[expose] noncomputable def torusHeatKernel (t : ℝ) (x : Torus2) : ℝ :=
  ∏ j : Fin 2, circleHeatKernel t (x j)

/-- The product kernel is strictly positive for positive elapsed time. -/
theorem torusHeatKernel_pos {t : ℝ} (ht : 0 < t) (x : Torus2) :
    0 < torusHeatKernel t x := by
  rw [torusHeatKernel, Fin.prod_univ_two]
  exact mul_pos (circleHeatKernel_pos t ht _) (circleHeatKernel_pos t ht _)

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

end YangMillsGlobal

end
