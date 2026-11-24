module

public import YangMillsGlobal.YMFlow.FlatHeat.Parseval
public import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-! # The flat heat multiplier on Fourier coefficients and the spectral energy drop -/

public section

open MeasureTheory
open scoped NNReal

namespace YangMillsGlobal

/-- Characters are additive in the torus variable. -/
theorem torusChar_add (k : Fin 2 → ℤ) (a b : Torus2) :
    torusChar k (a + b) = torusChar k a * torusChar k b := by
  simp only [torusChar, Pi.add_apply, fourier_apply, zsmul_add, AddCircle.toCircle_add,
    Circle.coe_mul]
  ring

/-- Kernel coefficient: the unnormalized Fourier coefficient of the torus heat kernel. -/
private theorem integral_torusHeatKernel_mul_torusChar {t : ℝ} (ht : 0 < t)
    (k : Fin 2 → ℤ) :
    (∫ y : Torus2, (torusHeatKernel t y : ℂ) * torusChar (-k) y) =
      (Real.exp (-t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) : ℂ) := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => AddCircle (2 * Real.pi))
  have he : MeasurePreserving e (volume : Measure Torus2) (volume.prod volume) :=
    volume_preserving_piFinTwo (fun _ : Fin 2 => AddCircle (2 * Real.pi))
  let m (n : ℤ) (z : AddCircle (2 * Real.pi)) : ℂ :=
    fourier (-n) z * (circleHeatKernel t z : ℂ)
  have hcomp : (fun y : Torus2 => (torusHeatKernel t y : ℂ) * torusChar (-k) y) =
      (fun z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) =>
        m (k 0) z.1 * m (k 1) z.2) ∘ e := by
    funext y
    change ((∏ j : Fin 2, circleHeatKernel t (y j) : ℝ) : ℂ) *
        (fourier ((-k) 0) (y 0) * fourier ((-k) 1) (y 1)) =
      fourier (-(k 0)) (y 0) * (circleHeatKernel t (y 0) : ℂ) *
        (fourier (-(k 1)) (y 1) * (circleHeatKernel t (y 1) : ℂ))
    simp only [Fin.prod_univ_two, Complex.ofReal_mul, Pi.neg_apply]
    ring
  rw [hcomp]
  change (∫ y : Torus2, (fun z => m (k 0) z.1 * m (k 1) z.2) (e y)) = _
  rw [he.integral_comp' (fun z => m (k 0) z.1 * m (k 1) z.2),
    integral_prod_mul (m (k 0)) (m (k 1))]
  simp only [m, integral_fourier_neg_mul_circleHeatKernel ht]
  rw [← Complex.ofReal_mul, ← Real.exp_add, mul_add]

/-- At positive time the flat heat evolution multiplies each unnormalized Fourier
coefficient by its heat weight. -/
theorem torusFourierCoeff_flatHeatEvolution_pos {t : ℝ≥0} (ht : (0 : ℝ) < t)
    (f : C(Torus2, ℂ)) (k : Fin 2 → ℤ) :
    torusFourierCoeff (flatHeatEvolution t f) k =
      (Real.exp (-(t : ℝ) * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) : ℂ) *
        torusFourierCoeff f k := by
  let F : Torus2 → Torus2 → ℂ := fun x y =>
    (torusHeatKernel (t : ℝ) y : ℂ) * (torusChar (-k) x * f (x - y))
  have hFc : Continuous (fun p : Torus2 × Torus2 =>
      (torusHeatKernel (t : ℝ) p.2 : ℂ) * (torusChar (-k) p.1 * f (p.1 - p.2))) :=
    (Complex.continuous_ofReal.comp ((continuous_torusHeatKernel ht).comp continuous_snd)).mul
      (((continuous_torusChar (-k)).comp continuous_fst).mul
        (f.continuous.comp (continuous_fst.sub continuous_snd)))
  have hF : Integrable (Function.uncurry F) ((volume : Measure Torus2).prod volume) :=
    hFc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hCoeff : torusFourierCoeff (flatHeatEvolution t f) k = ∫ x, ∫ y, F x y := by
    unfold torusFourierCoeff
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [F]
    rw [flatHeatEvolution_apply_pos ht, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [Complex.real_smul]
    ring
  have hTranslate (y : Torus2) :
      (∫ x, F x y) = (torusHeatKernel (t : ℝ) y : ℂ) * torusChar (-k) y *
        torusFourierCoeff f k := by
    dsimp only [F]
    rw [integral_const_mul]
    have hshift : (∫ x, torusChar (-k) x * f (x - y)) =
        ∫ z, torusChar (-k) (y + z) * f z := by
      have h := integral_add_left_eq_self (μ := (volume : Measure Torus2))
        (fun x => torusChar (-k) x * f (x - y)) y
      simp only [add_sub_cancel_left] at h
      exact h.symm
    rw [hshift]
    simp only [torusChar_add, mul_assoc]
    rw [integral_const_mul]
    unfold torusFourierCoeff
    ring
  rw [hCoeff, integral_integral_swap hF]
  simp_rw [hTranslate]
  rw [integral_mul_const, integral_torusHeatKernel_mul_torusChar ht k]

/-- The exact Fourier multiplier of the flat heat evolution, for all nonnegative times. -/
theorem torusFourierCoeff_flatHeatEvolution (t : ℝ≥0) (f : C(Torus2, ℂ))
    (k : Fin 2 → ℤ) :
    torusFourierCoeff (flatHeatEvolution t f) k =
      (Real.exp (-(t : ℝ) * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) : ℂ) *
        torusFourierCoeff f k := by
  by_cases ht : (0 : ℝ) < t
  · exact torusFourierCoeff_flatHeatEvolution_pos ht f k
  · have ht0 : t = 0 := by exact_mod_cast le_antisymm (le_of_not_gt ht) t.coe_nonneg
    subst ht0
    simp [flatHeatEvolution_zero]

/-- Spectral energy-drop identity (Parseval plus the exact multiplier only). -/
theorem hasSum_flatHeatEvolution_energy_drop (t : ℝ≥0) (f : C(Torus2, ℂ)) :
    HasSum (fun k : Fin 2 → ℤ =>
        (1 - Real.exp (-(t : ℝ) * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) ^ 2) *
          ‖torusFourierCoeff f k‖ ^ 2)
      ((2 * Real.pi) ^ 2 * ((∫ x, ‖f x‖ ^ 2) - ∫ x, ‖flatHeatEvolution t f x‖ ^ 2)) := by
  have hf := hasSum_sq_torusFourierCoeff f
  have hPf := hasSum_sq_torusFourierCoeff (flatHeatEvolution t f)
  have hterm (k : Fin 2 → ℤ) :
      ‖torusFourierCoeff (flatHeatEvolution t f) k‖ ^ 2 =
        Real.exp (-(t : ℝ) * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) ^ 2 *
          ‖torusFourierCoeff f k‖ ^ 2 := by
    rw [torusFourierCoeff_flatHeatEvolution, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  simp only [hterm] at hPf
  convert hf.sub hPf using 1
  · funext k
    ring
  · ring

end YangMillsGlobal

end
