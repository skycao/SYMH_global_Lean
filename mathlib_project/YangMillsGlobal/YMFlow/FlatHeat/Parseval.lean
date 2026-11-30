/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.FlatHeat.Fourier

import Mathlib.Analysis.Fourier.AddCircleMulti

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Fourier coefficients and Parseval on the period-2π two-torus -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace YangMillsGlobal

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-! ### Rescaling the unit circle to the period-(2π) circle -/

/-- Rescaling from the unit circle to the period-(2π) circle. -/
private noncomputable def unitToTwoPi : UnitAddCircle →+ AddCircle (2 * Real.pi) :=
  (AddCircle.equivAddCircle 1 (2 * Real.pi) one_ne_zero (by positivity)).toAddMonoidHom

private theorem unitToTwoPi_coe (r : ℝ) :
    unitToTwoPi (r : UnitAddCircle) = ((r * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) := by
  change AddCircle.equivAddCircle 1 (2 * Real.pi) _ _ (r : AddCircle (1 : ℝ)) = _
  rw [AddCircle.equivAddCircle_apply_mk, inv_one, one_mul]

private theorem continuous_unitToTwoPi : Continuous unitToTwoPi := by
  apply QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp
  have h : (unitToTwoPi ∘ (QuotientAddGroup.mk : ℝ → UnitAddCircle)) =
      fun r : ℝ => ((r * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) :=
    funext unitToTwoPi_coe
  rw [h]
  exact continuous_quotient_mk'.comp (continuous_id.mul continuous_const)

private theorem fourier_unitToTwoPi (n : ℤ) (y : UnitAddCircle) :
    fourier n (unitToTwoPi y) = fourier n y := by
  induction y using QuotientAddGroup.induction_on with
  | _ r =>
    rw [unitToTwoPi_coe, fourier_coe_apply, fourier_coe_apply]
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    congr 1
    push_cast
    field_simp

/-- Unnormalised period-(2π) circle integral = 2π × unit-circle integral (no integrability). -/
private theorem integral_addCircle_twoPi_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : AddCircle (2 * Real.pi) → E) :
    ∫ x, g x = (2 * Real.pi) • ∫ y : UnitAddCircle, g (unitToTwoPi y) := by
  have hc : (2 * Real.pi) ≠ 0 := by positivity
  have hU := UnitAddCircle.intervalIntegral_preimage 0 (fun y => g (unitToTwoPi y))
  rw [AddCircle.volume_eq_smul_haarAddCircle (T := 1), ENNReal.ofReal_one, one_smul] at hU
  rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 g]
  change (∫ a in (0 : ℝ)..(0 + 2 * Real.pi), g (↑a)) =
    (2 * Real.pi) • ∫ y : UnitAddCircle, g (unitToTwoPi y) ∂(AddCircle.haarAddCircle (T := 1))
  rw [← hU]
  simp only [zero_add, unitToTwoPi_coe]
  have hs := intervalIntegral.integral_comp_mul_right
    (fun x : ℝ => g (x : AddCircle (2 * Real.pi))) hc (a := 0) (b := 1)
  simp only [zero_mul, one_mul] at hs
  rw [hs, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-! ### Two-torus transport -/

private noncomputable def torusOfUnit (y : UnitAddTorus (Fin 2)) : Torus2 :=
  fun i => unitToTwoPi (y i)

private theorem continuous_torusOfUnit : Continuous torusOfUnit :=
  continuous_pi fun i => continuous_unitToTwoPi.comp (continuous_apply i)

private theorem integral_torus2_eq_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (G : Torus2 → E) (hG : Continuous G) :
    ∫ x, G x = (2 * Real.pi) ^ 2 • ∫ y : UnitAddTorus (Fin 2), G (torusOfUnit y) := by
  let eT := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => AddCircle (2 * Real.pi))
  let eU := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => UnitAddCircle)
  have hT : MeasurePreserving eT (volume : Measure Torus2) (volume.prod volume) :=
    volume_preserving_piFinTwo _
  have hU : MeasurePreserving eU (volume : Measure (UnitAddTorus (Fin 2)))
      (volume.prod volume) := volume_preserving_piFinTwo _
  let H : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → E := fun p => G ![p.1, p.2]
  have hGH : G = H ∘ eT := funext fun x => by
    simp only [H, Function.comp_apply]; congr 1; funext i; fin_cases i <;> rfl
  have hHi : Integrable H (volume.prod volume) :=
    (hT.integrable_comp_emb eT.measurableEmbedding).mp
      (hGH ▸ hG.integrable_of_hasCompactSupport (.of_compactSpace _))
  let J : UnitAddCircle × UnitAddCircle → E := fun q => H (unitToTwoPi q.1, unitToTwoPi q.2)
  have hJG : (fun y => G (torusOfUnit y)) = J ∘ eU := funext fun y => by
    simp only [J, H, Function.comp_apply]; congr 1; funext i; fin_cases i <;> rfl
  have hJi : Integrable J (volume.prod volume) :=
    (hU.integrable_comp_emb eU.measurableEmbedding).mp
      (hJG ▸ (hG.comp continuous_torusOfUnit).integrable_of_hasCompactSupport
        (.of_compactSpace _))
  calc ∫ x, G x = ∫ p, H p ∂(volume.prod volume) := by
        rw [hGH]; exact hT.integral_comp' H
    _ = ∫ a, ∫ b, H (a, b) := integral_prod H hHi
    _ = ∫ a, (2 * Real.pi) • ∫ s, H (a, unitToTwoPi s) := by
        congr 1; funext a; exact integral_addCircle_twoPi_eq _
    _ = (2 * Real.pi) • ((2 * Real.pi) • ∫ r, ∫ s, J (r, s)) := by
        rw [integral_smul, integral_addCircle_twoPi_eq (fun a => ∫ s, H (a, unitToTwoPi s))]
    _ = (2 * Real.pi) ^ 2 • ∫ q, J q ∂(volume.prod volume) := by
        rw [smul_smul, ← pow_two, integral_prod J hJi]
    _ = _ := by rw [hJG]; exact congrArg _ (hU.integral_comp' J).symm

/-! ### Characters, coefficients, Parseval -/

/-- The complex Fourier character indexed by an integer frequency on the two-torus. -/
@[expose] noncomputable def torusChar (k : Fin 2 → ℤ) (x : Torus2) : ℂ :=
  fourier (k 0) (x 0) * fourier (k 1) (x 1)

/-- Unnormalised Fourier coefficient on the period-(2π) torus. -/
@[expose] noncomputable def torusFourierCoeff (f : Torus2 → ℂ) (k : Fin 2 → ℤ) : ℂ :=
  ∫ x, torusChar (-k) x * f x

theorem continuous_torusChar (k : Fin 2 → ℤ) : Continuous (torusChar k) := by
  have h (i : Fin 2) : Continuous (fun x : Torus2 => fourier (k i) (x i)) :=
    (fourier (k i)).continuous.comp (continuous_apply i)
  exact (h 0).mul (h 1)

private theorem torusChar_torusOfUnit (k : Fin 2 → ℤ) (y : UnitAddTorus (Fin 2)) :
    torusChar k (torusOfUnit y) = UnitAddTorus.mFourier k y := by
  change _ = ∏ i : Fin 2, fourier (k i) (y i)
  rw [Fin.prod_univ_two]
  simp only [torusChar, torusOfUnit, fourier_unitToTwoPi]

private theorem torusFourierCoeff_eq_smul_mFourierCoeff (f : C(Torus2, ℂ)) (k : Fin 2 → ℤ) :
    torusFourierCoeff f k =
      (2 * Real.pi) ^ 2 • UnitAddTorus.mFourierCoeff (fun y => f (torusOfUnit y)) k := by
  have h : Continuous (fun x : Torus2 => torusChar (-k) x * f x) :=
    (continuous_torusChar (-k)).mul f.continuous
  rw [torusFourierCoeff, integral_torus2_eq_unit _ h]
  congr 1
  unfold UnitAddTorus.mFourierCoeff
  simp only [torusChar_torusOfUnit, smul_eq_mul]

/-- Parseval with unnormalised Fourier coefficients and torus volume. -/
theorem hasSum_sq_torusFourierCoeff (f : C(Torus2, ℂ)) :
    HasSum (fun k => ‖torusFourierCoeff f k‖ ^ 2)
      ((2 * Real.pi) ^ 2 * ∫ x, ‖f x‖ ^ 2) := by
  let g : C(UnitAddTorus (Fin 2), ℂ) := f.comp ⟨torusOfUnit, continuous_torusOfUnit⟩
  have hP := UnitAddTorus.hasSum_sq_mFourierCoeff (g.toLp 2 volume ℂ)
  have hcoe := ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ) g
  have hcoef (k : Fin 2 → ℤ) : UnitAddTorus.mFourierCoeff (g.toLp 2 volume ℂ) k =
      UnitAddTorus.mFourierCoeff g k := by
    unfold UnitAddTorus.mFourierCoeff
    exact integral_congr_ae (hcoe.mono fun y hy => by simp only [hy])
  have hnorm : (∫ y, ‖(g.toLp 2 volume ℂ) y‖ ^ 2) = ∫ y, ‖g y‖ ^ 2 :=
    integral_congr_ae (hcoe.mono fun y hy => by simp only [hy])
  simp only [hcoef, hnorm] at hP
  have hf2 : (∫ x, ‖f x‖ ^ 2) = (2 * Real.pi) ^ 2 * ∫ y, ‖g y‖ ^ 2 := by
    rw [integral_torus2_eq_unit (fun x => ‖f x‖ ^ 2) (f.continuous.norm.pow 2), smul_eq_mul]
    rfl
  convert hP.mul_left ((2 * Real.pi) ^ 4) using 1
  · funext k
    have hg : (⇑g : UnitAddTorus (Fin 2) → ℂ) = fun y => f (torusOfUnit y) := rfl
    rw [torusFourierCoeff_eq_smul_mFourierCoeff, norm_smul, mul_pow,
      Real.norm_of_nonneg (by positivity), hg]
    ring
  · rw [hf2]; ring

end YangMillsGlobal

end
