/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.Heat.CovariantGradientLocalization
import YangMillsGlobal.Heat.LocalizedRayTransport
import YangMillsGlobal.YMFlow.FlatHeat.Fourier
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

/-! # Gaussian heat-kernel bounds for the parametrix convolution -/

public section

open Filter MeasureTheory Set

namespace YangMillsGlobal

private local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private theorem gaussian_le_circleHeatKernel {t : ℝ} (ht : 0 < t) (z : ℝ) :
    (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(z ^ 2) / (4 * t)) ≤
      circleHeatKernel t (z : AddCircle (2 * Real.pi)) := by
  let g (n : ℤ) := Real.exp (-((z + (n : ℝ) * (2 * Real.pi)) ^ 2) / (4 * t))
  have hsum : Summable g := by
    by_contra hn
    have hp := circleHeatKernel_pos t ht (z : AddCircle (2 * Real.pi))
    rw [circleHeatKernel_coe t z ht] at hp
    change 0 < (Real.sqrt (4 * Real.pi * t))⁻¹ * (∑' n, g n) at hp
    rw [tsum_eq_zero_of_not_summable hn, mul_zero] at hp
    exact lt_irrefl _ hp
  rw [circleHeatKernel_coe t z ht]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ = g 0 := by simp [g]
    _ ≤ ∑' n, g n := hsum.le_tsum 0 (fun _ _ => Real.exp_nonneg _)

/-- Keeping the closest lattice term in each coordinate gives a Gaussian
lower bound in the intrinsic product torus distance for every positive lag. -/
theorem gaussian_le_torusHeatKernel {t : ℝ} (ht : 0 < t) (x : Torus2) :
    (4 * Real.pi * t)⁻¹ * Real.exp (-(‖x‖ ^ 2) / (2 * t)) ≤ torusHeatKernel t x := by
  let δ := centredCellLift (0 : Fin 2 → ℝ) x
  let a := (Real.sqrt (4 * Real.pi * t))⁻¹
  have hzero : torusProj (0 : Fin 2 → ℝ) = 0 := rfl
  have hnorm : ‖δ‖ = ‖x‖ := by
    simpa only [δ, hzero, sub_zero] using norm_centredCellLift_sub (0 : Fin 2 → ℝ) x
  have hsq (j : Fin 2) : δ j ^ 2 ≤ ‖x‖ ^ 2 := by
    have hj := norm_le_pi_norm δ j
    rw [hnorm, Real.norm_eq_abs] at hj
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hj 2
  have harg (j : Fin 2) : -(‖x‖ ^ 2) / (4 * t) ≤ -(δ j ^ 2) / (4 * t) :=
    div_le_div_of_nonneg_right (neg_le_neg (hsq j)) (by positivity)
  have hargSum : -(‖x‖ ^ 2) / (2 * t) ≤ -(δ 0 ^ 2) / (4 * t) + -(δ 1 ^ 2) / (4 * t) := by
    rw [show -(‖x‖ ^ 2) / (2 * t) = -(‖x‖ ^ 2) / (4 * t) + -(‖x‖ ^ 2) / (4 * t) by ring]
    exact add_le_add (harg 0) (harg 1)
  have ha : a * a = (4 * Real.pi * t)⁻¹ := by
    dsimp only [a]
    rw [← pow_two, inv_pow, Real.sq_sqrt (by positivity)]
  have hk (j : Fin 2) : a * Real.exp (-(δ j ^ 2) / (4 * t)) ≤ circleHeatKernel t (x j) := by
    have hj := congrFun (torusProj_centredCellLift (0 : Fin 2 → ℝ) x) j
    change (δ j : AddCircle (2 * Real.pi)) = x j at hj
    rw [← hj]
    exact gaussian_le_circleHeatKernel ht (δ j)
  calc
    _ ≤ (4 * Real.pi * t)⁻¹ * Real.exp (-(δ 0 ^ 2) / (4 * t) + -(δ 1 ^ 2) / (4 * t)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hargSum) (by positivity)
    _ = (a * Real.exp (-(δ 0 ^ 2) / (4 * t))) * (a * Real.exp (-(δ 1 ^ 2) / (4 * t))) := by
      rw [← ha, Real.exp_add]
      ring
    _ ≤ circleHeatKernel t (x 0) * circleHeatKernel t (x 1) :=
      mul_le_mul (hk 0) (hk 1) (by positivity) (circleHeatKernel_pos t ht _).le
    _ = _ := by rw [torusHeatKernel, Fin.prod_univ_two]

/-- A broadened flat kernel absorbs the quadratic displacement weight on
every lag at most one, uniformly in the torus displacement. -/
theorem exists_torusHeatKernel_mul_displacement_weight_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ z : Torus2,
      torusHeatKernel t z * (1 + ‖z‖ / Real.sqrt t) ^ 2 ≤
        C * torusHeatKernel (8 * t) z := by
  obtain ⟨C, hC, hK⟩ := Proofs.exists_torusHeatKernel_le_gaussian_of_le_one
  refine ⟨C * 32 * (32 * Real.pi), by positivity, ?_⟩
  intro t ht ht₁ z
  let u := ‖z‖ / Real.sqrt t
  let v := u ^ 2 / 16
  have hv : v = ‖z‖ ^ 2 / (16 * t) := by
    dsimp only [v, u]
    rw [div_pow, Real.sq_sqrt ht.le]
    ring
  have hweight : (1 + u) ^ 2 ≤ 32 * Real.exp v := by
    have h := Real.add_one_le_exp v
    dsimp only [v] at h
    nlinarith only [h, sq_nonneg (u - 1)]
  have hexp : -‖z‖ ^ 2 / (8 * t) = -2 * v := by rw [hv]; ring
  have hlower := gaussian_le_torusHeatKernel (show 0 < 8 * t by positivity) z
  rw [show -(‖z‖ ^ 2) / (2 * (8 * t)) = -v by rw [hv]; ring] at hlower
  calc
    _ ≤ (C * Real.exp (-2 * v) / t) * (32 * Real.exp v) := by
      have h := hK ht ht₁ z
      rw [hexp] at h
      exact mul_le_mul h hweight (by positivity) (by positivity)
    _ = C * 32 / t * (Real.exp (-2 * v) * Real.exp v) := by ring
    _ = C * 32 * (32 * Real.pi) * ((4 * Real.pi * (8 * t))⁻¹ * Real.exp (-v)) := by
      rw [← Real.exp_add, show -2 * v + v = -v by ring]
      field_simp [ht.ne', Real.pi_ne_zero]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlower (by positivity)

/-- The broadened kernel has a Gaussian upper bound on the physical
horizon at most one. For broadened lags above one, its mass-one semigroup
gives a uniform bound on the compact torus. -/
theorem exists_torusHeatKernel_eight_mul_le_gaussian :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 0 < T → T ≤ 1 → ∀ z : Torus2,
      torusHeatKernel (8 * T) z ≤ C * Real.exp (-‖z‖ ^ 2 / (64 * T)) / T := by
  obtain ⟨C, hC, hK⟩ := Proofs.exists_torusHeatKernel_le_gaussian_of_le_one
  let A := 2 * C * Real.exp (Real.pi ^ 2 / 8)
  refine ⟨A, by dsimp only [A]; positivity, ?_⟩
  intro T hT hT₁ z
  have hC_A : C ≤ A := by
    have hExp : 1 ≤ Real.exp (Real.pi ^ 2 / 8) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.2 (by positivity)
    exact (show C ≤ 2 * C by linarith).trans
      (le_mul_of_one_le_right (by positivity) hExp)
  by_cases hSmall : 8 * T ≤ 1
  · have hb := hK (show 0 < 8 * T by positivity) hSmall z
    rw [show 8 * (8 * T) = 64 * T by ring] at hb
    refine hb.trans ?_
    calc
      _ ≤ (C * Real.exp (-‖z‖ ^ 2 / (64 * T))) / T :=
        div_le_div_of_nonneg_left (by positivity) hT (by linarith)
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC_A (Real.exp_nonneg _)) hT.le
  · let r := 8 * T - 1 / 2
    have hr : 0 < r := by dsimp only [r]; linarith [lt_of_not_ge hSmall]
    have hBound (w : Torus2) : torusHeatKernel (1 / 2) w ≤ 2 * C := by
      refine (hK (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) w).trans ?_
      have he : Real.exp (-‖w‖ ^ 2 / (8 * (1 / 2))) ≤ 1 := by
        calc
          _ ≤ Real.exp 0 := Real.exp_le_exp.2
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg ‖w‖)) (by norm_num))
          _ = _ := Real.exp_zero
      calc
        _ ≤ (C * 1) / (1 / 2) := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left he hC.le) (by norm_num)
        _ = _ := by ring
    have hSup : torusHeatKernel (8 * T) z ≤ 2 * C := by
      rw [show 8 * T = r + 1 / 2 by dsimp only [r]; ring,
        ← integral_torusHeatKernel_mul_sub hr (by norm_num : (0 : ℝ) < 1 / 2)]
      have hLeft : Continuous fun w => torusHeatKernel r w * torusHeatKernel (1 / 2) (z - w) :=
        (continuous_torusHeatKernel hr).mul
          ((continuous_torusHeatKernel (by norm_num : (0 : ℝ) < 1 / 2)).comp
            (continuous_const.sub continuous_id))
      have hRight : Continuous fun w => torusHeatKernel r w * (2 * C) :=
        (continuous_torusHeatKernel hr).mul continuous_const
      calc
        _ ≤ ∫ w : Torus2, torusHeatKernel r w * (2 * C) :=
          integral_mono
            (hLeft.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (hRight.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (fun w => mul_le_mul_of_nonneg_left (hBound _) (torusHeatKernel_pos hr w).le)
        _ = _ := by rw [integral_mul_const, integral_torusHeatKernel hr, one_mul]
    have hz : ‖z‖ ≤ Real.pi := (pi_norm_le_iff_of_nonneg Real.pi_pos.le).2 fun j => by
      have h := AddCircle.norm_le_half_period (p := 2 * Real.pi) (x := z j) (by positivity)
      rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h
      linarith
    have hratio : ‖z‖ ^ 2 / (64 * T) ≤ Real.pi ^ 2 / 8 := by
      calc
        _ ≤ Real.pi ^ 2 / (64 * T) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 2) (by positivity)
        _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
          (by linarith [lt_of_not_ge hSmall])
    have he : 1 ≤ Real.exp (Real.pi ^ 2 / 8) * Real.exp (-‖z‖ ^ 2 / (64 * T)) := by
      rw [← Real.exp_add, neg_div, ← sub_eq_add_neg]
      exact Real.exp_zero.ge.trans (Real.exp_le_exp.2 (sub_nonneg.2 hratio))
    refine hSup.trans ((le_div_iff₀ hT).2 ?_)
    calc
      2 * C * T ≤ 2 * C * 1 := mul_le_mul_of_nonneg_left hT₁ (by positivity)
      _ ≤ 2 * C * (Real.exp (Real.pi ^ 2 / 8) * Real.exp (-‖z‖ ^ 2 / (64 * T))) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by dsimp only [A]; ring

private theorem integral_torusHeatKernel_sub_mul_sub {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (x y : Torus2) :
    (∫ z, torusHeatKernel s (x - z) * torusHeatKernel t (z - y)) =
      torusHeatKernel (s + t) (x - y) := by
  rw [← integral_add_right_eq_self
    (fun z : Torus2 => torusHeatKernel s (x - z) * torusHeatKernel t (z - y)) y]
  calc
    _ = ∫ z, torusHeatKernel t z * torusHeatKernel s (x - y - z) := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [show x - (z + y) = x - y - z by abel, add_sub_cancel_right, mul_comm]
    _ = _ := by rw [integral_torusHeatKernel_mul_sub ht hs, add_comm t s]

/-- The spatial convolutions with the two weights in TeX L5243–5248
are Gaussian in the target displacement, with the linear weight costing
one inverse square root of the inner lag. -/
theorem exists_parametrix_spatial_convolution_weights_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {T t : ℝ}, 0 < T → T ≤ 1 → 0 < t → t < T →
      ∀ (x y : Torus2),
        let M := C * Real.exp (-‖x - y‖ ^ 2 / (64 * T)) / T
        let F := fun z : Torus2 => torusHeatKernel (T - t) (x - z) * torusHeatKernel t (z - y)
        (∫ z, F z * (1 + ‖z - y‖ / Real.sqrt t) ^ 2) ≤ M ∧
        (∫ z, F z * (‖z - y‖ / t)) ≤ M / Real.sqrt t := by
  obtain ⟨A, hA, hWeight⟩ := exists_torusHeatKernel_mul_displacement_weight_le
  obtain ⟨C, hC, hBroad⟩ := exists_torusHeatKernel_eight_mul_le_gaussian
  refine ⟨A ^ 2 * C, by positivity, ?_⟩
  intro T t hT hT₁ ht htT x y M F
  let s := T - t
  let W (z : Torus2) := (1 + ‖z - y‖ / Real.sqrt t) ^ 2
  let G (z : Torus2) := A ^ 2 *
    (torusHeatKernel (8 * s) (x - z) * torusHeatKernel (8 * t) (z - y))
  have hs : 0 < s := sub_pos.2 htT
  have hs₁ : s ≤ 1 := by dsimp only [s]; linarith
  have ht₁ : t ≤ 1 := htT.le.trans hT₁
  have hF₀ (z : Torus2) : 0 ≤ F z :=
    mul_nonneg (torusHeatKernel_pos hs _).le (torusHeatKernel_pos ht _).le
  have hF : Continuous F :=
    ((continuous_torusHeatKernel hs).comp (continuous_const.sub continuous_id)).mul
      ((continuous_torusHeatKernel ht).comp (continuous_id.sub continuous_const))
  have hW : Continuous W :=
    (continuous_const.add ((continuous_id.sub continuous_const).norm.div_const _)).pow 2
  have hG : Continuous G := continuous_const.mul
    (((continuous_torusHeatKernel (show 0 < 8 * s by positivity)).comp
      (continuous_const.sub continuous_id)).mul
      ((continuous_torusHeatKernel (show 0 < 8 * t by positivity)).comp
        (continuous_id.sub continuous_const)))
  have hbound (z : Torus2) : F z * W z ≤ G z := by
    have hOuter : torusHeatKernel s (x - z) ≤ A * torusHeatKernel (8 * s) (x - z) := by
      have hOne : 1 ≤ (1 + ‖x - z‖ / Real.sqrt s) ^ 2 := by
        have hSD : 0 ≤ ‖x - z‖ / Real.sqrt s := by positivity
        nlinarith only [hSD, sq_nonneg (‖x - z‖ / Real.sqrt s)]
      exact (le_mul_of_one_le_right (torusHeatKernel_pos hs _).le hOne).trans
        (hWeight hs hs₁ (x - z))
    calc
      _ = torusHeatKernel s (x - z) * (torusHeatKernel t (z - y) * W z) := by
        dsimp only [F, s]
        rw [mul_assoc]
      _ ≤ (A * torusHeatKernel (8 * s) (x - z)) * (A * torusHeatKernel (8 * t) (z - y)) :=
        mul_le_mul hOuter (hWeight ht ht₁ (z - y))
          (mul_nonneg (torusHeatKernel_pos ht _).le (sq_nonneg _))
          (mul_nonneg hA.le (torusHeatKernel_pos (by positivity) _).le)
      _ = G z := by dsimp only [G]; ring
  have hWeighted : (∫ z, F z * W z) ≤ M := by
    calc
      _ ≤ ∫ z, G z :=
        integral_mono
          ((hF.mul hW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hbound
      _ = A ^ 2 * torusHeatKernel (8 * T) (x - y) := by
        dsimp only [G]
        rw [integral_const_mul,
          integral_torusHeatKernel_sub_mul_sub (by positivity) (by positivity),
          show 8 * s + 8 * t = 8 * T by dsimp only [s]; ring]
      _ ≤ M := by
        have h := mul_le_mul_of_nonneg_left (hBroad hT hT₁ (x - y)) (sq_nonneg A)
        dsimp only [M]
        simpa only [mul_div_assoc, mul_assoc] using h
  refine ⟨hWeighted, ?_⟩
  have hLin (z : Torus2) : ‖z - y‖ / t ≤ W z / Real.sqrt t := by
    have hu : 0 ≤ ‖z - y‖ / Real.sqrt t := by positivity
    have hNat : ‖z - y‖ / Real.sqrt t ≤ W z := by
      dsimp only [W]
      nlinarith only [hu, sq_nonneg (‖z - y‖ / Real.sqrt t)]
    rw [show ‖z - y‖ / t = (‖z - y‖ / Real.sqrt t) / Real.sqrt t by
      rw [div_div, ← pow_two, Real.sq_sqrt ht.le]]
    exact div_le_div_of_nonneg_right hNat (Real.sqrt_nonneg _)
  have hLinCont : Continuous (fun z : Torus2 => F z * (‖z - y‖ / t)) :=
    hF.mul ((continuous_id.sub continuous_const).norm.div_const _)
  have hQuadCont : Continuous (fun z : Torus2 => (F z * W z) / Real.sqrt t) :=
    (hF.mul hW).div_const _
  calc
    _ ≤ ∫ z, (F z * W z) / Real.sqrt t := integral_mono
      (hLinCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hQuadCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun z => by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (hLin z) (hF₀ z))
    _ = (∫ z, F z * W z) / Real.sqrt t := by rw [integral_div]
    _ ≤ _ := div_le_div_of_nonneg_right hWeighted (Real.sqrt_nonneg _)

private theorem continuousOn_torusHeatKernel_positiveLag :
    ContinuousOn (fun q : ℝ × Torus2 => torusHeatKernel q.1 q.2) (Ioi (0 : ℝ) ×ˢ univ) := by
  let π : ℝ × (Fin 2 → ℝ) → ℝ × Torus2 := Prod.map id torusProj
  have hπ : IsOpenQuotientMap π := IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
  rw [continuousOn_iff_continuous_domRestrict]
  apply (hπ.restrictPreimage (Ioi (0 : ℝ) ×ˢ univ)).continuous_comp_iff.mp
  exact continuousOn_iff_continuous_domRestrict.mp contDiffOn_torusHeatKernel_lift.continuousOn

private theorem integral_parametrix_prod_le_of_row_le {T : ℝ}
    {F : ℝ × Torus2 → ℝ} {g : ℝ → ℝ}
    (hF : ContinuousOn F (Ioo (0 : ℝ) T ×ˢ univ))
    (hg : IntegrableOn g (Ioo 0 T) volume)
    (h₀ : ∀ t ∈ Ioo (0 : ℝ) T, ∀ z, 0 ≤ F (t, z))
    (hRow : ∀ t ∈ Ioo (0 : ℝ) T, (∫ z, F (t, z)) ≤ g t) :
    let μ := ((volume : Measure ℝ).restrict (Ioo 0 T)).prod (volume : Measure Torus2)
    Integrable F μ ∧ (∫ p, F p ∂μ) ≤ ∫ t in Ioo 0 T, g t := by
  intro μ
  let ν := (volume : Measure ℝ).restrict (Ioo 0 T)
  have hm : AEStronglyMeasurable F μ := by
    dsimp only [μ]
    rw [← Measure.restrict_univ (μ := (volume : Measure Torus2)), Measure.prod_restrict]
    exact hF.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
  have ht : ∀ᵐ t ∂ν, t ∈ Ioo (0 : ℝ) T := ae_restrict_mem measurableSet_Ioo
  have hSlice (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) : Integrable (fun z => F (t, z)) := by
    have h : Continuous (fun z => F (t, z)) :=
      hF.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨ht, mem_univ _⟩)
    exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hTime : Integrable (fun t => ∫ z, F (t, z)) ν := hg.mono_nonneg
    hm.integral_prod_right' (ht.mono fun t ht => integral_nonneg (h₀ t ht))
    (ht.mono hRow)
  have hNorm : (fun t => ∫ z, F (t, z)) =ᵐ[ν] fun t => ∫ z, ‖F (t, z)‖ :=
    ht.mono fun t ht => integral_congr_ae (Eventually.of_forall fun z =>
      (Real.norm_of_nonneg (h₀ t ht z)).symm)
  have hInt : Integrable F μ :=
    (integrable_prod_iff hm).2 ⟨ht.mono hSlice, hTime.congr hNorm⟩
  refine ⟨hInt, ?_⟩
  rw [integral_prod _ hInt]
  exact integral_mono_ae hTime hg (ht.mono hRow)

private theorem integral_div_sqrt_on_Ioo {T : ℝ} (hT : 0 < T) (M : ℝ) :
    IntegrableOn (fun t : ℝ => M / Real.sqrt t) (Ioo 0 T) volume ∧
      (∫ t in Ioo (0 : ℝ) T, M / Real.sqrt t) = M * (2 * Real.sqrt T) := by
  have hTime : IntervalIntegrable (fun t : ℝ => M / Real.sqrt t) volume 0 T := by
    apply ((intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ))
      (a := 0) (b := T) (by norm_num)).const_mul M).congr
    intro t ht
    rw [uIoc_of_le hT.le] at ht
    dsimp only
    simp only [Real.rpow_neg ht.1.le, Real.sqrt_eq_rpow, div_eq_mul_inv]
  refine ⟨hTime.1.mono_set Ioo_subset_Ioc_self, ?_⟩
  calc
    _ = ∫ t in (0 : ℝ)..T, M / Real.sqrt t := by
      rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    _ = ∫ t in (0 : ℝ)..T, M * t ^ (-(1 / 2 : ℝ)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hT.le] at ht
      dsimp only
      simp only [Real.rpow_neg ht.1, Real.sqrt_eq_rpow, div_eq_mul_inv]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
        show (-(1 / 2 : ℝ)) + 1 = 1 / 2 by norm_num,
        Real.zero_rpow (by norm_num), sub_zero, Real.sqrt_eq_rpow]
      ring

/-- The kernel with inverse square-root singularities at both endpoints is
integrable, with mass at most four. -/
theorem integrableOn_inv_sqrt_mul_inv_sqrt_and_integral_le {T : ℝ} (hT : 0 < T) :
    let f : ℝ → ℝ := fun r => 1 / (Real.sqrt r * Real.sqrt (T - r))
    IntegrableOn f (Ioo 0 T) volume ∧ (∫ r in Ioo 0 T, f r) ≤ 4 := by
  intro f
  have hh : 0 < T / 2 := by positivity
  have hsh : 0 < Real.sqrt (T / 2) := Real.sqrt_pos.2 hh
  have hmeas : Measurable f :=
    measurable_const.div (Real.continuous_sqrt.measurable.mul
      (Real.continuous_sqrt.measurable.comp (measurable_const.sub measurable_id)))
  have hfnn : ∀ r, 0 ≤ f r := fun r =>
    div_nonneg zero_le_one (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hsymm : ∀ x, f (T - x) = f x := by
    intro x
    simp only [f, sub_sub_cancel]
    rw [mul_comm]
  obtain ⟨hMint, hMeq⟩ := integral_div_sqrt_on_Ioo hh (1 / Real.sqrt (T / 2))
  have hbound : ∀ r ∈ Ioo (0 : ℝ) (T / 2),
      f r ≤ (1 / Real.sqrt (T / 2)) / Real.sqrt r := by
    intro r hr
    have hr0 : 0 < Real.sqrt r := Real.sqrt_pos.2 hr.1
    have hle : Real.sqrt (T / 2) ≤ Real.sqrt (T - r) :=
      Real.sqrt_le_sqrt (by linarith [hr.2])
    rw [div_div]
    simp only [f]
    apply one_div_le_one_div_of_le (mul_pos hsh hr0)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hle hr0.le
  have hLint : IntegrableOn f (Ioo 0 (T / 2)) volume :=
    hMint.mono' hmeas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo (fun r hr => by
        rw [Real.norm_of_nonneg (hfnn r)]
        exact hbound r hr))
  have hLI : IntervalIntegrable f volume 0 (T / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hh.le).2 hLint
  have hLval : (∫ r in (0 : ℝ)..(T / 2), f r) ≤ 2 := by
    rw [intervalIntegral.integral_of_le hh.le, integral_Ioc_eq_integral_Ioo]
    calc _ ≤ ∫ r in Ioo (0 : ℝ) (T / 2), (1 / Real.sqrt (T / 2)) / Real.sqrt r :=
          setIntegral_mono_on hLint hMint measurableSet_Ioo hbound
      _ = 2 := by
          rw [hMeq]
          field_simp
  have hRI : IntervalIntegrable f volume (T / 2) T := by
    have h1 := (hLI.comp_sub_left T).symm
    have e : (fun x => f (T - x)) = f := funext hsymm
    rw [e, sub_zero, show T - T / 2 = T / 2 by ring] at h1
    exact h1
  have hEq : (∫ x in (T / 2)..T, f x) = ∫ x in (0 : ℝ)..(T / 2), f x := by
    have h2 := intervalIntegral.integral_comp_sub_left (a := 0) (b := T / 2) f T
    simp only [hsymm, sub_zero, show T - T / 2 = T / 2 by ring] at h2
    exact h2.symm
  have hTI : IntervalIntegrable f volume 0 T := hLI.trans hRI
  refine ⟨?_, ?_⟩
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1 hTI).mono_set
      Ioo_subset_Ioc_self
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le,
      ← intervalIntegral.integral_add_adjacent_intervals hLI hRI, hEq]
    linarith

private theorem continuousOn_parametrix_kernel_product (T : ℝ) (x y : Torus2) :
    ContinuousOn (fun p : ℝ × Torus2 =>
      torusHeatKernel (T - p.1) (x - p.2) * torusHeatKernel p.1 (p.2 - y))
      (Ioo (0 : ℝ) T ×ˢ univ) := by
  let J := Ioo (0 : ℝ) T ×ˢ (univ : Set Torus2)
  let K := fun p : ℝ × Torus2 => torusHeatKernel p.1 p.2
  let U : Set (ℝ × Torus2) := Ioi (0 : ℝ) ×ˢ univ
  let outer : ℝ × Torus2 → ℝ × Torus2 := fun p => (T - p.1, x - p.2)
  let inner : ℝ × Torus2 → ℝ × Torus2 := fun p => (p.1, p.2 - y)
  have hK : ContinuousOn K U := continuousOn_torusHeatKernel_positiveLag
  have hOuter : Continuous outer := (continuous_const.sub continuous_fst).prodMk
    (continuous_const.sub continuous_snd)
  have hInner : Continuous inner := continuous_fst.prodMk (continuous_snd.sub continuous_const)
  have ho : MapsTo outer J U := fun _ hp => ⟨sub_pos.2 hp.1.2, mem_univ _⟩
  have hi : MapsTo inner J U := fun _ hp => ⟨hp.1.1, mem_univ _⟩
  exact (hK.comp hOuter.continuousOn ho).mul (hK.comp hInner.continuousOn hi)

private theorem continuousOn_parametrix_convolution_weights (T : ℝ) (x y : Torus2) :
    let J := Ioo (0 : ℝ) T ×ˢ (univ : Set Torus2)
    let F := fun p : ℝ × Torus2 =>
      torusHeatKernel (T - p.1) (x - p.2) * torusHeatKernel p.1 (p.2 - y)
    ContinuousOn (fun p => F p * (1 + ‖p.2 - y‖ / Real.sqrt p.1) ^ 2) J ∧
      ContinuousOn (fun p => F p * (‖p.2 - y‖ / p.1)) J := by
  intro J F
  have hF : ContinuousOn F J := continuousOn_parametrix_kernel_product T x y
  have hD : Continuous (fun p : ℝ × Torus2 => ‖p.2 - y‖) :=
    (continuous_snd.sub continuous_const).norm
  have hS : Continuous (fun p : ℝ × Torus2 => Real.sqrt p.1) :=
    Real.continuous_sqrt.comp continuous_fst
  have hRatio : ContinuousOn (fun p : ℝ × Torus2 => ‖p.2 - y‖ / Real.sqrt p.1) J :=
    hD.continuousOn.div hS.continuousOn (fun _ hp => (Real.sqrt_pos.2 hp.1.1).ne')
  have hLin : ContinuousOn (fun p : ℝ × Torus2 => ‖p.2 - y‖ / p.1) J :=
    hD.continuousOn.div continuous_fst.continuousOn (fun _ hp => hp.1.1.ne')
  have hQuad : ContinuousOn (fun p : ℝ × Torus2 => (1 + ‖p.2 - y‖ / Real.sqrt p.1) ^ 2) J :=
    (continuousOn_const.add hRatio).pow 2
  exact ⟨hF.mul hQuad, hF.mul hLin⟩

/-- The two flat kernel space-time convolutions in TeX L5243–5248 are
absolutely integrable and have the stated Gaussian decay. The quadratic
weight gains the length of the time interval, and the linear weight
gains its square root. -/
theorem exists_parametrix_timeSpace_convolution_weights_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 0 < T → T ≤ 1 → ∀ (x y : Torus2),
      let μ := ((volume : Measure ℝ).restrict (Ioo 0 T)).prod (volume : Measure Torus2)
      let F := fun p : ℝ × Torus2 =>
        torusHeatKernel (T - p.1) (x - p.2) * torusHeatKernel p.1 (p.2 - y)
      let Q := fun p : ℝ × Torus2 => F p * (1 + ‖p.2 - y‖ / Real.sqrt p.1) ^ 2
      let L := fun p : ℝ × Torus2 => F p * (‖p.2 - y‖ / p.1)
      Integrable Q μ ∧ Integrable L μ ∧
        (∫ p, Q p ∂μ) ≤ C * Real.exp (-‖x - y‖ ^ 2 / (64 * T)) ∧
        (∫ p, L p ∂μ) ≤ C * Real.sqrt T * Real.exp (-‖x - y‖ ^ 2 / (64 * T)) / T := by
  obtain ⟨C, hC, hSpace⟩ := exists_parametrix_spatial_convolution_weights_le
  refine ⟨2 * C, by positivity, ?_⟩
  intro T hT hT₁ x y μ F Q L
  let M := C * Real.exp (-‖x - y‖ ^ 2 / (64 * T)) / T
  obtain ⟨hQ, hL⟩ := continuousOn_parametrix_convolution_weights T x y
  have hF₀ (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) (z : Torus2) : 0 ≤ F (t, z) :=
    mul_nonneg (torusHeatKernel_pos (sub_pos.2 ht.2) _).le (torusHeatKernel_pos ht.1 _).le
  have hConst : IntegrableOn (fun _ : ℝ => M) (Ioo (0 : ℝ) T) volume :=
    integrableOn_const (by simp [Real.volume_Ioo])
  obtain ⟨hTime, hTimeEq⟩ := integral_div_sqrt_on_Ioo hT M
  obtain ⟨hQInt, hQBd⟩ := integral_parametrix_prod_le_of_row_le (F := Q) hQ hConst
    (fun t ht z => mul_nonneg (hF₀ t ht z) (sq_nonneg _))
    (fun _ ht => (hSpace hT hT₁ ht.1 ht.2 x y).1)
  obtain ⟨hLInt, hLBd⟩ := integral_parametrix_prod_le_of_row_le (F := L) hL hTime
    (fun t ht z => mul_nonneg (hF₀ t ht z) (div_nonneg (norm_nonneg _) ht.1.le))
    (fun _ ht => (hSpace hT hT₁ ht.1 ht.2 x y).2)
  refine ⟨hQInt, hLInt, hQBd.trans ?_, hLBd.trans ?_⟩
  · calc
      _ = T * M := by simp [Real.volume_real_Ioo_of_le hT.le, smul_eq_mul]
      _ = C * Real.exp (-‖x - y‖ ^ 2 / (64 * T)) := by
        dsimp only [M]
        field_simp [hT.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
  · rw [hTimeEq]
    dsimp only [M]
    apply le_of_eq
    ring

private theorem continuousOn_parametrix_outer_kernel (T : ℝ) (x : Torus2) :
    ContinuousOn (fun p : ℝ × Torus2 => torusHeatKernel (T - p.1) (x - p.2))
      (Ioo (0 : ℝ) T ×ˢ univ) := by
  let J := Ioo (0 : ℝ) T ×ˢ (univ : Set Torus2)
  let K := fun p : ℝ × Torus2 => torusHeatKernel p.1 p.2
  let U : Set (ℝ × Torus2) := Ioi (0 : ℝ) ×ˢ univ
  let outer : ℝ × Torus2 → ℝ × Torus2 := fun p => (T - p.1, x - p.2)
  have hK : ContinuousOn K U := continuousOn_torusHeatKernel_positiveLag
  have hOuter : Continuous outer := (continuous_const.sub continuous_fst).prodMk
    (continuous_const.sub continuous_snd)
  have ho : MapsTo outer J U := fun _ hp => ⟨sub_pos.2 hp.1.2, mem_univ _⟩
  exact hK.comp hOuter.continuousOn ho

private theorem continuousOn_parametrix_separated_weight (k : ℕ) (T : ℝ) (y : Torus2) :
    ContinuousOn (fun p : ℝ × Torus2 =>
      p.1 ^ k * Real.exp (-‖p.2 - y‖ ^ 2 / (16 * p.1))) (Ioo (0 : ℝ) T ×ˢ univ) := by
  have hD : Continuous (fun p : ℝ × Torus2 => ‖p.2 - y‖ ^ 2) :=
    ((continuous_snd.sub continuous_const).norm).pow 2
  have hDiv : ContinuousOn (fun p : ℝ × Torus2 => -‖p.2 - y‖ ^ 2 / (16 * p.1))
      (Ioo (0 : ℝ) T ×ˢ univ) :=
    hD.neg.continuousOn.div (continuous_const.mul continuous_fst).continuousOn
      (fun _ hp => (mul_pos (by norm_num) hp.1.1).ne')
  exact (continuous_fst.pow k).continuousOn.mul (Real.continuous_exp.comp_continuousOn hDiv)

/-- Row bound: one spatial slice of the separated Gaussian-weighted convolution. -/
private theorem exists_parametrix_separated_row_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T t : ℝ}, 0 < T → T ≤ 1 → 0 < t → t < T → ∀ (x y : Torus2),
      (∫ z, torusHeatKernel (T - t) (x - z) *
          (t ^ k * Real.exp (-‖z - y‖ ^ 2 / (16 * t)))) ≤
        C * T ^ k * Real.exp (-‖x - y‖ ^ 2 / (64 * T)) := by
  obtain ⟨A, hA, hWeight⟩ := exists_torusHeatKernel_mul_displacement_weight_le
  obtain ⟨B, hB, hBroad⟩ := exists_torusHeatKernel_eight_mul_le_gaussian
  refine ⟨32 * Real.pi * A * B, by positivity, ?_⟩
  intro T t hT hT₁ ht htT x y
  let s := T - t
  let E := Real.exp (-‖x - y‖ ^ 2 / (64 * T))
  let F := fun z : Torus2 =>
    torusHeatKernel s (x - z) * (t ^ k * Real.exp (-‖z - y‖ ^ 2 / (16 * t)))
  let G := fun z : Torus2 => (32 * Real.pi * A * T ^ (k + 1)) *
    (torusHeatKernel (8 * s) (x - z) * torusHeatKernel (8 * t) (z - y))
  have hs : 0 < s := sub_pos.2 htT
  have hs₁ : s ≤ 1 := by dsimp only [s]; linarith
  have hF : Continuous F :=
    ((continuous_torusHeatKernel hs).comp (continuous_const.sub continuous_id)).mul
      (continuous_const.mul (Real.continuous_exp.comp
        (((continuous_id.sub continuous_const).norm.pow 2).neg.div_const _)))
  have hG : Continuous G := continuous_const.mul
    (((continuous_torusHeatKernel (show 0 < 8 * s by positivity)).comp
      (continuous_const.sub continuous_id)).mul
      ((continuous_torusHeatKernel (show 0 < 8 * t by positivity)).comp
        (continuous_id.sub continuous_const)))
  have hOuter (z : Torus2) : torusHeatKernel s (x - z) ≤ A * torusHeatKernel (8 * s) (x - z) := by
    have hOne : 1 ≤ (1 + ‖x - z‖ / Real.sqrt s) ^ 2 := by
      have hSD : 0 ≤ ‖x - z‖ / Real.sqrt s := by positivity
      nlinarith only [hSD, sq_nonneg (‖x - z‖ / Real.sqrt s)]
    exact (le_mul_of_one_le_right (torusHeatKernel_pos hs _).le hOne).trans
      (hWeight hs hs₁ (x - z))
  have hGauss (z : Torus2) :
      Real.exp (-‖z - y‖ ^ 2 / (16 * t)) ≤ 32 * Real.pi * t * torusHeatKernel (8 * t) (z - y) := by
    have h := gaussian_le_torusHeatKernel (show 0 < 8 * t by positivity) (z - y)
    rw [show -(‖z - y‖ ^ 2) / (2 * (8 * t)) = -‖z - y‖ ^ 2 / (16 * t) by ring,
      inv_mul_le_iff₀ (by positivity)] at h
    calc
      _ ≤ _ := h
      _ = _ := by ring
  have hpow : t ^ (k + 1) ≤ T ^ (k + 1) := pow_le_pow_left₀ ht.le htT.le _
  have hbound (z : Torus2) : F z ≤ G z := by
    have hK8s := torusHeatKernel_pos (show 0 < 8 * s by positivity) (x - z)
    have hK8t := torusHeatKernel_pos (show 0 < 8 * t by positivity) (z - y)
    calc
      F z ≤ (A * torusHeatKernel (8 * s) (x - z)) *
          (t ^ k * (32 * Real.pi * t * torusHeatKernel (8 * t) (z - y))) :=
        mul_le_mul (hOuter z) (mul_le_mul_of_nonneg_left (hGauss z) (by positivity))
          (by positivity) (mul_nonneg hA.le hK8s.le)
      _ = (32 * Real.pi * A * t ^ (k + 1)) *
          (torusHeatKernel (8 * s) (x - z) * torusHeatKernel (8 * t) (z - y)) := by ring
      _ ≤ G z := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (by positivity)) (mul_nonneg hK8s.le hK8t.le)
  calc
    (∫ z, F z) ≤ ∫ z, G z :=
      integral_mono (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hbound
    _ = (32 * Real.pi * A * T ^ (k + 1)) * torusHeatKernel (8 * T) (x - y) := by
      dsimp only [G]
      rw [integral_const_mul, integral_torusHeatKernel_sub_mul_sub (by positivity)
        (by positivity), show 8 * s + 8 * t = 8 * T by dsimp only [s]; ring]
    _ ≤ (32 * Real.pi * A * T ^ (k + 1)) * (B * E / T) :=
      mul_le_mul_of_nonneg_left (hBroad hT hT₁ (x - y)) (by positivity)
    _ = 32 * Real.pi * A * B * T ^ k * E := by
      field_simp [hT.ne']
      ring

/-- Separated Gaussian space-time convolution: the heat kernel on the lag `T - r`
against `r ^ k * exp (-‖z - y‖² / (16 r))` is integrable on `(0,T) × Torus2`
and gains `T ^ (k+1)`, keeping Gaussian decay in `x - y`. -/
theorem exists_parametrix_timeSpace_separated_gaussian_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 0 < T → T ≤ 1 → ∀ (x y : Torus2),
      let μ := ((volume : Measure ℝ).restrict (Ioo 0 T)).prod (volume : Measure Torus2)
      let F := fun p : ℝ × Torus2 => torusHeatKernel (T - p.1) (x - p.2) *
        (p.1 ^ k * Real.exp (-‖p.2 - y‖ ^ 2 / (16 * p.1)))
      Integrable F μ ∧
        (∫ p, F p ∂μ) ≤ C * T ^ (k + 1) * Real.exp (-‖x - y‖ ^ 2 / (64 * T)) := by
  obtain ⟨C, hC, hRow⟩ := exists_parametrix_separated_row_le k
  refine ⟨C, hC, ?_⟩
  intro T hT hT₁ x y μ F
  let c := C * T ^ k * Real.exp (-‖x - y‖ ^ 2 / (64 * T))
  have hFc : ContinuousOn F (Ioo (0 : ℝ) T ×ˢ univ) :=
    (continuousOn_parametrix_outer_kernel T x).mul
      (continuousOn_parametrix_separated_weight k T y)
  have hConst : IntegrableOn (fun _ : ℝ => c) (Ioo (0 : ℝ) T) volume :=
    integrableOn_const (by simp [Real.volume_Ioo])
  obtain ⟨hInt, hBd⟩ := integral_parametrix_prod_le_of_row_le (F := F) hFc hConst
    (fun t ht z => mul_nonneg (torusHeatKernel_pos (sub_pos.2 ht.2) _).le
      (mul_nonneg (pow_nonneg ht.1.le k) (Real.exp_nonneg _)))
    (fun _ ht => hRow hT hT₁ ht.1 ht.2 x y)
  refine ⟨hInt, hBd.trans ?_⟩
  calc
    _ = T * c := by simp [Real.volume_real_Ioo_of_le hT.le, smul_eq_mul]
    _ ≤ C * T ^ (k + 1) * Real.exp (-‖x - y‖ ^ 2 / (64 * T)) := by
      apply le_of_eq
      dsimp only [c]
      rw [pow_succ]
      ring

/-- Generic spatial row: a continuous outer row dominated by `a * K(8u)(x - ·)` against a
continuous inner row dominated by `b * K(8r)(· - y)` integrates to at most
`a * b * K(8(u+r))(x - y)`. -/
private theorem integral_outer_mul_inner_le {u r : ℝ} (hu : 0 < u) (hr : 0 < r)
    (x y : Torus2) {P Q : Torus2 → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hPc : Continuous P) (hQc : Continuous Q)
    (hQ : ∀ z, 0 ≤ Q z)
    (hPK : ∀ z, P z ≤ a * torusHeatKernel (8 * u) (x - z))
    (hQK : ∀ z, Q z ≤ b * torusHeatKernel (8 * r) (z - y)) :
    (∫ z, P z * Q z) ≤ a * b * torusHeatKernel (8 * (u + r)) (x - y) := by
  let G := fun z : Torus2 => (a * b) *
    (torusHeatKernel (8 * u) (x - z) * torusHeatKernel (8 * r) (z - y))
  have hG : Continuous G := continuous_const.mul
    (((continuous_torusHeatKernel (show 0 < 8 * u by positivity)).comp
      (continuous_const.sub continuous_id)).mul
      ((continuous_torusHeatKernel (show 0 < 8 * r by positivity)).comp
        (continuous_id.sub continuous_const)))
  calc
    (∫ z, P z * Q z) ≤ ∫ z, G z :=
      integral_mono
        ((hPc.mul hQc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun z => (mul_le_mul (hPK z) (hQK z) (hQ z)
          (mul_nonneg ha (torusHeatKernel_pos (show 0 < 8 * u by positivity) _).le)).trans_eq
          (by dsimp only [G]; ring))
    _ = a * b * torusHeatKernel (8 * (u + r)) (x - y) := by
      dsimp only [G]
      rw [integral_const_mul, integral_torusHeatKernel_sub_mul_sub (by positivity)
        (by positivity), show 8 * u + 8 * r = 8 * (u + r) by ring]

/-- Spatial rows for the gradient of the parametrix: the outer weight
`exp (-‖x-z‖²/(16u)) / √u ^ 3` against the three inner weights. -/
theorem exists_parametrix_gradient_spatial_convolution_weights_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T r : ℝ}, 0 < r → r < T → T ≤ 1 → ∀ (x y : Torus2),
      let u := T - r
      let M := C * Real.exp (-‖x - y‖ ^ 2 / (64 * T)) / (T * Real.sqrt u)
      let H := fun z : Torus2 => Real.exp (-‖x - z‖ ^ 2 / (16 * u)) / Real.sqrt u ^ 3
      let K := fun z : Torus2 => torusHeatKernel r (z - y)
      (∫ z, H z * K z * (1 + ‖z - y‖ / Real.sqrt r) ^ 2) ≤ M ∧
      (∫ z, H z * K z * (‖z - y‖ / r)) ≤ M / Real.sqrt r ∧
      (∫ z, H z * (r ^ k * Real.exp (-‖z - y‖ ^ 2 / (16 * r)))) ≤ M * T ^ (k + 1) := by
  obtain ⟨A, hA, hWeight⟩ := exists_torusHeatKernel_mul_displacement_weight_le
  obtain ⟨B, hB, hBroad⟩ := exists_torusHeatKernel_eight_mul_le_gaussian
  refine ⟨32 * Real.pi * B * (A + 32 * Real.pi), by positivity, ?_⟩
  intro T r hr hrT hT₁ x y u M H K
  let E := Real.exp (-‖x - y‖ ^ 2 / (64 * T))
  have hu : 0 < u := sub_pos.2 hrT
  have hT : 0 < T := hr.trans hrT
  have hr₁ : r ≤ 1 := hrT.le.trans hT₁
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have huT : u + r = T := by dsimp only [u]; ring
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hHc : Continuous H :=
    (Real.continuous_exp.comp
      (((continuous_const.sub continuous_id).norm.pow 2).neg.div_const _)).div_const _
  have hKc : Continuous K :=
    (continuous_torusHeatKernel hr).comp (continuous_id.sub continuous_const)
  have hWc : Continuous (fun z : Torus2 => (1 + ‖z - y‖ / Real.sqrt r) ^ 2) :=
    (continuous_const.add ((continuous_id.sub continuous_const).norm.div_const _)).pow 2
  have hLc : Continuous (fun z : Torus2 => ‖z - y‖ / r) :=
    (continuous_id.sub continuous_const).norm.div_const _
  have hEc : Continuous (fun z : Torus2 => r ^ k * Real.exp (-‖z - y‖ ^ 2 / (16 * r))) :=
    continuous_const.mul (Real.continuous_exp.comp
      (((continuous_id.sub continuous_const).norm.pow 2).neg.div_const _))
  have hHK (z : Torus2) :
      H z ≤ (32 * Real.pi / Real.sqrt u) * torusHeatKernel (8 * u) (x - z) := by
    have h := gaussian_le_torusHeatKernel (show 0 < 8 * u by positivity) (x - z)
    rw [show -(‖x - z‖ ^ 2) / (2 * (8 * u)) = -‖x - z‖ ^ 2 / (16 * u) by ring,
      inv_mul_le_iff₀ (by positivity)] at h
    have h3 : Real.sqrt u ^ 3 = u * Real.sqrt u := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Real.sq_sqrt hu.le]
    calc
      H z ≤ (32 * Real.pi * u * torusHeatKernel (8 * u) (x - z)) / Real.sqrt u ^ 3 :=
        div_le_div_of_nonneg_right (h.trans_eq (by ring)) (by positivity)
      _ = _ := by
        rw [h3]
        field_simp [hu.ne', hsu.ne', hsr.ne', hT.ne']
  have ha : 0 ≤ 32 * Real.pi / Real.sqrt u := by positivity
  have hQ1 (z : Torus2) :
      K z * (1 + ‖z - y‖ / Real.sqrt r) ^ 2 ≤ A * torusHeatKernel (8 * r) (z - y) :=
    hWeight hr hr₁ (z - y)
  have hLin (z : Torus2) : ‖z - y‖ / r ≤ (1 + ‖z - y‖ / Real.sqrt r) ^ 2 / Real.sqrt r := by
    have hu' : 0 ≤ ‖z - y‖ / Real.sqrt r := by positivity
    have hNat : ‖z - y‖ / Real.sqrt r ≤ (1 + ‖z - y‖ / Real.sqrt r) ^ 2 := by
      nlinarith only [hu', sq_nonneg (‖z - y‖ / Real.sqrt r)]
    rw [show ‖z - y‖ / r = (‖z - y‖ / Real.sqrt r) / Real.sqrt r by
      rw [div_div, ← pow_two, Real.sq_sqrt hr.le]]
    exact div_le_div_of_nonneg_right hNat hsr.le
  have hQ2 (z : Torus2) :
      K z * (‖z - y‖ / r) ≤ (A / Real.sqrt r) * torusHeatKernel (8 * r) (z - y) := by
    calc
      _ ≤ K z * ((1 + ‖z - y‖ / Real.sqrt r) ^ 2 / Real.sqrt r) :=
        mul_le_mul_of_nonneg_left (hLin z) (torusHeatKernel_pos hr _).le
      _ = (K z * (1 + ‖z - y‖ / Real.sqrt r) ^ 2) / Real.sqrt r := by rw [mul_div_assoc]
      _ ≤ (A * torusHeatKernel (8 * r) (z - y)) / Real.sqrt r :=
        div_le_div_of_nonneg_right (hQ1 z) hsr.le
      _ = _ := by ring
  have hGauss (z : Torus2) :
      Real.exp (-‖z - y‖ ^ 2 / (16 * r)) ≤ 32 * Real.pi * r * torusHeatKernel (8 * r) (z - y) := by
    have h := gaussian_le_torusHeatKernel (show 0 < 8 * r by positivity) (z - y)
    rw [show -(‖z - y‖ ^ 2) / (2 * (8 * r)) = -‖z - y‖ ^ 2 / (16 * r) by ring,
      inv_mul_le_iff₀ (by positivity)] at h
    exact h.trans_eq (by ring)
  have hpow : r ^ (k + 1) ≤ T ^ (k + 1) := pow_le_pow_left₀ hr.le hrT.le _
  have hQ3 (z : Torus2) :
      r ^ k * Real.exp (-‖z - y‖ ^ 2 / (16 * r)) ≤
        (32 * Real.pi * T ^ (k + 1)) * torusHeatKernel (8 * r) (z - y) := by
    have hK := torusHeatKernel_pos (show 0 < 8 * r by positivity) (z - y)
    calc
      _ ≤ r ^ k * (32 * Real.pi * r * torusHeatKernel (8 * r) (z - y)) :=
        mul_le_mul_of_nonneg_left (hGauss z) (by positivity)
      _ = (32 * Real.pi * r ^ (k + 1)) * torusHeatKernel (8 * r) (z - y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (by positivity)) hK.le
  have hK8 : torusHeatKernel (8 * T) (x - y) ≤ B * E / T := hBroad hT hT₁ (x - y)
  have hMnn : 0 ≤ E / (T * Real.sqrt u) := by positivity
  have hMeq : M = (32 * Real.pi * B * (A + 32 * Real.pi)) * (E / (T * Real.sqrt u)) := by
    dsimp only [M, E]; ring
  have hConstA : 32 * Real.pi * B * A ≤ 32 * Real.pi * B * (A + 32 * Real.pi) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.pi_pos]) (by positivity)
  have hConstCut : 32 * Real.pi * B * (32 * Real.pi) ≤ 32 * Real.pi * B * (A + 32 * Real.pi) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · have h := integral_outer_mul_inner_le (P := H) (Q := fun z => K z *
        (1 +‖z - y‖ / Real.sqrt r) ^ 2) hu hr x y ha hHc (hKc.mul hWc)
      (fun z => mul_nonneg (torusHeatKernel_pos hr _).le (sq_nonneg _)) hHK hQ1
    rw [huT] at h
    calc
      _ = ∫ z, H z * (K z * (1 + ‖z - y‖ / Real.sqrt r) ^ 2) := by
        simp only [mul_assoc]
      _ ≤ _ := h
      _ ≤ (32 * Real.pi / Real.sqrt u) * A * (B * E / T) :=
        mul_le_mul_of_nonneg_left hK8 (by positivity)
      _ = (32 * Real.pi * B * A) * (E / (T * Real.sqrt u)) := by
        field_simp [hu.ne', hsu.ne', hsr.ne', hT.ne']
      _ ≤ M := by
        rw [hMeq]
        exact mul_le_mul_of_nonneg_right hConstA hMnn
  · have hQ2c : Continuous (fun z => K z * (‖z - y‖ / r)) := hKc.mul hLc
    have h := integral_outer_mul_inner_le (P := H) (Q := fun z => K z * (‖z - y‖ / r))
      hu hr x y ha hHc hQ2c
      (fun z => mul_nonneg (torusHeatKernel_pos hr _).le (by positivity)) hHK hQ2
    rw [huT] at h
    calc
      _ = ∫ z, H z * (K z * (‖z - y‖ / r)) := by simp only [mul_assoc]
      _ ≤ _ := h
      _ ≤ (32 * Real.pi / Real.sqrt u) * (A / Real.sqrt r) * (B * E / T) :=
        mul_le_mul_of_nonneg_left hK8 (by positivity)
      _ = ((32 * Real.pi * B * A) * (E / (T * Real.sqrt u))) / Real.sqrt r := by
        field_simp [hu.ne', hsu.ne', hsr.ne', hT.ne']
      _ ≤ M / Real.sqrt r := by
        rw [hMeq]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hConstA hMnn) hsr.le
  · have h := integral_outer_mul_inner_le (P := H)
      (Q := fun z => r ^ k * Real.exp (-‖z - y‖ ^ 2 / (16 * r))) hu hr x y ha
      hHc hEc (fun z => by positivity) hHK hQ3
    rw [huT] at h
    calc
      _ ≤ _ := h
      _ ≤ (32 * Real.pi / Real.sqrt u) * (32 * Real.pi * T ^ (k + 1)) * (B * E / T) :=
        mul_le_mul_of_nonneg_left hK8 (by positivity)
      _ = ((32 * Real.pi * B * (32 * Real.pi)) * (E / (T * Real.sqrt u))) * T ^ (k + 1) := by
        field_simp [hu.ne', hsu.ne', hsr.ne', hT.ne']
      _ ≤ M * T ^ (k + 1) := by
        rw [hMeq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hConstCut hMnn)
          (by positivity)

private theorem integral_div_sqrt_sub_on_Ioo {T : ℝ} (hT : 0 < T) (M : ℝ) :
    IntegrableOn (fun r : ℝ => M / Real.sqrt (T - r)) (Ioo 0 T) volume ∧
      (∫ r in Ioo (0 : ℝ) T, M / Real.sqrt (T - r)) = M * (2 * Real.sqrt T) := by
  obtain ⟨hInt, hEq⟩ := integral_div_sqrt_on_Ioo hT M
  have hInterval := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hInt
  have hReflect : IntervalIntegrable (fun r => M / Real.sqrt (T - r)) volume 0 T := by
    simpa only [sub_self, sub_zero] using (hInterval.comp_sub_left T).symm
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).1 hReflect, ?_⟩
  calc
    _ = ∫ r in 0..T, M / Real.sqrt (T - r) := by
      rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    _ = ∫ r in 0..T, M / Real.sqrt r := by
      simpa only [sub_self, sub_zero] using
        intervalIntegral.integral_comp_sub_left (a := 0) (b := T) (fun r => M / Real.sqrt r) T
    _ = _ := by rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo, hEq]

/-- Integrating the differentiated outer Gaussian against the three parametrix
residual weights yields Gaussian decay with one additional inverse square root of lag. -/
theorem exists_parametrix_gradient_timeSpace_convolution_weights_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 0 < T → T ≤ 1 → ∀ (x y : Torus2),
      let μ := ((volume : Measure ℝ).restrict (Ioo 0 T)).prod (volume : Measure Torus2)
      let H := fun q : ℝ × Torus2 =>
        Real.exp (-‖x - q.2‖ ^ 2 / (16 * (T - q.1))) / Real.sqrt (T - q.1) ^ 3
      let K := fun q : ℝ × Torus2 => torusHeatKernel q.1 (q.2 - y)
      let E := Real.exp (-‖x - y‖ ^ 2 / (64 * T))
      let Q := fun q : ℝ × Torus2 => H q * K q * (1 + ‖q.2 - y‖ / Real.sqrt q.1) ^ 2
      let L := fun q : ℝ × Torus2 => H q * K q * (‖q.2 - y‖ / q.1)
      let S := fun q : ℝ × Torus2 => H q *
        (q.1 ^ k * Real.exp (-‖q.2 - y‖ ^ 2 / (16 * q.1)))
      Integrable Q μ ∧ Integrable L μ ∧ Integrable S μ ∧
      (∫ q, Q q ∂μ) ≤ C * E / Real.sqrt T ∧
      (∫ q, L q ∂μ) ≤ C * E / T ∧
      (∫ q, S q ∂μ) ≤ C * T ^ k * Real.sqrt T * E := by
  obtain ⟨C, hC, hRow⟩ := exists_parametrix_gradient_spatial_convolution_weights_le k
  refine ⟨4 * C, by positivity, ?_⟩
  intro T hT hT₁ x y μ H K E Q L S
  let J := Ioo (0 : ℝ) T ×ˢ (univ : Set Torus2)
  let M := C * E / T
  have hM : 0 ≤ M := by dsimp only [M, E]; positivity
  have hTc : Continuous (fun q : ℝ × Torus2 => T - q.1) :=
    continuous_const.sub continuous_fst
  have hX : Continuous (fun q : ℝ × Torus2 => ‖x - q.2‖) :=
    (continuous_const.sub continuous_snd).norm
  have hY : Continuous (fun q : ℝ × Torus2 => ‖q.2 - y‖) :=
    (continuous_snd.sub continuous_const).norm
  have hSqrt : Continuous (fun q : ℝ × Torus2 => Real.sqrt q.1) :=
    Real.continuous_sqrt.comp continuous_fst
  have hExp : ContinuousOn (fun q : ℝ × Torus2 =>
      Real.exp (-‖x - q.2‖ ^ 2 / (16 * (T - q.1)))) J :=
    Real.continuous_exp.comp_continuousOn
      ((hX.pow 2).neg.continuousOn.div (continuous_const.mul hTc).continuousOn
        (fun q hq => (mul_pos (by norm_num) (sub_pos.2 hq.1.2)).ne'))
  have hH : ContinuousOn H J :=
    hExp.div ((Real.continuous_sqrt.comp hTc).pow 3).continuousOn
      (fun q hq => pow_ne_zero 3 (Real.sqrt_pos.2 (sub_pos.2 hq.1.2)).ne')
  let shift (q : ℝ × Torus2) := (q.1, q.2 - y)
  have hShift : Continuous shift := continuous_fst.prodMk (continuous_snd.sub continuous_const)
  have hK : ContinuousOn K J := continuousOn_torusHeatKernel_positiveLag.comp hShift.continuousOn
    (fun _ hq => ⟨hq.1.1, mem_univ _⟩)
  have hWeight : ContinuousOn (fun q : ℝ × Torus2 => ‖q.2 - y‖ / Real.sqrt q.1) J :=
    hY.continuousOn.div hSqrt.continuousOn (fun _ hq => (Real.sqrt_pos.2 hq.1.1).ne')
  have hQ : ContinuousOn Q J := (hH.mul hK).mul ((continuousOn_const.add hWeight).pow 2)
  have hL : ContinuousOn L J := (hH.mul hK).mul
    (hY.continuousOn.div continuous_fst.continuousOn (fun _ hq => hq.1.1.ne'))
  have hS : ContinuousOn S J := hH.mul ((continuous_fst.pow k).continuousOn.mul
    (Real.continuous_exp.comp_continuousOn ((hY.pow 2).neg.continuousOn.div
      (continuous_const.mul continuous_fst).continuousOn
      (fun _ hq => (mul_pos (by norm_num) hq.1.1).ne'))))
  have hH₀ (r : ℝ) (hr : r ∈ Ioo 0 T) (z : Torus2) : 0 ≤ H (r, z) := by
    dsimp only [H]
    positivity
  obtain ⟨hTimeQ, hValQ⟩ := integral_div_sqrt_sub_on_Ioo hT M
  obtain ⟨hTimeS, hValS⟩ := integral_div_sqrt_sub_on_Ioo hT (M * T ^ (k + 1))
  obtain ⟨hBeta, hValBeta⟩ := integrableOn_inv_sqrt_mul_inv_sqrt_and_integral_le hT
  have hTimeL :
      IntegrableOn (fun r : ℝ => M / (Real.sqrt r * Real.sqrt (T - r))) (Ioo 0 T) volume := by
    change Integrable _ ((volume : Measure ℝ).restrict (Ioo 0 T))
    simpa only [mul_one_div] using hBeta.const_mul M
  obtain ⟨hIntQ, hBdQ⟩ := integral_parametrix_prod_le_of_row_le hQ hTimeQ
    (fun r hr z =>
      mul_nonneg (mul_nonneg (hH₀ r hr z) (torusHeatKernel_pos hr.1 _).le) (sq_nonneg _))
    (fun r hr => by
      simpa only [M, E, div_div] using (hRow hr.1 hr.2 hT₁ x y).1)
  obtain ⟨hIntL, hBdL⟩ := integral_parametrix_prod_le_of_row_le hL hTimeL
    (fun r hr z => mul_nonneg (mul_nonneg (hH₀ r hr z) (torusHeatKernel_pos hr.1 _).le)
      (div_nonneg (norm_nonneg _) hr.1.le))
    (fun r hr => by
      calc
        _ ≤ (C * E / (T * Real.sqrt (T - r))) / Real.sqrt r := (hRow hr.1 hr.2 hT₁ x y).2.1
        _ = M / (Real.sqrt r * Real.sqrt (T - r)) := by
          dsimp only [M]
          field_simp [hT.ne', (Real.sqrt_pos.2 hr.1).ne',
            (Real.sqrt_pos.2 (sub_pos.2 hr.2)).ne'])
  obtain ⟨hIntS, hBdS⟩ := integral_parametrix_prod_le_of_row_le hS hTimeS
    (fun r hr z => mul_nonneg (hH₀ r hr z) (mul_nonneg (pow_nonneg hr.1.le _) (Real.exp_nonneg _)))
    (fun r hr => by
      calc
        _ ≤ (C * E / (T * Real.sqrt (T - r))) * T ^ (k + 1) := (hRow hr.1 hr.2 hT₁ x y).2.2
        _ = (M * T ^ (k + 1)) / Real.sqrt (T - r) := by
          dsimp only [M]
          field_simp [hT.ne', (Real.sqrt_pos.2 (sub_pos.2 hr.2)).ne'])
  have hSqrtT := Real.sqrt_pos.2 hT
  refine ⟨hIntQ, hIntL, hIntS, hBdQ.trans ?_, hBdL.trans ?_, hBdS.trans ?_⟩
  · rw [hValQ]
    calc
      _ = 2 * C * E / Real.sqrt T := by
        dsimp only [M]
        calc
          _ = (C * E / (Real.sqrt T * Real.sqrt T)) * (2 * Real.sqrt T) := by
            rw [Real.mul_self_sqrt hT.le]
          _ = _ := by field_simp [hSqrtT.ne']
      _ ≤ _ := by gcongr; norm_num
  · calc
      _ = M * (∫ r in Ioo (0 : ℝ) T, 1 / (Real.sqrt r * Real.sqrt (T - r))) := by
        simp only [← integral_const_mul, mul_one_div]
      _ ≤ M * 4 := mul_le_mul_of_nonneg_left hValBeta hM
      _ = _ := by dsimp only [M]; ring
  · rw [hValS]
    calc
      _ = 2 * C * T ^ k * Real.sqrt T * E := by
        dsimp only [M]
        rw [pow_succ]
        field_simp [hT.ne']
      _ ≤ _ := by gcongr; norm_num

end YangMillsGlobal

end
