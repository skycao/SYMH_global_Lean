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

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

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
        integral_mono ((hF.mul hW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hbound
      _ = A ^ 2 * torusHeatKernel (8 * T) (x - y) := by
        dsimp only [G]
        rw [integral_const_mul, integral_torusHeatKernel_sub_mul_sub (by positivity) (by positivity),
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

end YangMillsGlobal

end
