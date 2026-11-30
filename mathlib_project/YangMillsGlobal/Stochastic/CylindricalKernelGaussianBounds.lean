/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalKernelRegularity
public import YangMillsGlobal.Stochastic.CylindricalKernelCovariance
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Quantitative Gaussian moments of cylindrical integrals

The standard Gaussian even moment is the odd double factorial. Combined
with the exact covariance of the cylindrical integral, this gives the
square-root growth in the moment order.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace YangMillsGlobal

/-- The even absolute moments of the standard real Gaussian. -/
theorem integral_norm_even_pow_gaussianReal_zero_one (m : ℕ) :
    (∫ x : ℝ, ‖x‖ ^ (2 * m) ∂gaussianReal 0 1) = (Nat.doubleFactorial (2 * m - 1) : ℝ) := by
  let f (x : ℝ) := x ^ (2 * m) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)
  let c := (Real.sqrt (2 * Real.pi))⁻¹
  have hp : (∫ x : ℝ in Ioi (0 : ℝ), f x) =
      (1 / 2 : ℝ) ^ (-((m : ℝ) + 1 / 2)) * (1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2) := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ((2 * m : ℕ) : ℝ))
      (b := 1 / 2) (by norm_num)
      (by
        have h : 0 ≤ ((2 * m : ℕ) : ℝ) := by positivity
        linarith)
      (by norm_num)
    have h₁ : -(((2 * m : ℕ) : ℝ) + 1) / 2 = -((m : ℝ) + 1 / 2) := by push_cast; ring
    have h₂ : (((2 * m : ℕ) : ℝ) + 1) / 2 = (m : ℝ) + 1 / 2 := by push_cast; ring
    simpa only [f, Real.rpow_natCast, Real.rpow_two, h₁, h₂] using h
  have hpow : (1 / 2 : ℝ) ^ (-((m : ℝ) + 1 / 2)) = (2 : ℝ) ^ m * Real.sqrt 2 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
      Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), inv_inv,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
    congr 1
    simpa only [one_div] using (Real.sqrt_eq_rpow (2 : ℝ)).symm
  calc
    _ = ∫ x : ℝ, c * f |x| := by
      rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul,
        Real.norm_eq_abs, c, f, sq_abs]
      rw [show -(x ^ 2) / 2 = -(1 / 2 : ℝ) * x ^ 2 by ring]
      ring
    _ = _ := by
      rw [integral_const_mul, integral_comp_abs, hp, hpow, Real.Gamma_nat_add_half]
      dsimp only [c]
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h₂ : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
      have hπ : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
      field_simp [h₂, hπ]

private theorem doubleFactorial_odd_le_pow (m : ℕ) :
    Nat.doubleFactorial (2 * m - 1) ≤ (2 * m) ^ m := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, Nat.doubleFactorial_add_one]
    calc
      _ ≤ (2 * (n + 1)) * (2 * n) ^ n := Nat.mul_le_mul (by omega) ih
      _ ≤ (2 * (n + 1)) * (2 * (n + 1)) ^ n :=
        Nat.mul_le_mul_left _ (pow_le_pow_left' (by omega) _)
      _ = _ := (pow_succ' _ _).symm

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {W : Ω → ℝ → TestDual Y} [IsProbabilityMeasure P]

/-- The exact even moment of a scalar cylindrical increment. -/
theorem IsCylindricalWiener.integral_norm_even_pow_sub_cylindricalIntegration
    (hW : IsCylindricalWiener 𝓕 P W) (f g : cylindricalIntervalClosure Y) (m : ℕ) :
    (∫ ω, ‖hW.cylindricalIntegration f ω - hW.cylindricalIntegration g ω‖ ^ (2 * m) ∂P) =
      (Nat.doubleFactorial (2 * m - 1) : ℝ) * ‖f - g‖ ^ (2 * m) := by
  rw [hW.integral_norm_pow_sub_cylindricalIntegration, integral_norm_even_pow_gaussianReal_zero_one]

/-- The even moment bound in terms of the actual deterministic
time-space `L²` distance. -/
theorem IsCylindricalWiener.integral_norm_even_pow_sub_cylindricalIntegration_le
    (hW : IsCylindricalWiener 𝓕 P W) (f g : cylindricalIntervalClosure Y) (m : ℕ) :
    (∫ ω, ‖hW.cylindricalIntegration f ω - hW.cylindricalIntegration g ω‖ ^ (2 * m) ∂P) ≤
      (2 * (m : ℝ)) ^ m * ‖f - g‖ ^ (2 * m) := by
  rw [hW.integral_norm_even_pow_sub_cylindricalIntegration]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast doubleFactorial_odd_le_pow m) (by positivity)

/-- The `L^(2m)` norm is at most the standard deviation times
`√(2m)`. The estimate includes a zero deterministic increment. -/
theorem IsCylindricalWiener.eLpNorm_sub_cylindricalIntegration_le_sqrt
    (hW : IsCylindricalWiener 𝓕 P W) (f g : cylindricalIntervalClosure Y)
    (m : ℕ) (hm : 0 < m) :
    eLpNorm (fun ω => hW.cylindricalIntegration f ω - hW.cylindricalIntegration g ω)
        ((2 * m : ℕ) : ℝ≥0∞) P ≤
      ENNReal.ofReal (Real.sqrt (2 * (m : ℝ)) * ‖f - g‖) := by
  let p : ℕ := 2 * m
  let X (ω : Ω) := hW.cylindricalIntegration f ω - hW.cylindricalIntegration g ω
  let C := Real.sqrt (2 * (m : ℝ)) * ‖f - g‖
  have hp : 0 < p := Nat.mul_pos (by norm_num) hm
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hp₀ : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp.ne'
  have hp_top : (p : ℝ≥0∞) ≠ ∞ := by simp
  have hX : MemLp X (p : ℝ≥0∞) P :=
    (hW.hasLaw_sub_cylindricalIntegration f g).memLp (memLp_id_gaussianReal' _ hp_top)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hc : C ^ p = (2 * (m : ℝ)) ^ m * ‖f - g‖ ^ p := by
    change (Real.sqrt (2 * (m : ℝ)) * ‖f - g‖) ^ (2 * m) = _
    rw [mul_pow, pow_mul (Real.sqrt (2 * (m : ℝ))) 2 m, Real.sq_sqrt (by positivity)]
  have hbound : (∫ ω, ‖X ω‖ ^ p ∂P) ≤ C ^ p := by
    rw [hc]
    exact hW.integral_norm_even_pow_sub_cylindricalIntegration_le f g m
  change eLpNorm X (p : ℝ≥0∞) P ≤ ENNReal.ofReal C
  rw [hX.eLpNorm_eq_integral_rpow_norm hp₀ hp_top, ENNReal.toReal_natCast]
  simp_rw [Real.rpow_natCast]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (C ^ p) ^ (p : ℝ)⁻¹ :=
      Real.rpow_le_rpow (integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) _)) hbound
        (inv_nonneg.2 hp'.le)
    _ = C := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hC, mul_inv_cancel₀ hp'.ne', Real.rpow_one]

/-- The even-moment Markov bound, including the order-zero bound. -/
theorem IsCylindricalWiener.measureReal_norm_sub_cylindricalIntegration_le_pow
    (hW : IsCylindricalWiener 𝓕 P W) (f g : cylindricalIntervalClosure Y)
    {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    P.real {ω | ε ≤ ‖hW.cylindricalIntegration f ω - hW.cylindricalIntegration g ω‖} ≤
      (2 * (m : ℝ) * ‖f - g‖ ^ 2 / ε ^ 2) ^ m := by
  let X (ω : Ω) := hW.cylindricalIntegration f ω - hW.cylindricalIntegration g ω
  let k : ℕ := 2 * m
  have hX : Measurable X :=
    (Lp.stronglyMeasurable _).measurable.sub (Lp.stronglyMeasurable _).measurable
  have hintegrable : Integrable (fun ω => ‖X ω‖ ^ k) P :=
    hW.integrable_norm_pow_sub_cylindricalIntegration f g k
  have hnonneg : ∀ ω, 0 ≤ ‖X ω‖ ^ k := fun ω => pow_nonneg (norm_nonneg (X ω)) _
  have hset : {ω | ε ≤ ‖X ω‖} ⊆ {ω | ENNReal.ofReal (ε ^ k) ≤ ENNReal.ofReal (‖X ω‖ ^ k)} :=
    fun ω (hω : ε ≤ ‖X ω‖) => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.le hω k)
  have hmass :
      ENNReal.ofReal (ε ^ k) * P {ω | ε ≤ ‖X ω‖} ≤
        ENNReal.ofReal (∫ ω, ‖X ω‖ ^ k ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hintegrable (ae_of_all _ hnonneg)]
    exact le_trans (mul_le_mul_of_nonneg_left (measure_mono hset) zero_le) <|
      mul_meas_ge_le_lintegral (hX.norm.pow_const k).ennreal_ofReal _
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hε.le _),
    ENNReal.toReal_ofReal (integral_nonneg hnonneg), ← measureReal_def] at hreal
  have hmoment :
      ε ^ k * P.real {ω | ε ≤ ‖X ω‖} ≤ (2 * (m : ℝ)) ^ m * ‖f - g‖ ^ k :=
    hreal.trans (hW.integral_norm_even_pow_sub_cylindricalIntegration_le f g m)
  change P.real {ω | ε ≤ ‖X ω‖} ≤ _
  rw [div_pow, mul_pow, ← pow_mul, ← pow_mul]
  exact (le_div_iff₀ (pow_pos hε _)).2 (by simpa only [k, Nat.mul_comm, mul_comm] using hmoment)

/-- The Gaussian tail with an explicit constant, obtained by choosing an
even moment proportional to the squared threshold measured in standard deviations. -/
theorem IsCylindricalWiener.measureReal_norm_sub_cylindricalIntegration_le_exp
    (hW : IsCylindricalWiener 𝓕 P W) (f g : cylindricalIntervalClosure Y)
    {ε : ℝ} (hε : 0 < ε) (hfg : f ≠ g) :
    P.real {ω | ε ≤ ‖hW.cylindricalIntegration f ω - hW.cylindricalIntegration g ω‖} ≤
      2 * Real.exp (-(Real.log 2) * (ε ^ 2 / (4 * ‖f - g‖ ^ 2))) := by
  let σ := ‖f - g‖
  let u := ε ^ 2 / (4 * σ ^ 2)
  let m := ⌊u⌋₊
  have hσ : 0 < σ := norm_pos_iff.2 (sub_ne_zero.mpr hfg)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hm : (m : ℝ) ≤ u := Nat.floor_le hu
  have hm' : u < (m : ℝ) + 1 := Nat.lt_floor_add_one u
  have hε₂ : 0 < ε ^ 2 := pow_pos hε _
  have hσ₂ : σ ^ 2 ≠ 0 := (pow_pos hσ _).ne'
  have hbase : 2 * (m : ℝ) * σ ^ 2 / ε ^ 2 ≤ 1 / 2 := calc
    _ ≤ 2 * u * σ ^ 2 / ε ^ 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) (sq_nonneg _))
        hε₂.le
    _ = _ := by
      dsimp [u]
      field_simp [hσ₂, hε.ne']
      ring
  calc
    _ ≤ (2 * (m : ℝ) * σ ^ 2 / ε ^ 2) ^ m :=
      hW.measureReal_norm_sub_cylindricalIntegration_le_pow f g hε m
    _ ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hbase _
    _ = (2 : ℝ) ^ (-(m : ℝ)) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div, inv_pow]
    _ ≤ (2 : ℝ) ^ (1 - u) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = _ := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 2
      ring

/-- An identically zero increment has no tail at a strictly positive threshold. -/
theorem IsCylindricalWiener.measureReal_norm_sub_cylindricalIntegration_same
    (hW : IsCylindricalWiener 𝓕 P W) (f : cylindricalIntervalClosure Y)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ ‖hW.cylindricalIntegration f ω - hW.cylindricalIntegration f ω‖} = 0 := by
  simp [hε.not_ge]


omit [IsProbabilityMeasure P] in
private theorem eLpNorm_sq_norm_eq_pow {E : Type*} [NormedAddCommGroup E]
    (X : Ω → E) (hX : AEStronglyMeasurable X P) (m : ℕ) :
    eLpNorm (fun ω => ‖X ω‖ ^ 2) (m : ℝ≥0∞) P =
      eLpNorm X ((2 * m : ℕ) : ℝ≥0∞) P ^ 2 := by
  have h := eLpNorm_norm_rpow (p := (m : ℝ≥0∞)) X hX (q := ((2 : ℕ) : ℝ)) (by norm_num)
  simpa only [Real.rpow_natCast, ENNReal.rpow_natCast, ENNReal.ofReal_natCast,
    ← Nat.cast_mul, Nat.mul_comm m 2] using h

/-- The vector increment has even moments controlled by the square root of
its covariance trace, the sum of squared deterministic row differences. -/
theorem IsCylindricalWiener.eLpNorm_sub_cylindricalVectorIntegral_le_trace
    (hW : IsCylindricalWiener 𝓕 P W)
    (F G : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y) (m : ℕ) (hm : 0 < m) :
    eLpNorm (fun ω => hW.cylindricalVectorIntegral F ω - hW.cylindricalVectorIntegral G ω)
        ((2 * m : ℕ) : ℝ≥0∞) P ≤
      ENNReal.ofReal (Real.sqrt (2 * (m : ℝ) * ∑ j, ‖F j - G j‖ ^ 2)) := by
  let X (ω : Ω) := hW.cylindricalVectorIntegral F ω - hW.cylindricalVectorIntegral G ω
  let x (j : Fin (Module.finrank ℝ Y)) (ω : Ω) :=
    hW.cylindricalIntegration (F j) ω - hW.cylindricalIntegration (G j) ω
  let p := ((2 * m : ℕ) : ℝ≥0∞)
  have hp : 1 ≤ (m : ℝ≥0∞) := by exact_mod_cast hm
  have hX : AEStronglyMeasurable X P :=
    ((hW.stronglyMeasurable_cylindricalVectorIntegral F).sub
      (hW.stronglyMeasurable_cylindricalVectorIntegral G)).aestronglyMeasurable
  have hx (j : Fin (Module.finrank ℝ Y)) : AEStronglyMeasurable (x j) P :=
    ((Lp.stronglyMeasurable _).sub (Lp.stronglyMeasurable _)).aestronglyMeasurable
  have hnorm : (fun ω => ‖X ω‖ ^ 2) = ∑ j, fun ω => ‖x j ω‖ ^ 2 := by
    funext ω
    rw [Finset.sum_apply, ← (stdOrthonormalBasis ℝ Y).sum_sq_inner_right]
    simp only [X, x, inner_sub_right, hW.inner_basis_cylindricalVectorIntegral,
      Real.norm_eq_abs, sq_abs]
  have hbound : eLpNorm X p P ^ 2 ≤ ENNReal.ofReal (2 * (m : ℝ) * ∑ j, ‖F j - G j‖ ^ 2) :=
    calc
      _ = eLpNorm (∑ j, fun ω => ‖x j ω‖ ^ 2) (m : ℝ≥0∞) P := by
        rw [← hnorm, eLpNorm_sq_norm_eq_pow X hX m]
      _ ≤ ∑ j, eLpNorm (fun ω => ‖x j ω‖ ^ 2) (m : ℝ≥0∞) P := eLpNorm_sum_le hp
      _ ≤ ∑ j, ENNReal.ofReal (2 * (m : ℝ) * ‖F j - G j‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro j _
        rw [eLpNorm_sq_norm_eq_pow (x j) (hx j) m]
        calc
          _ ≤ ENNReal.ofReal (Real.sqrt (2 * (m : ℝ)) * ‖F j - G j‖) ^ 2 :=
            pow_le_pow_left' (hW.eLpNorm_sub_cylindricalIntegration_le_sqrt (F j) (G j) m hm) _
          _ = _ := by
            rw [← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity), Finset.mul_sum]
  change eLpNorm X p P ≤ _
  have h := ENNReal.rpow_le_rpow hbound (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow] at h
  exact h


/-- The trace of the vector increment's covariance is its exact second moment. -/
theorem IsCylindricalWiener.integral_sq_norm_sub_cylindricalVectorIntegral
    (hW : IsCylindricalWiener 𝓕 P W)
    (F G : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y) :
    (∫ ω, ‖hW.cylindricalVectorIntegral F ω - hW.cylindricalVectorIntegral G ω‖ ^ 2 ∂P) =
      ∑ j, ‖F j - G j‖ ^ 2 := by
  have hRows (j : Fin (Module.finrank ℝ Y)) :
      (fun ω => hW.cylindricalIntegration (F j) ω - hW.cylindricalIntegration (G j) ω) =ᵐ[P]
        hW.cylindricalIntegration (F j - G j) := by
    rw [map_sub]
    exact (Lp.coeFn_sub _ _).symm
  have hVector :
      (fun ω => hW.cylindricalVectorIntegral F ω - hW.cylindricalVectorIntegral G ω) =ᵐ[P]
        hW.cylindricalVectorIntegral (fun j => F j - G j) := by
    filter_upwards [ae_all_iff.2 hRows] with ω hω
    simp only [IsCylindricalWiener.cylindricalVectorIntegral, ← Finset.sum_sub_distrib,
      ← sub_smul, hω]
  calc
    _ = ∫ ω, ‖hW.cylindricalVectorIntegral (fun j => F j - G j) ω‖ ^ 2 ∂P := by
      apply integral_congr_ae
      filter_upwards [hVector] with ω hω
      exact congrArg (fun y : Y => ‖y‖ ^ 2) hω
    _ = _ := hW.integral_sq_norm_cylindricalVectorIntegral _

private theorem exists_evenMoment_exponent {p : ℝ} (hp : 2 ≤ p) :
    ∃ m : ℕ, 0 < m ∧ ENNReal.ofReal p ≤ ((2 * m : ℕ) : ℝ≥0∞) ∧
      2 * (m : ℝ) ≤ p + 2 := by
  let m := ⌈p / 2⌉₊
  have hm : 1 ≤ m := Nat.one_le_ceil_iff.2 (by linarith)
  have hlower : p / 2 ≤ (m : ℝ) := Nat.le_ceil _
  have hu : (m : ℝ) < p / 2 + 1 := Nat.ceil_lt_add_one (by linarith)
  have hle : p ≤ ((2 * m : ℕ) : ℝ) := by push_cast; linarith
  refine ⟨m, hm, ?_, by linarith⟩
  simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hle

/-- A real moment order at least two is bounded by the next even order. -/
theorem IsCylindricalWiener.eLpNorm_sub_cylindricalIntegration_le_sqrt_add_two
    (hW : IsCylindricalWiener 𝓕 P W) (f g : cylindricalIntervalClosure Y)
    {p : ℝ} (hp : 2 ≤ p) :
    eLpNorm (fun ω => hW.cylindricalIntegration f ω - hW.cylindricalIntegration g ω)
        (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (Real.sqrt (p + 2) * ‖f - g‖) := by
  obtain ⟨m, hm, hpm, hmp⟩ := exists_evenMoment_exponent hp
  exact (eLpNorm_le_eLpNorm_of_exponent_le hpm).trans <|
    (hW.eLpNorm_sub_cylindricalIntegration_le_sqrt f g m hm).trans <|
      ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hmp) (norm_nonneg _))

/-- At any real moment order at least two, the norm of the vector increment
is controlled by the square root of that order plus two times its trace. -/
theorem IsCylindricalWiener.eLpNorm_sub_cylindricalVectorIntegral_le_trace_add_two
    (hW : IsCylindricalWiener 𝓕 P W)
    (F G : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    {p : ℝ} (hp : 2 ≤ p) :
    eLpNorm (fun ω => hW.cylindricalVectorIntegral F ω - hW.cylindricalVectorIntegral G ω)
        (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (Real.sqrt ((p + 2) * ∑ j, ‖F j - G j‖ ^ 2)) := by
  obtain ⟨m, hm, hpm, hmp⟩ := exists_evenMoment_exponent hp
  exact (eLpNorm_le_eLpNorm_of_exponent_le hpm).trans <|
    (hW.eLpNorm_sub_cylindricalVectorIntegral_le_trace F G m hm).trans <|
      ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hmp (by positivity)))


end YangMillsGlobal
