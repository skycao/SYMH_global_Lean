module

public import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
public import YangMillsGlobal.Frozen.Analysis.HeatFlow
public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Group.Integral

/-!
# Fourier identification of the flat heat operator

The circle Gaussian has Fourier multiplier `exp (-t*n²)`. Fourier inversion and
the product structure identify the Gaussian kernel with the frozen real
Fourier-series heat flow, retaining the unnormalized period-`2π` volume.
-/

public section

namespace YangMillsGlobal

open MeasureTheory Set Complex
open scoped Topology

local instance : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

abbrev HeatCircle := AddCircle (2 * Real.pi)

/-- At period `2π`, the standard circle character has no frequency rescaling. -/
theorem heatCircle_fourier_coe (n : ℤ) (y : ℝ) :
    fourier n (y : HeatCircle) = Complex.exp ((n : ℝ) * y * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp

/-- The exact Fourier multiplier, with the unnormalized circle volume. -/
theorem integral_circleHeatKernel_fourier {t : ℝ} (ht : 0 < t) (n : ℤ) :
    (∫ z : HeatCircle, circleHeatKernel t z • fourier n z) =
      (Real.exp (-t * (n : ℝ) ^ 2) : ℂ) := by
  rw [integral_circleHeatKernel_eq_gaussianReal ht (fourier n)]
  simp_rw [heatCircle_fourier_coe]
  rw [← charFun_apply_real, ProbabilityTheory.charFun_gaussianReal]
  rw [Complex.ofReal_exp]
  congr 1
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ ht.le]
  push_cast
  ring

theorem summable_circleHeatMultiplier {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℤ => Real.exp (-t * (n : ℝ) ^ 2)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have h : Summable (fun n : ℕ => Real.exp (-t * (n : ℝ) ^ 2)) :=
    Real.summable_exp_nat_mul_of_ge (neg_lt_zero.mpr ht) (fun n => by
      exact_mod_cast (Nat.le_self_pow (by norm_num : (2 : ℕ) ≠ 0) n))
  simpa only [Int.cast_natCast, Int.cast_neg, neg_sq] using And.intro h h

theorem continuous_circleHeatKernel_fourier {t : ℝ} (ht : 0 < t) :
    Continuous (circleHeatKernel t) := by
  apply QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => circleHeatKernel t (x : HeatCircle)) := by
    apply contDiffOn_univ.mp
    exact contDiffOn_circleHeatKernel_lift.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨ht, mem_univ _⟩)
  exact hs.continuous

/-- The complex-valued kernel, for the standard circle Fourier API. -/
@[expose] noncomputable def complexCircleHeatKernel (t : ℝ) (ht : 0 < t) : C(HeatCircle, ℂ) :=
  ⟨fun z => (circleHeatKernel t z : ℂ),
    Complex.continuous_ofReal.comp (continuous_circleHeatKernel_fourier ht)⟩

theorem fourierCoeff_complexCircleHeatKernel {t : ℝ} (ht : 0 < t) (n : ℤ) :
    fourierCoeff (complexCircleHeatKernel t ht) n =
      ((2 * Real.pi)⁻¹ * Real.exp (-t * (n : ℝ) ^ 2) : ℝ) := by
  rw [fourierCoeff, AddCircle.integral_haarAddCircle]
  have heq : (fun z : HeatCircle => fourier (-n) z • complexCircleHeatKernel t ht z) =
      fun z => circleHeatKernel t z • fourier (-n) z := by
    funext z
    change fourier (-n) z * (circleHeatKernel t z : ℂ) =
      (circleHeatKernel t z : ℂ) * fourier (-n) z
    exact mul_comm _ _
  rw [heq, integral_circleHeatKernel_fourier ht]
  simp only [Int.cast_neg, neg_sq, Complex.real_smul, Complex.ofReal_mul]

/-- Fourier inversion for the circle heat kernel, with the exact `1/(2π)`
normalization. -/
theorem hasSum_circleHeatKernel_fourier {t : ℝ} (ht : 0 < t) (z : HeatCircle) :
    HasSum (fun n : ℤ =>
      (((2 * Real.pi)⁻¹ * Real.exp (-t * (n : ℝ)^2) : ℝ) : ℂ) * fourier n z)
      (circleHeatKernel t z : ℂ) := by
  have hcoeff : fourierCoeff (complexCircleHeatKernel t ht) =
      fun n : ℤ => (((2 * Real.pi)⁻¹ * Real.exp (-t * (n : ℝ)^2) : ℝ) : ℂ) :=
    funext (fourierCoeff_complexCircleHeatKernel ht)
  have hs : Summable (fourierCoeff (complexCircleHeatKernel t ht)) := by
    rw [hcoeff]
    exact Complex.summable_ofReal.mpr
      ((summable_circleHeatMultiplier ht).mul_left (2 * Real.pi)⁻¹)
  have hseries := has_pointwise_sum_fourier_series_of_summable
    (f := complexCircleHeatKernel t ht) hs z
  rw [hcoeff] at hseries
  exact hseries

/-- The two-dimensional complex Fourier character at the frozen torus period. -/
@[expose] noncomputable def torusFourier (k : Fin 2 → ℤ) : C(Torus2, ℂ) :=
  ⟨fun x => fourier (k 0) (x 0) * fourier (k 1) (x 1),
    by
      have h0 : Continuous (fun x : Torus2 => fourier (k 0) (x 0)) := by
        simpa only [Function.comp_def] using
          ((fourier (T := 2 * Real.pi) (k 0)).continuous.comp
            (show Continuous (fun x : Torus2 => x 0) from continuous_apply 0))
      have h1 : Continuous (fun x : Torus2 => fourier (k 1) (x 1)) := by
        simpa only [Function.comp_def] using
          ((fourier (T := 2 * Real.pi) (k 1)).continuous.comp
            (show Continuous (fun x : Torus2 => x 1) from continuous_apply 1))
      simpa only [Pi.mul_def] using h0.mul h1⟩

theorem torusFourier_torusProj (k : Fin 2 → ℤ) (y : Fin 2 → ℝ) :
    torusFourier k (torusProj y) =
      Complex.exp ((((k 0 : ℝ) * y 0 + (k 1 : ℝ) * y 1) : ℝ) * Complex.I) := by
  change fourier (k 0) ((y 0 : ℝ) : HeatCircle) *
    fourier (k 1) ((y 1 : ℝ) : HeatCircle) = _
  rw [heatCircle_fourier_coe, heatCircle_fourier_coe, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem torusFourier_re (k : Fin 2 → ℤ) (x : Torus2) :
    (torusFourier k x).re = Real.Angle.cos (freqAngle k x) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  rw [torusFourier_torusProj, Complex.exp_ofReal_mul_I_re]
  simp only [freqAngle, torusProj]
  rw [← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul, ← AddCircle.coe_add]
  change _ = Real.Angle.cos (((k 0 • y 0 + k 1 • y 1 : ℝ)) : Real.Angle)
  rw [Real.Angle.cos_coe]
  simp only [zsmul_eq_mul]

theorem torusFourier_im (k : Fin 2 → ℤ) (x : Torus2) :
    (torusFourier k x).im = Real.Angle.sin (freqAngle k x) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  rw [torusFourier_torusProj, Complex.exp_ofReal_mul_I_im]
  simp only [freqAngle, torusProj]
  rw [← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul, ← AddCircle.coe_add]
  change _ = Real.Angle.sin (((k 0 • y 0 + k 1 • y 1 : ℝ)) : Real.Angle)
  rw [Real.Angle.sin_coe]
  simp only [zsmul_eq_mul]

/-- The torus kernel has exactly the frozen multiplier `exp (-t |k|²)`. -/
theorem integral_torusHeatKernel_fourier {t : ℝ} (ht : 0 < t) (k : Fin 2 → ℤ) :
    (∫ x : Torus2, torusHeatKernel t x • torusFourier k x) =
      (Real.exp (-t * ((k 0 : ℝ)^2 + (k 1 : ℝ)^2)) : ℂ) := by
  let e := MeasurableEquiv.piFinTwo (fun _ => HeatCircle)
  have he : MeasurePreserving e (volume : Measure Torus2) (volume.prod volume) :=
    volume_preserving_piFinTwo (fun _ => HeatCircle)
  let f (z : HeatCircle) := circleHeatKernel t z • fourier (k 0) z
  let g (z : HeatCircle) := circleHeatKernel t z • fourier (k 1) z
  have hcomp : (fun x : Torus2 => torusHeatKernel t x • torusFourier k x) =
      fun x => f (e x).1 * g (e x).2 := by
    funext x
    simp only [f, g, e, torusHeatKernel, Fin.prod_univ_two, torusFourier,
      ContinuousMap.coe_mk, MeasurableEquiv.piFinTwo_apply, Complex.real_smul,
      Complex.ofReal_mul]
    ring
  rw [hcomp, he.integral_comp' (fun p : HeatCircle × HeatCircle => f p.1 * g p.2),
    integral_prod_mul, integral_circleHeatKernel_fourier ht, integral_circleHeatKernel_fourier ht,
    ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

/-- The multiplier in the frozen two-dimensional Fourier formula. -/
@[expose] noncomputable def flatHeatMultiplier (t : ℝ) (k : Fin 2 → ℤ) : ℝ :=
  Real.exp (-t * ((k 0 : ℝ)^2 + (k 1 : ℝ)^2))

theorem flatHeatMultiplier_eq_prod (t : ℝ) (k : Fin 2 → ℤ) :
    flatHeatMultiplier t k = Real.exp (-t * (k 0 : ℝ)^2) * Real.exp (-t * (k 1 : ℝ)^2) := by
  rw [flatHeatMultiplier, ← Real.exp_add]
  congr 1
  ring

theorem summable_flatHeatMultiplier {t : ℝ} (ht : 0 < t) :
    Summable (flatHeatMultiplier t) := by
  have hp := (summable_circleHeatMultiplier ht).mul_of_nonneg (summable_circleHeatMultiplier ht)
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have h := (piFinTwoEquiv (fun _ : Fin 2 => ℤ)).summable_iff.mpr hp
  change Summable (fun k : Fin 2 → ℤ =>
    Real.exp (-t * (k 0 : ℝ)^2) * Real.exp (-t * (k 1 : ℝ)^2)) at h
  exact h.congr (fun k => (flatHeatMultiplier_eq_prod t k).symm)

/-- The complex Fourier series of the product heat kernel. -/
theorem hasSum_torusHeatKernel_fourier {t : ℝ} (ht : 0 < t) (x : Torus2) :
    HasSum (fun k : Fin 2 → ℤ =>
      ((2 * Real.pi)⁻¹ ^ 2 * flatHeatMultiplier t k) • torusFourier k x)
      (torusHeatKernel t x : ℂ) := by
  let c := (2 * Real.pi)⁻¹
  let f (n : ℤ) : ℂ := ((c * Real.exp (-t * (n : ℝ)^2) : ℝ) : ℂ) * fourier n (x 0)
  let g (n : ℤ) : ℂ := ((c * Real.exp (-t * (n : ℝ)^2) : ℝ) : ℂ) * fourier n (x 1)
  have hf : HasSum f (circleHeatKernel t (x 0) : ℂ) := hasSum_circleHeatKernel_fourier ht (x 0)
  have hg : HasSum g (circleHeatKernel t (x 1) : ℂ) := hasSum_circleHeatKernel_fourier ht (x 1)
  have hprod := hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)
  have hp := (piFinTwoEquiv (fun _ : Fin 2 => ℤ)).hasSum_iff.mpr hprod
  have hlimit : (circleHeatKernel t (x 0) : ℂ) * (circleHeatKernel t (x 1) : ℂ) =
      (torusHeatKernel t x : ℂ) := by
    simp only [torusHeatKernel, Fin.prod_univ_two, Complex.ofReal_mul]
  rw [hlimit] at hp
  apply hp.congr_fun
  intro k
  change (c^2 * flatHeatMultiplier t k) • torusFourier k x = f (k 0) * g (k 1)
  simp only [f, g, flatHeatMultiplier_eq_prod, torusFourier, ContinuousMap.coe_mk,
    Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

/-- The real cosine form of the kernel series, retaining the full `ℤ²` index. -/
theorem hasSum_torusHeatKernel_cos {t : ℝ} (ht : 0 < t) (x : Torus2) :
    HasSum (fun k : Fin 2 → ℤ => ((2 * Real.pi)⁻¹ ^ 2 * flatHeatMultiplier t k) *
      Real.Angle.cos (freqAngle k x)) (torusHeatKernel t x) := by
  simpa only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, torusFourier_re] using
    Complex.hasSum_re (hasSum_torusHeatKernel_fourier ht x)

theorem norm_torusFourier (k : Fin 2 → ℤ) (x : Torus2) : ‖torusFourier k x‖ = 1 := by
  change ‖fourier (k 0) (x 0) * fourier (k 1) (x 1)‖ = 1
  rw [norm_mul]
  simp only [fourier_apply, Circle.norm_coe, one_mul]

theorem continuous_freqCos (k : Fin 2 → ℤ) :
    Continuous (fun x : Torus2 => Real.Angle.cos (freqAngle k x)) := by
  simpa only [Function.comp_def, torusFourier_re] using
    Complex.continuous_re.comp (torusFourier k).continuous

theorem continuous_freqSin (k : Fin 2 → ℤ) :
    Continuous (fun x : Torus2 => Real.Angle.sin (freqAngle k x)) := by
  simpa only [Function.comp_def, torusFourier_im] using
    Complex.continuous_im.comp (torusFourier k).continuous

theorem abs_freqCos_le_one (k : Fin 2 → ℤ) (x : Torus2) :
    |Real.Angle.cos (freqAngle k x)| ≤ 1 := by
  rw [← torusFourier_re]
  exact (Complex.abs_re_le_norm _).trans_eq (norm_torusFourier k x)

/-- A scalar term of the absolutely convergent real kernel series. -/
@[expose] noncomputable def flatHeatCosTerm (t : ℝ) (k : Fin 2 → ℤ) (x : Torus2) : ℝ :=
  ((2 * Real.pi)⁻¹ ^ 2 * flatHeatMultiplier t k) * Real.Angle.cos (freqAngle k x)

theorem continuous_flatHeatCosTerm (t : ℝ) (k : Fin 2 → ℤ) :
    Continuous (flatHeatCosTerm t k) :=
  (continuous_freqCos k).const_mul _

theorem abs_flatHeatCosTerm_le (t : ℝ) (k : Fin 2 → ℤ) (x : Torus2) :
    |flatHeatCosTerm t k x| ≤ (2 * Real.pi)⁻¹ ^ 2 * flatHeatMultiplier t k := by
  have hcoeff : 0 ≤ (2 * Real.pi)⁻¹ ^ 2 * flatHeatMultiplier t k :=
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  rw [flatHeatCosTerm, abs_mul, abs_of_nonneg hcoeff]
  exact (mul_le_mul_of_nonneg_left (abs_freqCos_le_one k x) hcoeff).trans_eq (mul_one _)

section RepresentedData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem freqAngle_sub (k : Fin 2 → ℤ) (x y : Torus2) :
    freqAngle k (x-y) = freqAngle k x - freqAngle k y := by
  simp only [freqAngle, Pi.sub_apply, smul_sub]
  abel

theorem freqCos_sub (k : Fin 2 → ℤ) (x y : Torus2) :
    Real.Angle.cos (freqAngle k (x-y)) =
      Real.Angle.cos (freqAngle k x) * Real.Angle.cos (freqAngle k y) +
      Real.Angle.sin (freqAngle k x) * Real.Angle.sin (freqAngle k y) := by
  rw [freqAngle_sub, sub_eq_add_neg, Real.Angle.cos_add, Real.Angle.cos_neg, Real.Angle.sin_neg]
  ring

theorem flatHeatOperator_apply_pos_sub {t : ℝ} (ht : 0 < t) (f : C(Torus2, E)) (x : Torus2) :
    flatHeatOperator t f x = ∫ y, torusHeatKernel t (x - y) • f y := by
  rw [flatHeatOperator_apply_pos ht]
  simpa only [torusConvolution, torusHeatJet_value] using
    (torusConvolution_eq_integral_sub (torusHeatJet ⟨t, ht⟩).1.1 f x)

/-- The kernel series can be integrated term by term against continuous
Banach-valued data. -/
theorem hasSum_flatHeatOperator_integral {t : ℝ} (ht : 0 < t)
    (f : C(Torus2, E)) (x : Torus2) :
    HasSum (fun k : Fin 2 → ℤ => ∫ y, flatHeatCosTerm t k (x - y) • f y)
      (flatHeatOperator t f x) := by
  let F (k : Fin 2 → ℤ) (y : Torus2) := flatHeatCosTerm t k (x - y) • f y
  have hFcont (k : Fin 2 → ℤ) : Continuous (F k) := by
    simpa only [F, Function.comp_def, Pi.smul_def', Pi.sub_def, id_eq] using
      ((continuous_flatHeatCosTerm t k).comp (continuous_const.sub continuous_id)).smul f.continuous
  have hFint (k : Fin 2 → ℤ) : Integrable (F k) :=
    (hFcont k).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hbound (k : Fin 2 → ℤ) : (∫ y, ‖F k y‖) ≤
      ((2 * Real.pi)⁻¹ ^ 2 * flatHeatMultiplier t k) * ∫ y, ‖f y‖ := by
    rw [← integral_const_mul]
    apply integral_mono (hFint k).norm
      ((f.continuous.norm.const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _))
    intro y
    change ‖flatHeatCosTerm t k (x-y) • f y‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_flatHeatCosTerm_le t k (x-y)) (norm_nonneg _)
  have hsumNorm : Summable (fun k : Fin 2 → ℤ => ∫ y, ‖F k y‖) :=
    (((summable_flatHeatMultiplier ht).mul_left ((2 * Real.pi)⁻¹ ^ 2)).mul_right
      (∫ y, ‖f y‖)).of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hbound
  have hsum := hasSum_integral_of_summable_integral_norm hFint hsumNorm
  have hpoint (y : Torus2) : (∑' k : Fin 2 → ℤ, F k y) = torusHeatKernel t (x-y) • f y :=
    ((hasSum_torusHeatKernel_cos ht (x-y)).smul_const (f y)).tsum_eq
  simp_rw [hpoint] at hsum
  rw [← flatHeatOperator_apply_pos_sub ht f x] at hsum
  exact hsum

omit [CompleteSpace E] in
theorem integral_freqCos_sub_smul (k : Fin 2 → ℤ) (f : C(Torus2, E)) (x : Torus2) :
    (∫ y, Real.Angle.cos (freqAngle k (x-y)) • f y) =
      Real.Angle.cos (freqAngle k x) • (∫ y, Real.Angle.cos (freqAngle k y) • f y) +
      Real.Angle.sin (freqAngle k x) • (∫ y, Real.Angle.sin (freqAngle k y) • f y) := by
  have hc : Integrable (fun y => Real.Angle.cos (freqAngle k y) • f y) :=
    ((continuous_freqCos k).smul f.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hs : Integrable (fun y => Real.Angle.sin (freqAngle k y) • f y) :=
    ((continuous_freqSin k).smul f.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hci : Integrable (fun y => Real.Angle.cos (freqAngle k x) •
      (Real.Angle.cos (freqAngle k y) • f y)) := by
    simpa only [Pi.smul_def] using Integrable.smul (Real.Angle.cos (freqAngle k x)) hc
  have hsi : Integrable (fun y => Real.Angle.sin (freqAngle k x) •
      (Real.Angle.sin (freqAngle k y) • f y)) := by
    simpa only [Pi.smul_def] using Integrable.smul (Real.Angle.sin (freqAngle k x)) hs
  simp_rw [freqCos_sub, add_smul, mul_smul]
  rw [integral_add hci hsi, integral_smul, integral_smul]

omit [CompleteSpace E] in
theorem integral_flatHeatCosTerm_smul (t : ℝ) (k : Fin 2 → ℤ)
    (f : C(Torus2, E)) (u : TestDual E) (hu : IsRepresentedBy u f) (x : Torus2) :
    (∫ y, flatHeatCosTerm t k (x-y) • f y) =
      ((2 * Real.pi)⁻¹ ^ 2 * flatHeatMultiplier t k) •
        (Real.Angle.cos (freqAngle k x) • u (trigCos k) +
          Real.Angle.sin (freqAngle k x) • u (trigSin k)) := by
  have hc : u (trigCos k) = ∫ y, Real.Angle.cos (freqAngle k y) • f y := hu (trigCos k)
  have hs : u (trigSin k) = ∫ y, Real.Angle.sin (freqAngle k y) • f y := hu (trigSin k)
  simp_rw [flatHeatCosTerm, mul_smul]
  rw [integral_smul, integral_smul, integral_freqCos_sub_smul, ← hc, ← hs]

/-- On continuous represented data the frozen Fourier heat flow is exactly the
mass-one Gaussian heat operator, with the frozen `(2π)⁻²` normalization. -/
theorem heatFlow_eq_flatHeatOperator_of_isRepresentedBy {t : ℝ} (ht : 0 < t)
    (f : C(Torus2, E)) (u : TestDual E) (hu : IsRepresentedBy u f) (x : Torus2) :
    heatFlow t u x = flatHeatOperator t f x := by
  have hsum := (hasSum_flatHeatOperator_integral ht f x).congr_fun
    (fun k => (integral_flatHeatCosTerm_smul t k f u hu x).symm)
  calc
    heatFlow t u x = ∑' k : Fin 2 → ℤ,
        ((2 * Real.pi)⁻¹ ^ 2 * flatHeatMultiplier t k) •
          (Real.Angle.cos (freqAngle k x) • u (trigCos k) +
            Real.Angle.sin (freqAngle k x) • u (trigSin k)) := by
      rw [heatFlow, ← tsum_const_smul'']
      simp only [smul_smul, flatHeatMultiplier]
    _ = flatHeatOperator t f x := hsum.tsum_eq

end RepresentedData

end YangMillsGlobal

end
