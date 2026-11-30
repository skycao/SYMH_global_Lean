/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Analysis.TrigCos
public import YangMillsGlobal.Frozen.Analysis.TrigSin
public import YangMillsGlobal.Frozen.Setting.TorusPartial
public import YangMillsGlobal.Gauge.GaugeActionApproximation

import YangMillsGlobal.YMFlow.TorusCalculus
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries

/-!
# Fourier coefficients of smooth test functions (internal, issue #99)

Internal proof support for the negative Hölder spaces defined at L3413–3415.

* `testPartial j φ`: the partial derivative `∂ⱼ φ` as a test function.
* `torusPartial_trigCos`, `torusPartial_trigSin`: `∂ⱼ cos(k·x) = -kⱼ sin(k·x)`,
  `∂ⱼ sin(k·x) = kⱼ cos(k·x)`.
* Exact coefficient relations under `∂ⱼ` and their iteration.
* `exists_one_add_abs_pow_mul_abs_integral_trig_le`: rapid decay of the coefficients.
* Fourier convergence in every finite-order test seminorm and separation of
  distributions by their trigonometric coefficients.
* Uniform order-six test pairing for finite negative Hölder norms with exponent
  in `[-2, 0)`.
-/

public section

open MeasureTheory

namespace YangMillsGlobal

/-! ### Derivatives of the Fourier modes -/

private theorem fourierDensity_torusProj_add_single (y : Fin 2 → ℝ) (j : Fin 2) (t : ℝ) :
    torusProj (y + t • Pi.single j 1) =
      torusProj y + Pi.single j (t : AddCircle (2 * Real.pi)) := by
  ext i
  by_cases hij : i = j
  · subst i
    simp [torusProj]
  · simp [torusProj, hij]

private theorem fourierDensity_trigCos_torusProj (k : Fin 2 → ℤ) (y : Fin 2 → ℝ) :
    (trigCos k : Torus2 → ℝ) (torusProj y) =
      Real.cos ((k 0 : ℝ) * y 0 + (k 1 : ℝ) * y 1) := by
  change Real.Angle.cos (freqAngle k (torusProj y)) = _
  simp only [freqAngle, torusProj]
  rw [← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul, ← AddCircle.coe_add]
  change Real.Angle.cos ((k 0 • y 0 + k 1 • y 1 : ℝ) : Real.Angle) = _
  rw [Real.Angle.cos_coe]
  simp [zsmul_eq_mul]

private theorem fourierDensity_trigSin_torusProj (k : Fin 2 → ℤ) (y : Fin 2 → ℝ) :
    (trigSin k : Torus2 → ℝ) (torusProj y) =
      Real.sin ((k 0 : ℝ) * y 0 + (k 1 : ℝ) * y 1) := by
  change Real.Angle.sin (freqAngle k (torusProj y)) = _
  simp only [freqAngle, torusProj]
  rw [← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul, ← AddCircle.coe_add]
  change Real.Angle.sin ((k 0 • y 0 + k 1 • y 1 : ℝ) : Real.Angle) = _
  rw [Real.Angle.sin_coe]
  simp [zsmul_eq_mul]

private theorem fourierDensity_freq_line (k : Fin 2 → ℤ) (y : Fin 2 → ℝ) (j : Fin 2)
    (t : ℝ) :
    (k 0 : ℝ) * ((y + t • Pi.single j (1 : ℝ) : Fin 2 → ℝ) 0) +
        (k 1 : ℝ) * ((y + t • Pi.single j (1 : ℝ) : Fin 2 → ℝ) 1) =
      (k 0 : ℝ) * y 0 + (k 1 : ℝ) * y 1 + (k j : ℝ) * t := by
  fin_cases j <;> simp <;> ring

/-- `∂ⱼ cos(k·x) = -kⱼ sin(k·x)`. -/
theorem torusPartial_trigCos (j : Fin 2) (k : Fin 2 → ℤ) (x : Torus2) :
    torusPartial j (trigCos k : Torus2 → ℝ) x =
      -((k j : ℝ) * (trigSin k : Torus2 → ℝ) x) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hline : (fun t : ℝ => (trigCos k : Torus2 → ℝ)
      (torusProj y + Pi.single j (t : AddCircle (2 * Real.pi)))) =
      fun t => Real.cos ((k 0 : ℝ) * y 0 + (k 1 : ℝ) * y 1 + (k j : ℝ) * t) := by
    funext t
    rw [← fourierDensity_torusProj_add_single, fourierDensity_trigCos_torusProj,
      fourierDensity_freq_line]
  have hd : HasDerivAt
      (fun t : ℝ => Real.cos ((k 0 : ℝ) * y 0 + (k 1 : ℝ) * y 1 + (k j : ℝ) * t))
      (-Real.sin ((k 0 : ℝ) * y 0 + (k 1 : ℝ) * y 1) * (k j : ℝ)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (k j : ℝ)).const_add
      ((k 0 : ℝ) * y 0 + (k 1 : ℝ) * y 1)).cos
  change deriv (fun t : ℝ => (trigCos k : Torus2 → ℝ)
    (torusProj y + Pi.single j (t : AddCircle (2 * Real.pi)))) 0 = _
  rw [hline, hd.deriv, fourierDensity_trigSin_torusProj]
  ring

/-- `∂ⱼ sin(k·x) = kⱼ cos(k·x)`. -/
theorem torusPartial_trigSin (j : Fin 2) (k : Fin 2 → ℤ) (x : Torus2) :
    torusPartial j (trigSin k : Torus2 → ℝ) x = (k j : ℝ) * (trigCos k : Torus2 → ℝ) x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hline : (fun t : ℝ => (trigSin k : Torus2 → ℝ)
      (torusProj y + Pi.single j (t : AddCircle (2 * Real.pi)))) =
      fun t => Real.sin ((k 0 : ℝ) * y 0 + (k 1 : ℝ) * y 1 + (k j : ℝ) * t) := by
    funext t
    rw [← fourierDensity_torusProj_add_single, fourierDensity_trigSin_torusProj,
      fourierDensity_freq_line]
  have hd : HasDerivAt
      (fun t : ℝ => Real.sin ((k 0 : ℝ) * y 0 + (k 1 : ℝ) * y 1 + (k j : ℝ) * t))
      (Real.cos ((k 0 : ℝ) * y 0 + (k 1 : ℝ) * y 1) * (k j : ℝ)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (k j : ℝ)).const_add
      ((k 0 : ℝ) * y 0 + (k 1 : ℝ) * y 1)).sin
  change deriv (fun t : ℝ => (trigSin k : Torus2 → ℝ)
    (torusProj y + Pi.single j (t : AddCircle (2 * Real.pi)))) 0 = _
  rw [hline, hd.deriv, fourierDensity_trigCos_torusProj]
  ring

/-! ### The partial derivative as a test function -/

private theorem fourierDensity_contDiff_one (φ : testFunctions) :
    ContDiff ℝ 1 ((φ : Torus2 → ℝ) ∘ torusProj) :=
  (show ContDiff ℝ (⊤ : ℕ∞) ((φ : Torus2 → ℝ) ∘ torusProj) from φ.2).of_le
    (by exact_mod_cast le_top)

/-- The partial derivative `∂ⱼ φ` of a test function, as a test function. -/
@[expose] noncomputable def testPartial (j : Fin 2) (φ : testFunctions) : testFunctions :=
  ⟨torusPartial j (φ : Torus2 → ℝ), by
    have hφ : ContDiff ℝ (⊤ : ℕ∞) ((φ : Torus2 → ℝ) ∘ torusProj) := φ.2
    change ContDiff ℝ (⊤ : ℕ∞) (torusPartial j (φ : Torus2 → ℝ) ∘ torusProj)
    rw [show torusPartial j (φ : Torus2 → ℝ) ∘ torusProj =
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘
          fderiv ℝ ((φ : Torus2 → ℝ) ∘ torusProj) from
      funext fun y => torusPartial_torusProj (hφ.differentiable (by simp) y) j]
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).contDiff.comp
      (hφ.fderiv_right (m := (⊤ : ℕ∞)) (by exact_mod_cast le_top))⟩

theorem testPartial_apply (j : Fin 2) (φ : testFunctions) (x : Torus2) :
    (testPartial j φ : Torus2 → ℝ) x = torusPartial j (φ : Torus2 → ℝ) x := rfl

/-! ### Coefficient relations -/

/-- `a_k(∂ⱼ φ) = kⱼ b_k(φ)`. -/
theorem integral_trigCos_mul_testPartial (j : Fin 2) (k : Fin 2 → ℤ) (φ : testFunctions) :
    ∫ x, (trigCos k : Torus2 → ℝ) x * (testPartial j φ : Torus2 → ℝ) x =
      (k j : ℝ) * ∫ x, (trigSin k : Torus2 → ℝ) x * (φ : Torus2 → ℝ) x := by
  have h := integral_torusPartial_smul_eq_neg (E := ℝ)
    (fourierDensity_contDiff_one (trigCos k)) (fourierDensity_contDiff_one φ) j
  simp only [smul_eq_mul, torusPartial_trigCos] at h
  have key : (∫ x, -((k j : ℝ) * (trigSin k : Torus2 → ℝ) x) * (φ : Torus2 → ℝ) x) =
      -((k j : ℝ) * ∫ x, (trigSin k : Torus2 → ℝ) x * (φ : Torus2 → ℝ) x) := by
    rw [← integral_const_mul, ← integral_neg]
    congr 1
    funext x
    ring
  change (∫ x, (trigCos k : Torus2 → ℝ) x * torusPartial j (φ : Torus2 → ℝ) x) = _
  linarith

/-- `b_k(∂ⱼ φ) = -kⱼ a_k(φ)`. -/
theorem integral_trigSin_mul_testPartial (j : Fin 2) (k : Fin 2 → ℤ) (φ : testFunctions) :
    ∫ x, (trigSin k : Torus2 → ℝ) x * (testPartial j φ : Torus2 → ℝ) x =
      -((k j : ℝ) * ∫ x, (trigCos k : Torus2 → ℝ) x * (φ : Torus2 → ℝ) x) := by
  have h := integral_torusPartial_smul_eq_neg (E := ℝ)
    (fourierDensity_contDiff_one (trigSin k)) (fourierDensity_contDiff_one φ) j
  simp only [smul_eq_mul, torusPartial_trigSin] at h
  have key : (∫ x, (k j : ℝ) * (trigCos k : Torus2 → ℝ) x * (φ : Torus2 → ℝ) x) =
      (k j : ℝ) * ∫ x, (trigCos k : Torus2 → ℝ) x * (φ : Torus2 → ℝ) x := by
    rw [← integral_const_mul]
    congr 1
    funext x
    ring
  change (∫ x, (trigSin k : Torus2 → ℝ) x * torusPartial j (φ : Torus2 → ℝ) x) = _
  linarith

/-- Iterated relation: `|a_k(∂ⱼⁿφ)| + |b_k(∂ⱼⁿφ)| = |kⱼ|ⁿ (|a_k(φ)| + |b_k(φ)|)`. -/
theorem abs_integral_trig_mul_iterate_testPartial (j : Fin 2) (k : Fin 2 → ℤ) (n : ℕ)
    (φ : testFunctions) :
    |∫ x, (trigCos k : Torus2 → ℝ) x * ((testPartial j)^[n] φ : Torus2 → ℝ) x| +
        |∫ x, (trigSin k : Torus2 → ℝ) x * ((testPartial j)^[n] φ : Torus2 → ℝ) x| =
      |(k j : ℝ)| ^ n *
        (|∫ x, (trigCos k : Torus2 → ℝ) x * (φ : Torus2 → ℝ) x| +
          |∫ x, (trigSin k : Torus2 → ℝ) x * (φ : Torus2 → ℝ) x|) := by
  induction n with
  | zero => simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
  | succ n ih =>
    rw [Function.iterate_succ_apply', integral_trigCos_mul_testPartial,
      integral_trigSin_mul_testPartial, abs_neg, abs_mul, abs_mul, pow_succ,
      mul_comm (|(k j : ℝ)| ^ n), mul_assoc, ← ih]
    ring

/-! ### Rapid decay -/

/-- Order-zero coefficient bound against a mode of `C⁰` norm at most one. -/
private theorem fourierDensity_abs_integral_mul_le (χ ψ : testFunctions)
    (hχ : cNorm 0 (χ : Torus2 → ℝ) ≤ 1) :
    |∫ x, (χ : Torus2 → ℝ) x * (ψ : Torus2 → ℝ) x| ≤ ∫ x, |(ψ : Torus2 → ℝ) x| := by
  have hψ := integrable_of_continuous_torus (continuous_testFunction ψ)
  have h := (isRepresentedBy_integralTestDual _ hψ).norm_apply_le hψ χ
  rw [integralTestDual_apply] at h
  simp only [smul_eq_mul, Real.norm_eq_abs] at h
  exact h.trans (mul_le_of_le_one_right (integral_nonneg fun _ => abs_nonneg _) hχ)

/-- Reduction to the coordinate of maximal absolute frequency (covers `k = 0`). -/
private theorem fourierDensity_one_add_pow_mul_le {a b c B : ℝ} (M : ℕ) (hc : 0 ≤ c)
    (h0 : c ≤ B) (ha : |a| ^ M * c ≤ B) (hb : |b| ^ M * c ≤ B) :
    (1 + |a| + |b|) ^ M * c ≤ 3 ^ M * B := by
  have hA : 1 + |a| + |b| ≤ 3 * max 1 (max |a| |b|) := by
    have h1 := le_max_left (1 : ℝ) (max |a| |b|)
    have h2 := le_max_right (1 : ℝ) (max |a| |b|)
    have h3 := le_max_left |a| |b|
    have h4 := le_max_right |a| |b|
    linarith
  have hAc : max 1 (max |a| |b|) ^ M * c ≤ B := by
    rcases max_choice (1 : ℝ) (max |a| |b|) with h | h
    · rw [h, one_pow, one_mul]
      exact h0
    · rw [h]
      rcases max_choice |a| |b| with h' | h'
      · rw [h']
        exact ha
      · rw [h']
        exact hb
  calc (1 + |a| + |b|) ^ M * c ≤ (3 * max 1 (max |a| |b|)) ^ M * c :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hA M) hc
    _ = 3 ^ M * (max 1 (max |a| |b|) ^ M * c) := by rw [mul_pow, mul_assoc]
    _ ≤ 3 ^ M * B := mul_le_mul_of_nonneg_left hAc (by positivity)

/-- Rapid decay of the Fourier coefficients of a smooth test function. -/
theorem exists_one_add_abs_pow_mul_abs_integral_trig_le (φ : testFunctions) (M : ℕ) :
    ∃ C : ℝ, ∀ k : Fin 2 → ℤ,
      (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ M *
          (|∫ x, (trigCos k : Torus2 → ℝ) x * (φ : Torus2 → ℝ) x| +
            |∫ x, (trigSin k : Torus2 → ℝ) x * (φ : Torus2 → ℝ) x|) ≤ C := by
  refine ⟨3 ^ M * (2 * ((∫ x, |(φ : Torus2 → ℝ) x|) +
      (∫ x, |((testPartial 0)^[M] φ : Torus2 → ℝ) x|) +
      ∫ x, |((testPartial 1)^[M] φ : Torus2 → ℝ) x|)), fun k => ?_⟩
  have hI (ψ : testFunctions) : 0 ≤ ∫ x, |(ψ : Torus2 → ℝ) x| :=
    integral_nonneg fun _ => abs_nonneg _
  have hc (ψ : testFunctions) :
      |∫ x, (trigCos k : Torus2 → ℝ) x * (ψ : Torus2 → ℝ) x| +
          |∫ x, (trigSin k : Torus2 → ℝ) x * (ψ : Torus2 → ℝ) x| ≤
        2 * ∫ x, |(ψ : Torus2 → ℝ) x| := by
    have h1 := fourierDensity_abs_integral_mul_le (trigCos k) ψ
      (by simpa using cNorm_trigCos_le 0 k)
    have h2 := fourierDensity_abs_integral_mul_le (trigSin k) ψ
      (by simpa using cNorm_trigSin_le 0 k)
    linarith
  have i0 := hI φ
  have i1 := hI ((testPartial 0)^[M] φ)
  have i2 := hI ((testPartial 1)^[M] φ)
  refine fourierDensity_one_add_pow_mul_le M (by positivity) ?_ ?_ ?_
  · linarith [hc φ]
  · rw [← abs_integral_trig_mul_iterate_testPartial 0 k M φ]
    linarith [hc ((testPartial 0)^[M] φ)]
  · rw [← abs_integral_trig_mul_iterate_testPartial 1 k M φ]
    linarith [hc ((testPartial 1)^[M] φ)]

/-! ### The real Fourier series of a smooth test function -/

section FourierSeries

open Filter Topology

/-- The real cosine coefficient `a_k(φ) = ∫ cos(k·x) φ(x) dx`. -/
@[expose] noncomputable def testCosCoeff (φ : testFunctions) (k : Fin 2 → ℤ) : ℝ :=
  ∫ x, (trigCos k : Torus2 → ℝ) x * (φ : Torus2 → ℝ) x

/-- The real sine coefficient `b_k(φ) = ∫ sin(k·x) φ(x) dx`. -/
@[expose] noncomputable def testSinCoeff (φ : testFunctions) (k : Fin 2 → ℤ) : ℝ :=
  ∫ x, (trigSin k : Torus2 → ℝ) x * (φ : Torus2 → ℝ) x

/-- The `k`-th term `(2π)⁻² (a_k(φ) cos(k·x) + b_k(φ) sin(k·x))` of the real Fourier series,
normalized as the frozen `heatFlow` at time zero. -/
@[expose] noncomputable def testFourierTerm (φ : testFunctions) (k : Fin 2 → ℤ) :
    testFunctions :=
  (2 * Real.pi)⁻¹ ^ 2 • (testCosCoeff φ k • trigCos k + testSinCoeff φ k • trigSin k)

theorem testFourierTerm_apply (φ : testFunctions) (k : Fin 2 → ℤ) (x : Torus2) :
    (testFourierTerm φ k : Torus2 → ℝ) x = (2 * Real.pi)⁻¹ ^ 2 *
      (testCosCoeff φ k * (trigCos k : Torus2 → ℝ) x +
        testSinCoeff φ k * (trigSin k : Torus2 → ℝ) x) := rfl

theorem testFourierTerm_comp_torusProj (φ : testFunctions) (k : Fin 2 → ℤ) :
    (testFourierTerm φ k : Torus2 → ℝ) ∘ torusProj = (2 * Real.pi)⁻¹ ^ 2 •
      (testCosCoeff φ k • ((trigCos k : Torus2 → ℝ) ∘ torusProj) +
        testSinCoeff φ k • ((trigSin k : Torus2 → ℝ) ∘ torusProj)) := rfl

private theorem fourierDensity_trigCos_apply (k : Fin 2 → ℤ) (x : Torus2) :
    (trigCos k : Torus2 → ℝ) x = Real.Angle.cos (freqAngle k x) := rfl

private theorem fourierDensity_trigSin_apply (k : Fin 2 → ℤ) (x : Torus2) :
    (trigSin k : Torus2 → ℝ) x = Real.Angle.sin (freqAngle k x) := rfl

private theorem fourierDensity_abs_trigCos_le_one (k : Fin 2 → ℤ) (x : Torus2) :
    |(trigCos k : Torus2 → ℝ) x| ≤ 1 := by
  have h := norm_testFunction_le_cNorm_zero (trigCos k) x
  rw [Real.norm_eq_abs] at h
  exact h.trans (by simpa using cNorm_trigCos_le 0 k)

private theorem fourierDensity_abs_trigSin_le_one (k : Fin 2 → ℤ) (x : Torus2) :
    |(trigSin k : Torus2 → ℝ) x| ≤ 1 := by
  have h := norm_testFunction_le_cNorm_zero (trigSin k) x
  rw [Real.norm_eq_abs] at h
  exact h.trans (by simpa using cNorm_trigSin_le 0 k)

private theorem fourierDensity_contDiff_lift (ψ : testFunctions) (n : ℕ) :
    ContDiff ℝ n ((ψ : Torus2 → ℝ) ∘ torusProj) :=
  (show ContDiff ℝ (⊤ : ℕ∞) ((ψ : Torus2 → ℝ) ∘ torusProj) from ψ.2).of_le
    (by exact_mod_cast le_top)

/-- Pointwise bound for one Fourier term. -/
theorem abs_testFourierTerm_le (φ : testFunctions) (k : Fin 2 → ℤ) (x : Torus2) :
    |(testFourierTerm φ k : Torus2 → ℝ) x| ≤
      (2 * Real.pi)⁻¹ ^ 2 * (|testCosCoeff φ k| + |testSinCoeff φ k|) := by
  have hc := fourierDensity_abs_trigCos_le_one k x
  have hs := fourierDensity_abs_trigSin_le_one k x
  rw [testFourierTerm_apply, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹ ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc |testCosCoeff φ k * (trigCos k : Torus2 → ℝ) x +
          testSinCoeff φ k * (trigSin k : Torus2 → ℝ) x|
      ≤ |testCosCoeff φ k * (trigCos k : Torus2 → ℝ) x| +
          |testSinCoeff φ k * (trigSin k : Torus2 → ℝ) x| := abs_add_le _ _
    _ = |testCosCoeff φ k| * |(trigCos k : Torus2 → ℝ) x| +
          |testSinCoeff φ k| * |(trigSin k : Torus2 → ℝ) x| := by rw [abs_mul, abs_mul]
    _ ≤ |testCosCoeff φ k| * 1 + |testSinCoeff φ k| * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hc (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hs (abs_nonneg _))
    _ = |testCosCoeff φ k| + |testSinCoeff φ k| := by ring

/-- Derivative bound for one lifted Fourier term. -/
theorem norm_iteratedFDeriv_testFourierTerm_comp_le (φ : testFunctions) (k : Fin 2 → ℤ)
    (j : ℕ) (y : Fin 2 → ℝ) :
    ‖iteratedFDeriv ℝ j ((testFourierTerm φ k : Torus2 → ℝ) ∘ torusProj) y‖ ≤
      (2 * Real.pi)⁻¹ ^ 2 * ((|testCosCoeff φ k| + |testSinCoeff φ k|) *
        (|(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ j) := by
  have hC : ContDiff ℝ j ((trigCos k : Torus2 → ℝ) ∘ torusProj) :=
    fourierDensity_contDiff_lift _ j
  have hS : ContDiff ℝ j ((trigSin k : Torus2 → ℝ) ∘ torusProj) :=
    fourierDensity_contDiff_lift _ j
  have haC : ContDiff ℝ j (testCosCoeff φ k • ((trigCos k : Torus2 → ℝ) ∘ torusProj)) :=
    hC.const_smul (testCosCoeff φ k)
  have hbS : ContDiff ℝ j (testSinCoeff φ k • ((trigSin k : Torus2 → ℝ) ∘ torusProj)) :=
    hS.const_smul (testSinCoeff φ k)
  have hsum : ContDiff ℝ j (testCosCoeff φ k • ((trigCos k : Torus2 → ℝ) ∘ torusProj) +
      testSinCoeff φ k • ((trigSin k : Torus2 → ℝ) ∘ torusProj)) := haC.add hbS
  have hDC := norm_iteratedFDeriv_trigCos_comp_le k j y
  have hDS := norm_iteratedFDeriv_trigSin_comp_le k j y
  rw [testFourierTerm_comp_torusProj, iteratedFDeriv_const_smul_apply hsum.contDiffAt,
    iteratedFDeriv_add_apply haC.contDiffAt hbS.contDiffAt,
    iteratedFDeriv_const_smul_apply hC.contDiffAt,
    iteratedFDeriv_const_smul_apply hS.contDiffAt, norm_smul,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ ^ 2)]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hDC (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hDS (abs_nonneg _))

/-! Summable product weight on `ℤ²`. -/

private theorem fourierDensity_summable_nat :
    Summable fun n : ℕ => ((1 + (n : ℝ)) ^ 2)⁻¹ := by
  refine ((summable_nat_add_iff 1).mpr
    (Real.summable_nat_pow_inv.mpr one_lt_two)).congr fun n => ?_
  simp only [Nat.cast_add, Nat.cast_one]
  rw [add_comm]

private theorem fourierDensity_summable_int :
    Summable fun n : ℤ => ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa only [Int.cast_natCast, Nat.abs_cast] using fourierDensity_summable_nat
  · simpa only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]
      using fourierDensity_summable_nat

private theorem fourierDensity_summable_weight :
    Summable fun k : Fin 2 → ℤ =>
      ((1 + |(k 0 : ℝ)|) ^ 2)⁻¹ * ((1 + |(k 1 : ℝ)|) ^ 2)⁻¹ := by
  have h1 := fourierDensity_summable_int
  have hp := h1.mul_of_nonneg h1
    (fun n => inv_nonneg.2 (pow_nonneg (by positivity) 2))
    (fun n => inv_nonneg.2 (pow_nonneg (by positivity) 2))
  exact (hp.comp_injective (finTwoArrowEquiv ℤ).injective).congr fun k => rfl

private theorem fourierDensity_pow_mul_le_weight {a b c C : ℝ} (m : ℕ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (h : (1 + a + b) ^ (m + 4) * c ≤ C) :
    c * (1 + a + b) ^ m ≤ C * (((1 + a) ^ 2)⁻¹ * ((1 + b) ^ 2)⁻¹) := by
  have hQ : 0 < (1 + a) ^ 2 * (1 + b) ^ 2 :=
    mul_pos (pow_pos (by linarith) 2) (pow_pos (by linarith) 2)
  have h2 : (1 + a) * (1 + b) ≤ (1 + a + b) ^ 2 := by
    nlinarith [mul_nonneg ha hb, sq_nonneg a, sq_nonneg b]
  have hQP : (1 + a) ^ 2 * (1 + b) ^ 2 ≤ (1 + a + b) ^ 4 :=
    calc (1 + a) ^ 2 * (1 + b) ^ 2 = ((1 + a) * (1 + b)) ^ 2 := by ring
      _ ≤ ((1 + a + b) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) h2 2
      _ = (1 + a + b) ^ 4 := by ring
  rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ hQ]
  calc c * (1 + a + b) ^ m * ((1 + a) ^ 2 * (1 + b) ^ 2)
      ≤ c * (1 + a + b) ^ m * (1 + a + b) ^ 4 :=
        mul_le_mul_of_nonneg_left hQP (mul_nonneg hc (pow_nonneg (by linarith) m))
    _ = (1 + a + b) ^ (m + 4) * c := by ring
    _ ≤ C := h

/-- Polynomially weighted coefficients of a test function are summable over `ℤ²`. -/
theorem summable_abs_testCoeff_mul_pow (φ : testFunctions) (m : ℕ) :
    Summable fun k : Fin 2 → ℤ => (|testCosCoeff φ k| + |testSinCoeff φ k|) *
      (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m := by
  obtain ⟨C, hC⟩ := exists_one_add_abs_pow_mul_abs_integral_trig_le φ (m + 4)
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (fourierDensity_summable_weight.mul_left C)
  exact fourierDensity_pow_mul_le_weight m (abs_nonneg _) (abs_nonneg _) (by positivity) (hC k)

/-- Uniform majorant for all lifted derivatives of order `≤ m` of the `k`-th term. -/
@[expose] noncomputable def testFourierMajorant (φ : testFunctions) (m : ℕ)
    (k : Fin 2 → ℤ) : ℝ :=
  (2 * Real.pi)⁻¹ ^ 2 * ((|testCosCoeff φ k| + |testSinCoeff φ k|) *
    (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m)

theorem summable_testFourierMajorant (φ : testFunctions) (m : ℕ) :
    Summable (testFourierMajorant φ m) :=
  (summable_abs_testCoeff_mul_pow φ m).mul_left _

theorem testFourierMajorant_nonneg (φ : testFunctions) (m : ℕ) (k : Fin 2 → ℤ) :
    0 ≤ testFourierMajorant φ m k := by
  unfold testFourierMajorant
  positivity

theorem norm_iteratedFDeriv_testFourierTerm_comp_le_majorant (φ : testFunctions) {m j : ℕ}
    (hj : j ≤ m) (k : Fin 2 → ℤ) (y : Fin 2 → ℝ) :
    ‖iteratedFDeriv ℝ j ((testFourierTerm φ k : Torus2 → ℝ) ∘ torusProj) y‖ ≤
      testFourierMajorant φ m k := by
  refine (norm_iteratedFDeriv_testFourierTerm_comp_le φ k j y).trans ?_
  unfold testFourierMajorant
  have hK : |(k 0 : ℝ)| + |(k 1 : ℝ)| ≤ 1 + |(k 0 : ℝ)| + |(k 1 : ℝ)| := by linarith
  have hP : 1 ≤ 1 + |(k 0 : ℝ)| + |(k 1 : ℝ)| := by
    linarith [abs_nonneg (k 0 : ℝ), abs_nonneg (k 1 : ℝ)]
  have hpow : (|(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ j ≤ (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m :=
    (pow_le_pow_left₀ (by positivity) hK j).trans (pow_le_pow_right₀ hP hj)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity))
    (by positivity)

/-! Identification of the series with the test function. -/

/-- The real Fourier series of a smooth test function converges pointwise to it. The proof
passes through the frozen heat flow of the represented distribution and the strong continuity
of the flat heat semigroup at time zero. -/
theorem hasSum_testFourierTerm (φ : testFunctions) (x : Torus2) :
    HasSum (fun k => (testFourierTerm φ k : Torus2 → ℝ) x) ((φ : Torus2 → ℝ) x) := by
  have hφc := continuous_testFunction φ
  have hint : Integrable (φ : Torus2 → ℝ) := integrable_of_continuous_torus hφc
  let f : C(Torus2, ℝ) := ⟨(φ : Torus2 → ℝ), hφc⟩
  have hrep : IsRepresentedBy (integralTestDual (φ : Torus2 → ℝ) hint) f :=
    isRepresentedBy_integralTestDual _ hint
  have hbound (k : Fin 2 → ℤ) :
      ‖(testFourierTerm φ k : Torus2 → ℝ) x‖ ≤ testFourierMajorant φ 0 k := by
    rw [Real.norm_eq_abs]
    exact (abs_testFourierTerm_le φ k x).trans_eq
      (by rw [testFourierMajorant, pow_zero, mul_one])
  have hsumm : Summable fun k => (testFourierTerm φ k : Torus2 → ℝ) x :=
    Summable.of_norm_bounded (summable_testFourierMajorant φ 0) hbound
  -- The frozen heat flow is the damped Fourier series.
  have hheat (t : ℝ) : heatFlow t (integralTestDual (φ : Torus2 → ℝ) hint) x =
      ∑' k, Real.exp (-t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) *
        (testFourierTerm φ k : Torus2 → ℝ) x := by
    simp only [heatFlow, integralTestDual_apply, smul_eq_mul]
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [testFourierTerm_apply, fourierDensity_trigCos_apply, fourierDensity_trigSin_apply,
      testCosCoeff, testSinCoeff]
    ring
  -- Semigroup side: convergence to `φ x` as `t → 0`.
  have hflat : Tendsto (fun t : ℝ => flatHeatEvolution (Real.toNNReal t) f x) (𝓝 0)
      (𝓝 ((φ : Torus2 → ℝ) x)) := by
    have h0 : Tendsto Real.toNNReal (𝓝 0) (𝓝 0) := by
      simpa using continuous_real_toNNReal.tendsto (0 : ℝ)
    have h1 := (continuousAt_flatHeatEvolution_zero f).tendsto.comp h0
    simp only [flatHeatEvolution_zero, ContinuousLinearMap.id_apply] at h1
    exact ((continuous_eval_const x).tendsto f).comp h1
  have hA : Tendsto (fun t : ℝ => ∑' k, Real.exp (-t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) *
      (testFourierTerm φ k : Torus2 → ℝ) x) (𝓝[>] 0) (𝓝 ((φ : Torus2 → ℝ) x)) := by
    refine (hflat.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (flatHeatEvolution_eq_heatFlow (Set.mem_Ioi.mp ht) f hrep x).trans (hheat t)
  -- Series side: dominated (Tannery) convergence to the undamped series.
  have hB : Tendsto (fun t : ℝ => ∑' k, Real.exp (-t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) *
      (testFourierTerm φ k : Torus2 → ℝ) x) (𝓝[>] 0)
      (𝓝 (∑' k, (testFourierTerm φ k : Torus2 → ℝ) x)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := testFourierMajorant φ 0)
      (summable_testFourierMajorant φ 0) (fun k => ?_) ?_
    · have hc : Continuous fun t : ℝ => Real.exp (-t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) *
          (testFourierTerm φ k : Torus2 → ℝ) x := by fun_prop
      have h := hc.tendsto 0
      simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      intro k
      change ‖Real.exp _ * _‖ ≤ _
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hbound k)
      have h0 : 0 ≤ t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) :=
        mul_nonneg (Set.mem_Ioi.mp ht).le (by positivity)
      exact (Real.exp_le_exp.2 (by linarith)).trans_eq Real.exp_zero
  have heq : ∑' k, (testFourierTerm φ k : Torus2 → ℝ) x = (φ : Torus2 → ℝ) x :=
    tendsto_nhds_unique hB hA
  rw [← heq]
  exact hsumm.hasSum

theorem tsum_testFourierTerm (φ : testFunctions) (x : Torus2) :
    ∑' k, (testFourierTerm φ k : Torus2 → ℝ) x = (φ : Torus2 → ℝ) x :=
  (hasSum_testFourierTerm φ x).tsum_eq

/-- Termwise differentiation of the Fourier series of a test function, at every order. -/
theorem iteratedFDeriv_comp_torusProj_eq_tsum (φ : testFunctions) (j : ℕ)
    (y : Fin 2 → ℝ) :
    iteratedFDeriv ℝ j ((φ : Torus2 → ℝ) ∘ torusProj) y =
      ∑' k, iteratedFDeriv ℝ j ((testFourierTerm φ k : Torus2 → ℝ) ∘ torusProj) y := by
  have hfun : (φ : Torus2 → ℝ) ∘ torusProj =
      fun z => ∑' k, ((testFourierTerm φ k : Torus2 → ℝ) ∘ torusProj) z :=
    funext fun z => (tsum_testFourierTerm φ (torusProj z)).symm
  rw [hfun]
  exact iteratedFDeriv_tsum_apply (N := (j : ℕ∞))
    (fun k => (show ContDiff ℝ (⊤ : ℕ∞) ((testFourierTerm φ k : Torus2 → ℝ) ∘ torusProj)
      from (testFourierTerm φ k).2).of_le (by exact_mod_cast le_top))
    (fun _ _ => summable_testFourierMajorant φ j)
    (fun n k z hn =>
      norm_iteratedFDeriv_testFourierTerm_comp_le_majorant φ (by exact_mod_cast hn) k z)
    le_rfl y

/-! Explicit tail bound in the frozen finite-order norm. -/

/-- The indicator `1_{k ∉ s}` of the complement of a finite frequency set. -/
@[expose] noncomputable def freqTailWeight (s : Finset (Fin 2 → ℤ)) (k : Fin 2 → ℤ) : ℝ :=
  if k ∈ s then 0 else 1

/-- `cNorm m` of the Fourier tail outside a finite frequency set `s` is bounded by the
complement sum of the summable majorant. -/
theorem cNorm_sub_sum_testFourierTerm_le (φ : testFunctions) (m : ℕ)
    (s : Finset (Fin 2 → ℤ)) :
    cNorm m ((φ : Torus2 → ℝ) - ∑ k ∈ s, (testFourierTerm φ k : Torus2 → ℝ)) ≤
      (m + 1) * ∑' k, freqTailWeight s k * testFourierMajorant φ m k := by
  have hw0 (k : Fin 2 → ℤ) : 0 ≤ freqTailWeight s k := by
    unfold freqTailWeight; split_ifs <;> norm_num
  have hw1 (k : Fin 2 → ℤ) : freqTailWeight s k ≤ 1 := by
    unfold freqTailWeight; split_ifs <;> norm_num
  have hWV : Summable fun k => freqTailWeight s k * testFourierMajorant φ m k :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (hw0 k) (testFourierMajorant_nonneg φ m k))
      (fun k => mul_le_of_le_one_left (testFourierMajorant_nonneg φ m k) (hw1 k))
      (summable_testFourierMajorant φ m)
  -- The tail is the weighted Fourier series on the covering space.
  have hfun : ((φ : Torus2 → ℝ) - ∑ k ∈ s, (testFourierTerm φ k : Torus2 → ℝ)) ∘ torusProj =
      fun z => ∑' k, (freqTailWeight s k •
        ((testFourierTerm φ k : Torus2 → ℝ) ∘ torusProj)) z := by
    funext z
    have hfull := hasSum_testFourierTerm φ (torusProj z)
    have hfin : HasSum (fun k => (1 - freqTailWeight s k) *
        (testFourierTerm φ k : Torus2 → ℝ) (torusProj z))
        (∑ k ∈ s, (testFourierTerm φ k : Torus2 → ℝ) (torusProj z)) := by
      let f : (Fin 2 → ℤ) → ℝ := fun k =>
        (1 - freqTailWeight s k) * (testFourierTerm φ k : Torus2 → ℝ) (torusProj z)
      have h : HasSum f (∑ k ∈ s, f k) :=
        hasSum_sum_of_ne_finset_zero (s := s) (fun k hk => by simp [f, freqTailWeight, hk])
      convert h using 1
      exact Finset.sum_congr rfl fun k hk => by simp [f, freqTailWeight, hk]
    have hsub := hfull.sub hfin
    simp only [Function.comp_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [← hsub.tsum_eq]
    exact tsum_congr fun k => by ring
  have hwF (k : Fin 2 → ℤ) : ContDiff ℝ ((m : ℕ∞) : WithTop ℕ∞)
      (freqTailWeight s k • ((testFourierTerm φ k : Torus2 → ℝ) ∘ torusProj)) :=
    ((show ContDiff ℝ (⊤ : ℕ∞) ((testFourierTerm φ k : Torus2 → ℝ) ∘ torusProj) from
      (testFourierTerm φ k).2).const_smul (freqTailWeight s k)).of_le
      (by exact_mod_cast le_top)
  have hbd (n : ℕ) (k : Fin 2 → ℤ) (y : Fin 2 → ℝ) (hn : n ≤ m) :
      ‖iteratedFDeriv ℝ n (freqTailWeight s k •
        ((testFourierTerm φ k : Torus2 → ℝ) ∘ torusProj)) y‖ ≤
        freqTailWeight s k * testFourierMajorant φ m k := by
    rw [iteratedFDeriv_const_smul_apply
      (fourierDensity_contDiff_lift (testFourierTerm φ k) n).contDiffAt,
      norm_smul, Real.norm_of_nonneg (hw0 k)]
    exact mul_le_mul_of_nonneg_left
      (norm_iteratedFDeriv_testFourierTerm_comp_le_majorant φ hn k y) (hw0 k)
  unfold cNorm
  rw [hfun]
  refine (Finset.sum_le_sum
    (g := fun _ => ∑' k, freqTailWeight s k * testFourierMajorant φ m k)
    fun j hj => ciSup_le fun y => ?_).trans (le_of_eq ?_)
  · have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    calc ‖iteratedFDeriv ℝ j (fun z => ∑' k, (freqTailWeight s k •
            ((testFourierTerm φ k : Torus2 → ℝ) ∘ torusProj)) z) y‖
        = ‖∑' k, iteratedFDeriv ℝ j (freqTailWeight s k •
            ((testFourierTerm φ k : Torus2 → ℝ) ∘ torusProj)) y‖ := by
          rw [iteratedFDeriv_tsum_apply (N := (m : ℕ∞)) hwF (fun _ _ => hWV)
            (fun n k y hn => hbd n k y (by exact_mod_cast hn)) (by exact_mod_cast hjm) y]
      _ ≤ ∑' k, freqTailWeight s k * testFourierMajorant φ m k :=
          tsum_of_norm_bounded hWV.hasSum fun k => hbd j k y hjm
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ]

/-- Trigonometric partial sums converge to a smooth test in every finite-order norm. -/
theorem tendsto_cNorm_sub_sum_testFourierTerm (φ : testFunctions) (m : ℕ) :
    Tendsto (fun s : Finset (Fin 2 → ℤ) =>
      cNorm m ((φ : Torus2 → ℝ) - ∑ k ∈ s, (testFourierTerm φ k : Torus2 → ℝ)))
      atTop (𝓝 0) := by
  let g := testFourierMajorant φ m
  have hg : Summable g := summable_testFourierMajorant φ m
  have htail (s : Finset (Fin 2 → ℤ)) :
      (∑' k, freqTailWeight s k * g k) = (∑' k, g k) - ∑ k ∈ s, g k := by
    classical
    let q : (Fin 2 → ℤ) → ℝ := fun k => if k ∈ s then g k else 0
    have hq : HasSum q (∑ k ∈ s, q k) :=
      hasSum_sum_of_ne_finset_zero (s := s) (fun k hk => by simp [q, hk])
    have hsub := hg.hasSum.sub hq
    have hsum : ∑ k ∈ s, q k = ∑ k ∈ s, g k :=
      Finset.sum_congr rfl fun k hk => by simp [q, hk]
    rw [← hsum, ← hsub.tsum_eq]
    exact tsum_congr fun k => by
      by_cases hk : k ∈ s <;> simp [q, freqTailWeight, hk]
  have hlim : Tendsto (fun s : Finset (Fin 2 → ℤ) =>
      (m + 1 : ℝ) * ∑' k, freqTailWeight s k * g k) atTop (𝓝 0) := by
    have hs : Tendsto (fun s : Finset (Fin 2 → ℤ) => ∑ k ∈ s, g k) atTop
        (𝓝 (∑' k, g k)) := hg.hasSum
    have ht := tendsto_const_nhds.sub hs (a := ∑' k, g k)
    have hm := ht.const_mul (m + 1 : ℝ)
    simpa only [htail, sub_self, mul_zero] using hm
  exact squeeze_zero (fun _ => cNorm_nonneg _ _)
    (cNorm_sub_sum_testFourierTerm_le φ m) hlim

/-- An algebraic functional of finite distribution order is separated by the torus modes. -/
theorem IsDistribution.eq_zero_of_forall_trig_apply_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : TestDual E} (hu : IsDistribution u)
    (hc : ∀ k, u (trigCos k) = 0) (hs : ∀ k, u (trigSin k) = 0) : u = 0 := by
  obtain ⟨m, C, hC⟩ := hu
  ext φ
  have hterm (k : Fin 2 → ℤ) : u (testFourierTerm φ k) = 0 := by
    simp [testFourierTerm, hc, hs]
  have hle (s : Finset (Fin 2 → ℤ)) : ‖u φ‖ ≤
      C * cNorm m ((φ : Torus2 → ℝ) - ∑ k ∈ s, (testFourierTerm φ k : Torus2 → ℝ)) := by
    simpa only [map_sub, map_sum, hterm, Finset.sum_const_zero, sub_zero, Submodule.coe_sub,
      Submodule.coe_sum] using hC (φ - ∑ k ∈ s, testFourierTerm φ k)
  have ht := (tendsto_cNorm_sub_sum_testFourierTerm φ m).const_mul C
  have hz : ‖u φ‖ ≤ 0 := by
    simpa only [mul_zero] using le_of_tendsto_of_tendsto' tendsto_const_nhds ht hle
  exact norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))

/-- Zero negative Hölder norm separates periodic distributions via their Fourier coefficients. -/
theorem IsDistribution.eq_zero_of_negHolderNorm_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α : ℝ} (hα : α < 0) {u : TestDual E} (hu : IsDistribution u)
    (hnorm : negHolderNorm α u = 0) : u = 0 := by
  have h := hu.trig_coeff_eq_zero_of_negHolderNorm_eq_zero hα hnorm
  exact hu.eq_zero_of_forall_trig_apply_zero (fun k => (h k).1) (fun k => (h k).2)

/-- For negative exponent, the extended heat norm vanishes exactly at the zero functional. -/
theorem negHolderNorm_eq_zero_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α : ℝ} (hα : α < 0) {u : TestDual E} : negHolderNorm α u = 0 ↔ u = 0 := by
  constructor
  · intro hnorm
    have hd : IsDistribution u := by
      by_contra h
      simp [negHolderNorm, h] at hnorm
    exact hd.eq_zero_of_negHolderNorm_eq_zero hα hnorm
  · rintro rfl
    have hd : IsDistribution (0 : TestDual E) := ⟨0, 0, by simp⟩
    simp [negHolderNorm, hα, hd, heatFlow]

/-! ### Uniform finite-order bound from the negative norm -/

theorem bddAbove_norm_iteratedFDeriv_comp_torusProj (φ : testFunctions) (j : ℕ) :
    BddAbove (Set.range fun y : Fin 2 → ℝ =>
      ‖iteratedFDeriv ℝ j ((φ : Torus2 → ℝ) ∘ torusProj) y‖) := by
  refine ⟨∑' k, testFourierMajorant φ j k, ?_⟩
  rintro _ ⟨y, rfl⟩
  change ‖iteratedFDeriv ℝ j ((φ : Torus2 → ℝ) ∘ torusProj) y‖ ≤ _
  rw [iteratedFDeriv_comp_torusProj_eq_tsum]
  exact tsum_of_norm_bounded (summable_testFourierMajorant φ j).hasSum
    fun k => norm_iteratedFDeriv_testFourierTerm_comp_le_majorant φ le_rfl k y

theorem norm_iteratedFDeriv_comp_torusProj_le_cNorm (φ : testFunctions) {j m : ℕ}
    (hj : j ≤ m) (y : Fin 2 → ℝ) :
    ‖iteratedFDeriv ℝ j ((φ : Torus2 → ℝ) ∘ torusProj) y‖ ≤ cNorm m φ := by
  refine (le_ciSup (bddAbove_norm_iteratedFDeriv_comp_torusProj φ j) y).trans ?_
  unfold cNorm
  exact Finset.single_le_sum
    (f := fun i => ⨆ z : Fin 2 → ℝ, ‖iteratedFDeriv ℝ i ((φ : Torus2 → ℝ) ∘ torusProj) z‖)
    (fun i _ => Real.iSup_nonneg fun _ => norm_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

/-- `∂ⱼⁿ φ ∘ π = Dⁿ(φ ∘ π)(eⱼ, …, eⱼ)`. -/
theorem iterate_testPartial_torusProj (j : Fin 2) (n : ℕ) (φ : testFunctions)
    (y : Fin 2 → ℝ) :
    ((testPartial j)^[n] φ : Torus2 → ℝ) (torusProj y) =
      iteratedFDeriv ℝ n ((φ : Torus2 → ℝ) ∘ torusProj) y (fun _ => Pi.single j 1) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    have hF : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) ((φ : Torus2 → ℝ) ∘ torusProj) :=
      (show ContDiff ℝ (⊤ : ℕ∞) ((φ : Torus2 → ℝ) ∘ torusProj) from φ.2).of_le
        (by exact_mod_cast le_top)
    have hD : Differentiable ℝ (iteratedFDeriv ℝ n ((φ : Torus2 → ℝ) ∘ torusProj)) :=
      hF.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n)
    have hfun : ((testPartial j)^[n] φ : Torus2 → ℝ) ∘ torusProj =
        fun z => iteratedFDeriv ℝ n ((φ : Torus2 → ℝ) ∘ torusProj) z
          (fun _ => Pi.single j 1) := funext ih
    have hd : DifferentiableAt ℝ (((testPartial j)^[n] φ : Torus2 → ℝ) ∘ torusProj) y := by
      rw [hfun]
      exact (hD y).continuousMultilinear_apply_const _
    rw [Function.iterate_succ_apply', testPartial_apply, torusPartial_torusProj hd, hfun,
      fderiv_continuousMultilinear_apply_const_apply (hD y), iteratedFDeriv_succ_apply_left]
    rfl

theorem cNorm_zero_iterate_testPartial_le (j : Fin 2) (n : ℕ) (φ : testFunctions) :
    cNorm 0 ((testPartial j)^[n] φ : Torus2 → ℝ) ≤ cNorm n φ := by
  have h := norm_iteratedFDeriv_comp_torusProj_le_cNorm φ (le_refl n)
  simp only [cNorm, zero_add, Finset.sum_range_one, norm_iteratedFDeriv_zero,
    Function.comp_apply] at h ⊢
  refine ciSup_le fun y => ?_
  rw [iterate_testPartial_torusProj]
  refine ((iteratedFDeriv ℝ n ((φ : Torus2 → ℝ) ∘ torusProj) y).le_opNorm _).trans ?_
  have hunit : ‖(Pi.single j (1 : ℝ) : Fin 2 → ℝ)‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 ?_) ?_
    · intro i
      by_cases h : i = j
      · subst i
        simp
      · simp [Pi.single_eq_of_ne h]
    · simpa using norm_le_pi_norm (Pi.single j (1 : ℝ) : Fin 2 → ℝ) j
  have hone : ∏ i : Fin n,
      ‖(fun _ : Fin n => (Pi.single j (1 : ℝ) : Fin 2 → ℝ)) i‖ = 1 := by
    simp [hunit]
  rw [hone, mul_one]
  exact h y

theorem integral_abs_testFunction_le (ψ : testFunctions) :
    ∫ x, |(ψ : Torus2 → ℝ) x| ≤
      (volume : Measure Torus2).real Set.univ * cNorm 0 (ψ : Torus2 → ℝ) := by
  have hψ := integrable_of_continuous_torus (continuous_testFunction ψ)
  calc ∫ x, |(ψ : Torus2 → ℝ) x| ≤ ∫ _ : Torus2, cNorm 0 (ψ : Torus2 → ℝ) :=
        integral_mono hψ.abs (integrable_const _) fun x => by
          simpa only [Real.norm_eq_abs] using norm_testFunction_le_cNorm_zero ψ x
    _ = _ := by rw [integral_const, smul_eq_mul]

/-- Fixed-order uniform decay: `(1+|k|₁)^M (|aₖ|+|bₖ|) ≤ 3^M · 2|𝕋²| · cNorm M φ`. -/
theorem one_add_abs_pow_mul_abs_testCoeff_le_cNorm (φ : testFunctions) (M : ℕ)
    (k : Fin 2 → ℤ) :
    (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ M * (|testCosCoeff φ k| + |testSinCoeff φ k|) ≤
      3 ^ M * (2 * (volume : Measure Torus2).real Set.univ) * cNorm M φ := by
  have hV : 0 ≤ (volume : Measure Torus2).real Set.univ := measureReal_nonneg
  have hc (ψ : testFunctions) :
      |∫ x, (trigCos k : Torus2 → ℝ) x * (ψ : Torus2 → ℝ) x| +
          |∫ x, (trigSin k : Torus2 → ℝ) x * (ψ : Torus2 → ℝ) x| ≤
        2 * ∫ x, |(ψ : Torus2 → ℝ) x| := by
    have h1 := fourierDensity_abs_integral_mul_le (trigCos k) ψ
      (by simpa using cNorm_trigCos_le 0 k)
    have h2 := fourierDensity_abs_integral_mul_le (trigSin k) ψ
      (by simpa using cNorm_trigSin_le 0 k)
    linarith
  have hI (ψ : testFunctions) (hψ : cNorm 0 (ψ : Torus2 → ℝ) ≤ cNorm M φ) :
      2 * ∫ x, |(ψ : Torus2 → ℝ) x| ≤
        2 * ((volume : Measure Torus2).real Set.univ * cNorm M φ) := by
    have h1 := integral_abs_testFunction_le ψ
    have h2 := mul_le_mul_of_nonneg_left hψ hV
    linarith
  have h0 := hI φ (cNorm_mono (Nat.zero_le M) _)
  have hp0 := hI _ (cNorm_zero_iterate_testPartial_le 0 M φ)
  have hp1 := hI _ (cNorm_zero_iterate_testPartial_le 1 M φ)
  have key := fourierDensity_one_add_pow_mul_le (a := (k 0 : ℝ)) (b := (k 1 : ℝ))
    (c := |testCosCoeff φ k| + |testSinCoeff φ k|)
    (B := 2 * ((volume : Measure Torus2).real Set.univ * cNorm M φ)) M
    (by positivity) ((hc φ).trans h0)
    (by
      rw [testCosCoeff, testSinCoeff, ← abs_integral_trig_mul_iterate_testPartial 0 k M φ]
      exact (hc _).trans hp0)
    (by
      rw [testCosCoeff, testSinCoeff, ← abs_integral_trig_mul_iterate_testPartial 1 k M φ]
      exact (hc _).trans hp1)
  exact key.trans_eq (by ring)

theorem tsum_abs_testCoeff_mul_pow_le_cNorm (φ : testFunctions) (m : ℕ) :
    ∑' k : Fin 2 → ℤ, (|testCosCoeff φ k| + |testSinCoeff φ k|) *
        (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m ≤
      (3 ^ (m + 4) * (2 * (volume : Measure Torus2).real Set.univ) *
        ∑' k : Fin 2 → ℤ, ((1 + |(k 0 : ℝ)|) ^ 2)⁻¹ * ((1 + |(k 1 : ℝ)|) ^ 2)⁻¹) *
        cNorm (m + 4) φ := by
  set B := 3 ^ (m + 4) * (2 * (volume : Measure Torus2).real Set.univ) *
    cNorm (m + 4) φ with hB
  have hle (k : Fin 2 → ℤ) : (|testCosCoeff φ k| + |testSinCoeff φ k|) *
      (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m ≤
      B * (((1 + |(k 0 : ℝ)|) ^ 2)⁻¹ * ((1 + |(k 1 : ℝ)|) ^ 2)⁻¹) :=
    fourierDensity_pow_mul_le_weight m (abs_nonneg _) (abs_nonneg _) (by positivity)
      (one_add_abs_pow_mul_abs_testCoeff_le_cNorm φ (m + 4) k)
  calc _ ≤ ∑' k : Fin 2 → ℤ,
        B * (((1 + |(k 0 : ℝ)|) ^ 2)⁻¹ * ((1 + |(k 1 : ℝ)|) ^ 2)⁻¹) :=
        (summable_abs_testCoeff_mul_pow φ m).tsum_le_tsum hle
          (fourierDensity_summable_weight.mul_left B)
    _ = _ := by rw [tsum_mul_left, hB]; ring

/-- Coefficient bound in the negative norm (`0 < κ ≤ 2`). -/
theorem norm_apply_trig_le_negHolderNorm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {κ : ℝ} (hκ0 : 0 < κ) (hκ2 : κ ≤ 2) {u : TestDual E}
    (hN : negHolderNorm (-κ) u ≠ ⊤) (l : Fin 2 → ℤ) :
    ‖u (trigCos l)‖ ≤ Real.exp 1 * (volume : Measure Torus2).real Set.univ *
        (negHolderNorm (-κ) u).toReal * (1 + |(l 0 : ℝ)| + |(l 1 : ℝ)|) ^ 2 ∧
      ‖u (trigSin l)‖ ≤ Real.exp 1 * (volume : Measure Torus2).real Set.univ *
        (negHolderNorm (-κ) u).toReal * (1 + |(l 0 : ℝ)| + |(l 1 : ℝ)|) ^ 2 := by
  have hα : -κ < 0 := by linarith
  have hu : IsDistribution u := by
    by_contra h
    simp [negHolderNorm, h] at hN
  have hV : 0 ≤ (volume : Measure Torus2).real Set.univ := measureReal_nonneg
  have hN0 : 0 ≤ (negHolderNorm (-κ) u).toReal := ENNReal.toReal_nonneg
  set q : ℝ := (l 0 : ℝ) ^ 2 + (l 1 : ℝ) ^ 2 with hq_def
  have hq : 0 ≤ q := by rw [hq_def]; positivity
  set t : ℝ := 1 / (1 + q) with ht_def
  have ht0 : 0 < t := by rw [ht_def]; exact div_pos one_pos (by linarith)
  have ht1 : t ≤ 1 := by rw [ht_def, div_le_one (by linarith)]; linarith
  have htq : t * q ≤ 1 := by
    rw [ht_def, div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]; linarith
  have hheat (x : Torus2) : ‖heatFlow t u x‖ ≤ (1 + q) * (negHolderNorm (-κ) u).toReal := by
    have h := le_negHolderNorm_of_isDistribution hα hu ⟨ht0, ht1⟩ x
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _),
      ENNReal.ofReal_le_iff_le_toReal hN] at h
    have hpow : t ≤ t ^ (-(-κ) / 2) := by
      have := Real.rpow_le_rpow_of_exponent_ge ht0 ht1
        (show -(-κ) / 2 ≤ (1 : ℝ) by linarith)
      rwa [Real.rpow_one] at this
    have h2 : t * ‖heatFlow t u x‖ ≤ (negHolderNorm (-κ) u).toReal :=
      (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans h
    have h3 : (1 + q) * t = 1 := by
      rw [ht_def]; field_simp
    calc ‖heatFlow t u x‖ = (1 + q) * (t * ‖heatFlow t u x‖) := by
          rw [← mul_assoc, h3, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by linarith)
  have hq2 : 1 + q ≤ (1 + |(l 0 : ℝ)| + |(l 1 : ℝ)|) ^ 2 := by
    rw [hq_def, show (l 0 : ℝ) ^ 2 = |(l 0 : ℝ)| ^ 2 from (sq_abs _).symm,
      show (l 1 : ℝ) ^ 2 = |(l 1 : ℝ)| ^ 2 from (sq_abs _).symm]
    nlinarith [abs_nonneg (l 0 : ℝ), abs_nonneg (l 1 : ℝ)]
  have hgen (θ : Torus2 → ℝ) (hθ : ∀ x, |θ x| ≤ 1) (c : E)
      (hrec : ∫ x, θ x • heatFlow t u x = Real.exp (-t * q) • c) :
      ‖c‖ ≤ Real.exp 1 * (volume : Measure Torus2).real Set.univ *
        (negHolderNorm (-κ) u).toReal * (1 + |(l 0 : ℝ)| + |(l 1 : ℝ)|) ^ 2 := by
    have hI : ‖∫ x, θ x • heatFlow t u x‖ ≤
        (1 + q) * (negHolderNorm (-κ) u).toReal * (volume : Measure Torus2).real Set.univ :=
      norm_integral_le_of_norm_le_const (ae_of_all _ fun x => by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul (hθ x) (hheat x) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    rw [hrec, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at hI
    have hexp : Real.exp (t * q) ≤ Real.exp 1 := Real.exp_le_exp.2 htq
    have hc : ‖c‖ = Real.exp (t * q) * (Real.exp (-t * q) * ‖c‖) := by
      rw [← mul_assoc, ← Real.exp_add, show t * q + -t * q = 0 by ring, Real.exp_zero,
        one_mul]
    rw [hc]
    calc Real.exp (t * q) * (Real.exp (-t * q) * ‖c‖)
        ≤ Real.exp 1 * ((1 + q) * (negHolderNorm (-κ) u).toReal *
            (volume : Measure Torus2).real Set.univ) :=
          mul_le_mul hexp hI (by positivity) (Real.exp_pos _).le
      _ ≤ Real.exp 1 * ((1 + |(l 0 : ℝ)| + |(l 1 : ℝ)|) ^ 2 *
            (negHolderNorm (-κ) u).toReal * (volume : Measure Torus2).real Set.univ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hq2 hN0) hV) (Real.exp_pos _).le
      _ = _ := by ring
  refine ⟨hgen (fun x => Real.Angle.cos (freqAngle l x)) (fun x => ?_) (u (trigCos l))
      (hu.integral_cos_smul_heatFlow ht0 l),
    hgen (fun x => Real.Angle.sin (freqAngle l x)) (fun x => ?_) (u (trigSin l))
      (hu.integral_sin_smul_heatFlow ht0 l)⟩
  · have h := norm_testFunction_le_cNorm_zero (trigCos l) x
    rw [Real.norm_eq_abs] at h
    exact h.trans (by simpa using cNorm_trigCos_le 0 l)
  · have h := norm_testFunction_le_cNorm_zero (trigSin l) x
    rw [Real.norm_eq_abs] at h
    exact h.trans (by simpa using cNorm_trigSin_le 0 l)

/-- The constant of the uniform order-6 bound. -/
@[expose] noncomputable def negNormOrderConst : ℝ :=
  (2 * Real.pi)⁻¹ ^ 2 * (Real.exp 1 * (volume : Measure Torus2).real Set.univ) *
    (3 ^ 6 * (2 * (volume : Measure Torus2).real Set.univ) *
      ∑' k : Fin 2 → ℤ, ((1 + |(k 0 : ℝ)|) ^ 2)⁻¹ * ((1 + |(k 1 : ℝ)|) ^ 2)⁻¹)

/-- Uniform finite-order bound: `‖u φ‖ ≤ C ‖u‖_{𝒞^{-κ}} cNorm 6 φ`, `C` independent of
`u`, `φ`, `κ ∈ (0, 2]`. -/
theorem norm_apply_le_negHolderNorm_mul_cNorm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {κ : ℝ} (hκ0 : 0 < κ) (hκ2 : κ ≤ 2) {u : TestDual E}
    (hN : negHolderNorm (-κ) u ≠ ⊤) (φ : testFunctions) :
    ‖u φ‖ ≤ negNormOrderConst * (negHolderNorm (-κ) u).toReal * cNorm 6 φ := by
  have hu : IsDistribution u := by
    by_contra h
    simp [negHolderNorm, h] at hN
  have hN0 : 0 ≤ (negHolderNorm (-κ) u).toReal := ENNReal.toReal_nonneg
  have hV : 0 ≤ (volume : Measure Torus2).real Set.univ := measureReal_nonneg
  set P : ℝ := (2 * Real.pi)⁻¹ ^ 2 * (Real.exp 1 * (volume : Measure Torus2).real Set.univ) *
    (negHolderNorm (-κ) u).toReal with hP_def
  have hP : 0 ≤ P := by
    rw [hP_def]; exact mul_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (Real.exp_pos 1).le hV)) hN0
  set g : (Fin 2 → ℤ) → ℝ := fun k => (|testCosCoeff φ k| + |testSinCoeff φ k|) *
    (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ 2 with hg_def
  have hg : Summable g := summable_abs_testCoeff_mul_pow φ 2
  have hg0 (k : Fin 2 → ℤ) : 0 ≤ g k := by rw [hg_def]; positivity
  have hterm (k : Fin 2 → ℤ) : ‖u (testFourierTerm φ k)‖ ≤ P * g k := by
    obtain ⟨hcos, hsin⟩ := norm_apply_trig_le_negHolderNorm hκ0 hκ2 hN k
    have heq : u (testFourierTerm φ k) = (2 * Real.pi)⁻¹ ^ 2 •
        (testCosCoeff φ k • u (trigCos k) + testSinCoeff φ k • u (trigSin k)) := by
      simp only [testFourierTerm, map_smul, map_add]
    rw [heq, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖testCosCoeff φ k • u (trigCos k) + testSinCoeff φ k • u (trigSin k)‖ ≤
        (|testCosCoeff φ k| + |testSinCoeff φ k|) *
          (Real.exp 1 * (volume : Measure Torus2).real Set.univ *
            (negHolderNorm (-κ) u).toReal * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ 2) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hcos (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hsin (abs_nonneg _))
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    rw [hP_def, hg_def]; ring
  obtain ⟨m₀, C₀, hC₀⟩ := hu
  have hfin (s : Finset (Fin 2 → ℤ)) : ‖u φ‖ ≤
      C₀ * cNorm m₀ ((φ : Torus2 → ℝ) - ∑ k ∈ s, (testFourierTerm φ k : Torus2 → ℝ)) +
        P * ∑' k, g k := by
    have hsplit : u φ = u (φ - ∑ k ∈ s, testFourierTerm φ k) +
        ∑ k ∈ s, u (testFourierTerm φ k) := by
      rw [map_sub, map_sum]; abel
    have h1 : ‖u (φ - ∑ k ∈ s, testFourierTerm φ k)‖ ≤
        C₀ * cNorm m₀ ((φ : Torus2 → ℝ) - ∑ k ∈ s, (testFourierTerm φ k : Torus2 → ℝ)) := by
      simpa only [Submodule.coe_sub, Submodule.coe_sum] using hC₀ (φ - ∑ k ∈ s, testFourierTerm φ k)
    have h2 : ‖∑ k ∈ s, u (testFourierTerm φ k)‖ ≤ P * ∑' k, g k :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hterm k).trans (by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hg.sum_le_tsum s fun k _ => hg0 k) hP))
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hlim : Tendsto (fun s : Finset (Fin 2 → ℤ) =>
      C₀ * cNorm m₀ ((φ : Torus2 → ℝ) - ∑ k ∈ s, (testFourierTerm φ k : Torus2 → ℝ)) +
        P * ∑' k, g k) atTop (𝓝 (P * ∑' k, g k)) := by
    have h := ((tendsto_cNorm_sub_sum_testFourierTerm φ m₀).const_mul C₀).add
      (tendsto_const_nhds : Tendsto (fun _ : Finset (Fin 2 → ℤ) => P * ∑' k, g k) atTop
        (𝓝 (P * ∑' k, g k)))
    simpa only [mul_zero, zero_add] using h
  have h1 : ‖u φ‖ ≤ P * ∑' k, g k := ge_of_tendsto' hlim hfin
  have h2 : ∑' k, g k ≤ (3 ^ 6 * (2 * (volume : Measure Torus2).real Set.univ) *
      ∑' k : Fin 2 → ℤ, ((1 + |(k 0 : ℝ)|) ^ 2)⁻¹ * ((1 + |(k 1 : ℝ)|) ^ 2)⁻¹) *
      cNorm 6 φ := tsum_abs_testCoeff_mul_pow_le_cNorm φ 2
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 hP).trans_eq ?_)
  rw [hP_def, negNormOrderConst]; ring

end FourierSeries

end YangMillsGlobal

end
