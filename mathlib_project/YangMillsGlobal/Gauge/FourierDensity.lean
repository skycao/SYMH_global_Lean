module

public import YangMillsGlobal.Frozen.Analysis.TrigCos
public import YangMillsGlobal.Frozen.Analysis.TrigSin
public import YangMillsGlobal.Frozen.Setting.TorusPartial
public import YangMillsGlobal.Gauge.GaugeActionApproximation

import YangMillsGlobal.YMFlow.TorusCalculus
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel

/-!
# Fourier coefficients of smooth test functions (internal, issue #99)

Internal proof support for Fourier density in the frozen finite-order norm. Not a source
result; the source (L3414–3416) only defines `𝒞^α` as the closure of `C^∞`.

* `testPartial j φ`: the partial derivative `∂ⱼ φ` as a test function.
* `torusPartial_trigCos`, `torusPartial_trigSin`: `∂ⱼ cos(k·x) = -kⱼ sin(k·x)`,
  `∂ⱼ sin(k·x) = kⱼ cos(k·x)`.
* Exact coefficient relations under `∂ⱼ` and their iteration.
* `exists_one_add_abs_pow_mul_abs_integral_trig_le`: rapid decay of the coefficients.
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

end YangMillsGlobal

end
