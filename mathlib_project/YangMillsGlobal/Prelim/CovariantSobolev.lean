module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.TorusProj

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeL1Smoothing
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
import YangMillsGlobal.YMFlow.FlatHeat.SpectralEnergy

/-! # Covariant Nash inequality on the two-torus -/

public section

open Filter MeasureTheory Set
open scoped BigOperators NNReal Topology

namespace YangMillsGlobal

/-- Internal (#97; TeX L13063–13066). Lift a circle character to the real line. -/
private theorem nash_fourier_coe (n : ℤ) (r : ℝ) :
    fourier n (r : AddCircle (2 * Real.pi)) = Complex.exp ((n : ℂ) * Complex.I * r) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- Internal (#97; TeX L13063–13066). The Fourier character has a smooth lift. -/
private theorem nash_contDiff_torusChar (k : Fin 2 → ℤ) :
    ContDiff ℝ 1 (torusChar k ∘ torusProj) := by
  have h (j : Fin 2) :
      ContDiff ℝ 1 (fun y : Fin 2 → ℝ => Complex.exp ((k j : ℂ) * Complex.I * y j)) := by
    have hj : ContDiff ℝ 1 (fun y : Fin 2 → ℝ => (y j : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        (ContinuousLinearMap.proj j : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff
    exact (contDiff_const.mul hj).cexp
  change ContDiff ℝ 1 (fun y : Fin 2 → ℝ =>
    fourier (k 0) (y 0 : AddCircle (2 * Real.pi)) *
      fourier (k 1) (y 1 : AddCircle (2 * Real.pi)))
  simp_rw [nash_fourier_coe]
  exact (h 0).mul (h 1)

/-- Internal (#97; TeX L13063–13066). Differentiate a character in a torus coordinate. -/
private theorem nash_torusPartial_torusChar (k : Fin 2 → ℤ) (j : Fin 2) (x : Torus2) :
    torusPartial j (torusChar k) x = ((k j : ℂ) * Complex.I) * torusChar k x := by
  have hsingle (r : ℝ) :
      torusChar k (Pi.single j (r : AddCircle (2 * Real.pi))) =
        Complex.exp ((k j : ℂ) * Complex.I * r) := by
    fin_cases j <;> simp [torusChar, -fourier_apply, fourier_eval_zero, nash_fourier_coe]
  have h : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 0 := by
    change HasDerivAt Complex.ofRealCLM (Complex.ofRealCLM 1) 0
    exact Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have hd := ((h.const_mul ((k j : ℂ) * Complex.I)).cexp).const_mul (torusChar k x)
  unfold torusPartial
  simp only [torusChar_add, hsingle]
  simpa [mul_comm] using hd.deriv

/-- Internal (#97; TeX L13063–13066). Periodic integration by parts for a Fourier mode. -/
private theorem nash_torusFourierCoeff_torusPartial (f : C(Torus2, ℝ))
    (hf : ContDiff ℝ 1 (f ∘ torusProj)) (j : Fin 2) (k : Fin 2 → ℤ) :
    torusFourierCoeff (fun x => (torusPartial (E := ℝ) j f x : ℂ)) k =
      ((k j : ℂ) * Complex.I) * torusFourierCoeff (fun x => (f x : ℂ)) k := by
  have h := integral_torusPartial_smul_eq_neg hf (nash_contDiff_torusChar (-k)) j
  simp only [nash_torusPartial_torusChar, Complex.real_smul, Pi.neg_apply, Int.cast_neg] at h
  calc
    _ = ∫ x, (torusPartial (E := ℝ) j f x : ℂ) * torusChar (-k) x := by
      simp only [torusFourierCoeff, mul_comm]
    _ = -∫ x, (f x : ℂ) * (((-(k j : ℂ)) * Complex.I) * torusChar (-k) x) := h
    _ = ((k j : ℂ) * Complex.I) * torusFourierCoeff (fun x => (f x : ℂ)) k := by
      rw [torusFourierCoeff, ← integral_const_mul, ← integral_neg]
      congr 1
      funext x
      ring

/-- Internal (#97; TeX L13063–13066). Parseval for the two coordinate derivatives. -/
private theorem nash_hasSum_frequencyEnergy (f : C(Torus2, ℝ))
    (hf : ContDiff ℝ 1 (f ∘ torusProj)) :
    HasSum (fun k : Fin 2 → ℤ => ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) *
        ‖torusFourierCoeff (fun x => (f x : ℂ)) k‖ ^ 2)
      ((2 * Real.pi) ^ 2 * ∑ j : Fin 2, ∫ x, (torusPartial j f x) ^ 2) := by
  let g (j : Fin 2) : C(Torus2, ℂ) :=
    ⟨fun x => (torusPartial (E := ℝ) j f x : ℂ),
      Complex.continuous_ofReal.comp (continuous_torusPartial hf j)⟩
  have hnorm (j : Fin 2) (x : Torus2) : ‖g j x‖ ^ 2 = (torusPartial j f x) ^ 2 := by
    change ‖(torusPartial (E := ℝ) j f x : ℂ)‖ ^ 2 = _
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hcoeff (j : Fin 2) (k : Fin 2 → ℤ) :
      ‖torusFourierCoeff (g j) k‖ ^ 2 =
        (k j : ℝ) ^ 2 * ‖torusFourierCoeff (fun x => (f x : ℂ)) k‖ ^ 2 := by
    change ‖torusFourierCoeff (fun x => (torusPartial (E := ℝ) j f x : ℂ)) k‖ ^ 2 = _
    rw [nash_torusFourierCoeff_torusPartial f hf j k]
    simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, mul_pow, sq_abs]
  have h (j : Fin 2) := hasSum_sq_torusFourierCoeff (g j)
  simp only [hcoeff, hnorm] at h
  simpa only [← add_mul, Fin.sum_univ_two, mul_add] using (h 0).add (h 1)

/-- Internal (#97; TeX L13063–13066). View a real scalar field as a complex field. -/
private def nash_complexify (f : C(Torus2, ℝ)) : C(Torus2, ℂ) :=
  ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩

/-- Internal (#97; TeX L13063–13066). Bound the spectral energy drop by the gradient. -/
private theorem nash_flatHeat_energy_drop_le (t : ℝ≥0) (f : C(Torus2, ℝ))
    (hf : ContDiff ℝ 1 (f ∘ torusProj)) :
    (∫ x, ‖f x‖ ^ 2) - (∫ x, ‖flatHeatEvolution t (nash_complexify f) x‖ ^ 2) ≤
      2 * (t : ℝ) * ∑ j : Fin 2, ∫ x, (torusPartial j f x) ^ 2 := by
  have hDrop := hasSum_flatHeatEvolution_energy_drop t (nash_complexify f)
  have hGrad := (nash_hasSum_frequencyEnergy f hf).mul_left (2 * (t : ℝ))
  have h := Summable.tsum_le_tsum (fun k => ?_) hDrop.summable hGrad.summable
  · rw [hDrop.tsum_eq, hGrad.tsum_eq] at h
    have hg (x : Torus2) : ‖nash_complexify f x‖ = ‖f x‖ := Complex.norm_real _
    simp only [hg] at h
    have hπ : 0 < (2 * Real.pi) ^ 2 := by positivity
    apply (mul_le_mul_iff_right₀ hπ).mp
    convert h using 1
    ring
  · let frequencySq := (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2
    let a := ‖torusFourierCoeff (nash_complexify f) k‖ ^ 2
    change (1 - Real.exp (-(t : ℝ) * frequencySq) ^ 2) * a ≤
      2 * (t : ℝ) * (frequencySq * a)
    rw [← mul_assoc, ← Real.exp_nat_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    norm_num only [Nat.cast_ofNat]
    have he : 2 * (-(t : ℝ) * frequencySq) = -(2 * (t : ℝ) * frequencySq) := by ring
    rw [he]
    linarith only [Real.one_sub_le_exp_neg (2 * (t : ℝ) * frequencySq)]

/-- Internal (#97; TeX L13063–13066). Bound squared energy by the sup norm times mass. -/
private theorem nash_integral_sq_norm_le (f : C(Torus2, ℂ)) :
    (∫ x, ‖f x‖ ^ 2) ≤ ‖f‖ * torusFieldL1Norm f := by
  rw [torusFieldL1Norm, ← integral_const_mul]
  apply integral_mono ((f.continuous.norm.pow 2).integrable_of_hasCompactSupport
    (.of_compactSpace _))
    ((f.continuous.norm.const_mul ‖f‖).integrable_of_hasCompactSupport (.of_compactSpace _))
  intro x
  rw [sq]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (norm_nonneg _)

/-- Internal (#97; TeX L13063–13066). Nash inequality for scalar fields on the flat torus. -/
private theorem exists_scalarNashConstant :
    ∃ K : ℝ, 0 < K ∧ ∀ f : C(Torus2, ℝ), ContDiff ℝ 1 (f ∘ torusProj) →
      let mass := ∫ x, ‖f x‖
      let energy := ∫ x, ‖f x‖ ^ 2
      let gradientEnergy := ∑ j : Fin 2, ∫ x, (torusPartial j f x) ^ 2
      Real.sqrt energy ≤ K * (mass + Real.sqrt mass * Real.rpow gradientEnergy (1 / 4)) := by
  obtain ⟨C, hC, hHeat⟩ := exists_norm_flatHeatEvolution_le_L1_small (E := ℂ)
  refine ⟨Real.sqrt (C + 2), Real.sqrt_pos.2 (by positivity), ?_⟩
  intro f hf m e D
  let g := nash_complexify f
  have hg (x : Torus2) : ‖g x‖ = ‖f x‖ := Complex.norm_real _
  have hgm : torusFieldL1Norm g = m := by simp only [torusFieldL1Norm, hg, m]
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ => integral_nonneg fun x => sq_nonneg _
  by_cases hm : 0 < m
  · have hsplit (s : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1) :
        e ≤ (C * s⁻¹) * m ^ 2 + 2 * s * D := by
      let P := flatHeatEvolution (Real.toNNReal s) g
      have hsup : ‖P‖ ≤ (C * s⁻¹) * m := by
        simpa only [hgm] using hHeat s hs hs₁ g
      have hL1 : torusFieldL1Norm P ≤ m := by
        simpa only [hgm] using torusFieldL1Norm_flatHeatEvolution_le (Real.toNNReal s) g
      have hP : (∫ x, ‖P x‖ ^ 2) ≤ (C * s⁻¹) * m ^ 2 := by
        calc
          _ ≤ ‖P‖ * torusFieldL1Norm P := nash_integral_sq_norm_le P
          _ ≤ ((C * s⁻¹) * m) * m :=
            mul_le_mul hsup hL1 (torusFieldL1Norm_nonneg P) (by positivity)
          _ = _ := by ring
      have hdrop := nash_flatHeat_energy_drop_le (Real.toNNReal s) f hf
      rw [Real.coe_toNNReal _ hs.le] at hdrop
      change e - (∫ x, ‖P x‖ ^ 2) ≤ 2 * s * D at hdrop
      linarith only [hP, hdrop]
    -- This choice stays in the short-time range even when the gradient vanishes.
    let R := Real.sqrt D
    have hR : 0 ≤ R := Real.sqrt_nonneg _
    have hden : 0 < m + R := add_pos_of_pos_of_nonneg hm hR
    let s := m / (m + R)
    have hs : 0 < s := div_pos hm hden
    have hs₁ : s ≤ 1 := (div_le_one hden).2 (le_add_of_nonneg_right hR)
    have hsMass : (C * s⁻¹) * m ^ 2 = C * m * (m + R) := by
      dsimp only [s]
      rw [inv_div]
      field_simp
    have hsGrad : s * D ≤ m * R := by
      dsimp only [s]
      rw [div_mul_eq_mul_div]
      refine (div_le_iff₀ hden).2 ?_
      calc
        m * D = m * R ^ 2 := by rw [Real.sq_sqrt hD]
        _ ≤ m * R * (m + R) := by
          nlinarith only [mul_nonneg (sq_nonneg m) hR]
    have he := hsplit s hs hs₁
    rw [hsMass] at he
    have he' : e ≤ (C + 2) * (m ^ 2 + m * R) := by
      nlinarith only [he, hsGrad, sq_nonneg m]
    have hroot : Real.sqrt R = Real.rpow D (1 / 4) := by
      change Real.sqrt (Real.sqrt D) = _
      rw [Real.sqrt_eq_rpow (Real.sqrt D), Real.sqrt_eq_rpow D, ← Real.rpow_mul hD]
      norm_num
    rw [← hroot, ← Real.sqrt_mul hm.le]
    apply Real.sqrt_le_sqrt at he'
    refine he'.trans ?_
    rw [Real.sqrt_mul (by positivity : 0 ≤ C + 2)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    nlinarith only [Real.sq_sqrt (mul_nonneg hm.le hR),
      mul_nonneg hm.le (Real.sqrt_nonneg (m * R))]
  · have hm₀ : m = 0 :=
      le_antisymm (le_of_not_gt hm) (integral_nonneg fun _ => norm_nonneg _)
    have he := nash_integral_sq_norm_le g
    simp only [hg, hgm, hm₀, mul_zero] at he
    simpa only [hm₀, Real.sqrt_zero, zero_mul, add_zero, mul_zero] using Real.sqrt_le_sqrt he

variable {𝔤 E : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Internal (#97; TeX L13063–13066). Covariant Nash inequality for skew actions. -/
theorem exists_covariantNashConstant [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] :
    ∃ K : ℝ, 0 < K ∧
      ∀ (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E),
        (∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) →
        ∀ (B : Torus2 → OneFormVal 𝔤) (φ : Torus2 → E),
          ContDiff ℝ 1 (B ∘ torusProj) → ContDiff ℝ 1 (φ ∘ torusProj) →
          let mass := ∫ x, ‖φ x‖
          let energy := ∫ x, ‖φ x‖ ^ 2
          let gradientEnergy := ∑ j : Fin 2, ∫ x, ‖covD act B j φ x‖ ^ 2
          Real.sqrt energy ≤ K * (mass + Real.sqrt mass * Real.rpow gradientEnergy (1 / 4)) := by
  obtain ⟨K, hK, hNash⟩ := exists_scalarNashConstant
  refine ⟨K, hK, ?_⟩
  intro act hact B φ hB hφ mass energy gradientEnergy
  have hφc := continuous_of_continuous_comp_torusProj hφ.continuous
  have hCov (j : Fin 2) : Continuous (covD act B j φ) :=
    continuous_of_continuous_comp_torusProj
      (contDiff_covD_comp_torusProj act (m := 0) (hB.of_le zero_le)
        (by simpa only [zero_add] using hφ) j).continuous
  have hGi (j : Fin 2) : Integrable (fun x => ‖covD act B j φ x‖ ^ 2) :=
    ((hCov j).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  -- The uniform regularization error gives an explicit upper bound on the mass.
  let M (ε : ℝ) := mass + Real.sqrt ε * (volume : Measure Torus2).real univ
  have hreg (ε : ℝ) (hε : 0 < ε) :
      Real.sqrt energy ≤ K * (M ε + Real.sqrt (M ε) * Real.rpow gradientEnergy (1 / 4)) := by
    let w (x : Torus2) := regularizedNorm ε (φ x)
    have hw : ContDiff ℝ 1 (w ∘ torusProj) :=
      ((hφ.norm_sq (𝕜 := ℝ)).add contDiff_const).sqrt fun _ =>
        (add_pos_of_nonneg_of_pos (sq_nonneg _) hε).ne'
    let f : C(Torus2, ℝ) := ⟨w, continuous_of_continuous_comp_torusProj hw.continuous⟩
    have hw₀ (x : Torus2) : 0 ≤ f x := Real.sqrt_nonneg _
    have hlow (x : Torus2) : ‖φ x‖ ≤ ‖f x‖ := by
      rw [Real.norm_of_nonneg (hw₀ x)]
      exact sub_nonneg.mp (regularizedNorm_error hε.le (φ x)).1
    have hMass : (∫ x, ‖f x‖) ≤ M ε := by
      calc
        _ ≤ ∫ x, ‖φ x‖ + Real.sqrt ε := by
          apply integral_mono
            (f.continuous.norm.integrable_of_hasCompactSupport (.of_compactSpace _))
            ((hφc.norm.add continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _))
          intro x
          change ‖f x‖ ≤ ‖φ x‖ + Real.sqrt ε
          rw [Real.norm_of_nonneg (hw₀ x)]
          change regularizedNorm ε (φ x) ≤ _
          linarith only [(regularizedNorm_error hε.le (φ x)).2]
        _ = _ := by
          rw [integral_add (hφc.norm.integrable_of_hasCompactSupport (.of_compactSpace _))
            (integrable_const _), integral_const, smul_eq_mul, mul_comm _ (Real.sqrt ε)]
    have hEnergy : energy ≤ ∫ x, ‖f x‖ ^ 2 := by
      apply integral_mono
        ((hφc.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
        ((f.continuous.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
      exact fun x => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (hlow x)
    have hDi (j : Fin 2) : Integrable (fun x => (torusPartial j f x) ^ 2) :=
      ((continuous_torusPartial hw j).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hGrad : (∑ j : Fin 2, ∫ x, (torusPartial j f x) ^ 2) ≤ gradientEnergy := by
      dsimp only [gradientEnergy]
      rw [← integral_finsetSum _ (fun j _ => hDi j), ← integral_finsetSum _ (fun j _ => hGi j)]
      exact integral_mono (integrable_finsetSum _ fun j _ => hDi j)
        (integrable_finsetSum _ fun j _ => hGi j)
        (sum_sq_torusPartial_regularizedNorm_le_covD_of_skew act hact B hφ hε)
    have hGrad₀ : 0 ≤ ∑ j : Fin 2, ∫ x, (torusPartial j f x) ^ 2 :=
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    calc
      _ ≤ Real.sqrt (∫ x, ‖f x‖ ^ 2) := Real.sqrt_le_sqrt hEnergy
      _ ≤ _ := (hNash f hw).trans (mul_le_mul_of_nonneg_left
        (add_le_add hMass (mul_le_mul (Real.sqrt_le_sqrt hMass)
          (Real.rpow_le_rpow hGrad₀ hGrad (by norm_num)) (Real.rpow_nonneg hGrad₀ _)
          (Real.sqrt_nonneg _))) hK.le)
  have hM : Continuous M := continuous_const.add (Real.continuous_sqrt.mul continuous_const)
  have hRhs : Continuous (fun ε =>
      K * (M ε + Real.sqrt (M ε) * Real.rpow gradientEnergy (1 / 4))) :=
    (hM.add ((Real.continuous_sqrt.comp hM).mul continuous_const)).const_mul K
  have hT := (hRhs.continuousAt (x := 0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Real.sqrt energy ≤ K * (M ε + Real.sqrt (M ε) * Real.rpow gradientEnergy (1 / 4)) :=
    Filter.Eventually.mono self_mem_nhdsWithin fun ε hε => hreg ε hε
  simpa only [M, Real.sqrt_zero, zero_mul, add_zero] using ge_of_tendsto hT hle

end YangMillsGlobal

end
