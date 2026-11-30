/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.TorusProj

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.Unique
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeL1Smoothing
import YangMillsGlobal.Heat.PositiveTimeParametrix
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
import YangMillsGlobal.YMFlow.FlatHeat.SpectralEnergy

/-! # Covariant Sobolev inequalities on the two-torus -/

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

section GagliardoNirenbergSobolev

open scoped ENNReal

/-- Internal (#97; TeX L3420–3426). A continuous torus field has finite spatial norms. -/
private theorem gns_memLp {F : Type*} [NormedAddCommGroup F] {f : Torus2 → F}
    (hf : Continuous f) (p : ℝ≥0∞) : MemLp f p volume :=
  hf.memLp_of_hasCompactSupport (.of_compactSpace _)

/-- Internal (#97; TeX L3420–3426). Pointwise norm comparison in the spatial norm. -/
private theorem gns_lpNorm_le {F H : Type*} [NormedAddCommGroup F] [NormedAddCommGroup H]
    {f : Torus2 → F} {g : Torus2 → H} (hg : Continuous g) (p : ℝ≥0∞)
    (h : ∀ x, ‖f x‖ ≤ ‖g x‖) : lpNorm f p volume ≤ lpNorm g p volume := by
  rw [← lpNorm_norm hg.aestronglyMeasurable p]
  exact lpNorm_mono_real (gns_memLp hg.norm p) h

/-- Internal (#97; TeX L3420–3426). Interpolate a convolution row between mass and sup bounds. -/
private theorem gns_norm_integral_row_le {r q A M : ℝ} (hrq : r.HolderConjugate q)
    (hA : 0 ≤ A) (hM : 0 ≤ M) {k f : Torus2 → ℝ} (hk : Continuous k)
    (hf : Continuous f) (hsup : ∀ z, ‖k z‖ ≤ A) (hmass : (∫ z, ‖k z‖) ≤ M)
    (x : Torus2) :
    ‖∫ y, k (x - y) * f y‖ ≤
      A ^ (1 / r) * M ^ (1 / q) * lpNorm f (ENNReal.ofReal r) volume := by
  let row (y : Torus2) := ‖k (x - y)‖
  have hc : Continuous row := hk.norm.comp (continuous_const.sub continuous_id)
  have hn (y : Torus2) : 0 ≤ row y := norm_nonneg _
  have hp : 0 ≤ q - 1 := sub_nonneg.mpr hrq.symm.lt.le
  have hpow : (∫ y, row y ^ q) ≤ A ^ (q - 1) * M := by
    calc
      _ ≤ ∫ y, A ^ (q - 1) * row y := by
        apply integral_mono
          ((hc.rpow_const fun _ => Or.inr hrq.symm.nonneg).integrable_of_hasCompactSupport
            (.of_compactSpace _))
          ((hc.const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _))
        intro y
        change row y ^ q ≤ A ^ (q - 1) * row y
        have heq : row y ^ q = row y ^ (q - 1) * row y := by
          calc
            _ = row y ^ (q - 1) * row y ^ (1 : ℝ) := by
              rw [← Real.rpow_add_of_nonneg (hn y) hp zero_le_one, sub_add_cancel]
            _ = _ := by rw [Real.rpow_one]
        rw [heq]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hn y) (hsup _) hp) (hn y)
      _ ≤ _ := by
        rw [integral_const_mul]
        change A ^ (q - 1) * (∫ y, ‖k (x - y)‖) ≤ _
        rw [integral_sub_left_eq_self (fun z => ‖k z‖) volume x]
        exact mul_le_mul_of_nonneg_left hmass (Real.rpow_nonneg hA _)
  have he : (q - 1) * (1 / q) = 1 / r := by
    rw [sub_mul, one_mul, mul_one_div_cancel hrq.symm.ne_zero, one_div, one_div,
      hrq.symm.one_sub_inv]
  have hrow : (∫ y, row y ^ q) ^ (1 / q) ≤ A ^ (1 / r) * M ^ (1 / q) := by
    refine (Real.rpow_le_rpow (integral_nonneg fun y => Real.rpow_nonneg (hn y) _)
      hpow hrq.symm.one_div_nonneg).trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg hA _) hM, ← Real.rpow_mul hA, he]
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hrq.symm
    (.of_forall hn) (.of_forall fun y => norm_nonneg (f y))
    (gns_memLp hc (ENNReal.ofReal q)) (gns_memLp hf.norm (ENNReal.ofReal r))
  have hnorm : lpNorm f (ENNReal.ofReal r) volume = (∫ y, ‖f y‖ ^ r) ^ (1 / r) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_ne_zero_iff.mpr hrq.pos)
      ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable, ENNReal.toReal_ofReal hrq.nonneg, one_div]
  rw [hnorm]
  calc
    _ ≤ ∫ y, row y * ‖f y‖ := by
      simpa only [norm_mul] using
        (norm_integral_le_integral_norm (fun y => k (x - y) * f y))
    _ ≤ _ := hholder.trans (mul_le_mul_of_nonneg_right hrow (Real.rpow_nonneg
      (integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg (f y)) _) _))

/-- Internal (#97; TeX L3420–3426). Smoothness of the positive-time heat kernel lift. -/
private theorem gns_contDiff_heatKernel {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 2 (torusHeatKernel t ∘ torusProj) := by
  have hShift : MapsTo (fun y : Fin 2 → ℝ => (t, y)) univ (Ioi 0 ×ˢ univ) :=
    fun _ hy => ⟨ht, hy⟩
  exact (contDiffOn_univ.mp (contDiffOn_torusHeatKernel_lift.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn hShift)).of_le (by simp)

/-- Internal (#97; TeX L3420–3426). The derivative of the heat kernel has a smooth lift. -/
private theorem gns_contDiff_partial_heatKernel {t : ℝ} (ht : 0 < t) (j : Fin 2) :
    ContDiff ℝ 1 (torusPartial j (torusHeatKernel t) ∘ torusProj) := by
  have hK := gns_contDiff_heatKernel ht
  have heq : torusPartial j (torusHeatKernel t) ∘ torusProj =
      fun z => fderiv ℝ (torusHeatKernel t ∘ torusProj) z (Pi.single j 1) :=
    funext fun z => torusPartial_torusProj (hK.differentiable (by simp) z) j
  rw [heq]
  exact (hK.fderiv_right (by norm_num)).clm_apply contDiff_const

/-- Internal (#97; TeX L3420–3426). A reflected kernel row reverses the derivative sign. -/
private theorem gns_torusPartial_sub_left (k : Torus2 → ℝ) (j : Fin 2) (x y : Torus2) :
    torusPartial j (fun z => k (x - z)) y = -torusPartial j k (x - y) := by
  let row (s : ℝ) := k (x - y + Pi.single j (s : AddCircle (2 * Real.pi)))
  change deriv (fun s : ℝ => k (x - (y + Pi.single j (s : AddCircle (2 * Real.pi))))) 0 =
    -deriv row 0
  have he : (fun s : ℝ => k (x - (y + Pi.single j (s : AddCircle (2 * Real.pi))))) =
      fun s => row (-s) := by
    funext s
    simp only [row, AddCircle.coe_neg, Pi.single_neg]
    congr 1
    abel
  rw [he]
  simpa only [neg_zero] using deriv_comp_neg row 0

/-- Internal (#97; TeX L3420–3426). One periodic integration by parts on a kernel row. -/
private theorem gns_integral_torusPartial_sub_smul {k f : Torus2 → ℝ}
    (hk : ContDiff ℝ 1 (k ∘ torusProj)) (hf : ContDiff ℝ 1 (f ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    (∫ y, torusPartial j k (x - y) • f y) = ∫ y, k (x - y) • torusPartial j f y := by
  have hShift : ContDiff ℝ 1 ((fun y => k (x - y)) ∘ torusProj) := by
    obtain ⟨a, rfl⟩ := torusProj_surjective x
    have he : ((fun y => k (torusProj a - y)) ∘ torusProj) =
        (k ∘ torusProj) ∘ (fun z => a - z) := rfl
    rw [he]
    exact hk.comp (contDiff_const.sub contDiff_id)
  have h := integral_torusPartial_smul_eq_neg hShift hf j
  simp_rw [gns_torusPartial_sub_left, neg_smul, integral_neg] at h
  exact neg_injective h

/-- Internal (#97; TeX L3420–3426). Heat differentiation moves one derivative to the datum. -/
private theorem gns_hasDerivAt_flatHeat {t : ℝ} (ht : 0 < t) (f : C(Torus2, ℝ))
    (hf : ContDiff ℝ 1 (f ∘ torusProj)) (x : Torus2) :
    HasDerivAt (fun s => flatHeatEvolution (Real.toNNReal s) f x)
      (∑ j : Fin 2, ∫ y, torusPartial j (torusHeatKernel t) (x - y) *
        torusPartial j f y) t := by
  apply (hasDerivAt_flatHeatEvolution_time ht f x).congr_deriv
  simp_rw [deriv_torusHeatKernel_eq_sum_torusPartial ht, Finset.sum_smul]
  rw [integral_finsetSum _ (fun j _ => ?_)]
  · exact Finset.sum_congr rfl fun j _ => by
      simpa only [smul_eq_mul] using gns_integral_torusPartial_sub_smul
        (gns_contDiff_partial_heatKernel ht j) hf j x
  · exact (((continuous_torusPartial (gns_contDiff_partial_heatKernel ht j) j).comp
      (continuous_const.sub continuous_id)).smul f.continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)

/-- Internal (#97; TeX L3420–3426). Integrate the short-time derivative bound to time zero. -/
private theorem gns_norm_sub_le_of_deriv_bound {u : ℝ → ℝ} (hu : Continuous u)
    {t b D : ℝ} (ht : 0 < t) (hb : 0 < b)
    (hd : ∀ s ∈ Ioo 0 t, DifferentiableAt ℝ u s ∧ ‖deriv u s‖ ≤ D * s ^ (b - 1)) :
    ‖u t - u 0‖ ≤ (D / b) * t ^ b := by
  have hpow : -1 < b - 1 := by linarith
  have hi : IntervalIntegrable (fun s : ℝ => D * s ^ (b - 1)) volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' hpow).const_mul _
  calc
    _ ≤ ∫ s in 0..t, D * s ^ (b - 1) :=
      norm_sub_le_integral_of_norm_deriv_le_of_le ht.le hu.continuousOn
        (fun s hs => (hd s hs).1.differentiableWithinAt) (.of_forall fun s hs => (hd s hs).2) hi
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hpow),
        sub_add_cancel, Real.zero_rpow hb.ne', sub_zero]
      ring

/-- Internal (#97; TeX L3420–3426). Split the scalar sup bound at a positive heat time. -/
private theorem gns_exists_heat_split {r : ℝ} (hr : 2 < r) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      ∀ (f : C(Torus2, ℝ)), ContDiff ℝ 1 (f ∘ torusProj) →
        ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : Torus2,
          ‖f x‖ ≤ C * t ^ (-(1 / r)) * lpNorm f (ENNReal.ofReal r) volume +
            D * t ^ (1 / 2 - 1 / r) *
              lpNorm (fun y => WithLp.toLp 2 (fun j : Fin 2 => torusPartial j f y))
                (ENNReal.ofReal r) volume := by
  classical
  let q := Real.conjExponent r
  have hrq : r.HolderConjugate q := Real.HolderConjugate.conjExponent (by linarith)
  have hq : 1 / q = 1 - 1 / r := by rw [one_div, one_div, hrq.one_sub_inv]
  have hb : 0 < 1 / 2 - 1 / r := by
    have hr₀ : 0 < r := by linarith
    have : 1 / r < 1 / 2 := (div_lt_iff₀ hr₀).2 (by linarith)
    linarith
  obtain ⟨C, hC, hsup⟩ := exists_norm_torusHeatKernel_le_small
  choose A hA hAsup using exists_norm_torusPartial_torusHeatKernel_le_small
  choose M hM hMmass using exists_integral_norm_torusPartial_torusHeatKernel_le
  let c (j : Fin 2) := A j ^ (1 / r) * M j ^ (1 / q)
  have hc (j : Fin 2) : 0 ≤ c j :=
    mul_nonneg (Real.rpow_nonneg (hA j) _) (Real.rpow_nonneg (hM j) _)
  let S := ∑ j : Fin 2, c j
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => hc j
  refine ⟨C ^ (1 / r), S / (1 / 2 - 1 / r), Real.rpow_nonneg hC _, div_nonneg hS hb.le, ?_⟩
  intro f hf t ht ht₁ x
  let grad (y : Torus2) := WithLp.toLp 2 (fun j : Fin 2 => torusPartial j f y)
  let G := lpNorm grad (ENNReal.ofReal r) volume
  have hg : Continuous grad := (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    (continuous_pi fun j => continuous_torusPartial hf j)
  let u (s : ℝ) := flatHeatEvolution (Real.toNNReal s) f x
  have hu : Continuous u := (continuous_eval_const x).comp
    (continuous_flatHeatEvolution_apply.comp (continuous_real_toNNReal.prodMk continuous_const))
  have hu₀ : u 0 = f x := by
    simp only [u, Real.toNNReal_zero, flatHeatEvolution_zero, ContinuousLinearMap.id_apply]
  have hmain : ‖u t‖ ≤ C ^ (1 / r) * t ^ (-(1 / r)) *
      lpNorm f (ENNReal.ofReal r) volume := by
    have hsup' (z : Torus2) : ‖torusHeatKernel t z‖ ≤ C * t⁻¹ := hsup t ht ht₁ z
    have hmass : (∫ z, ‖torusHeatKernel t z‖) ≤ 1 := by
      simp only [Real.norm_of_nonneg (torusHeatKernel_pos ht _).le, integral_torusHeatKernel ht]
      rfl
    have h := gns_norm_integral_row_le hrq (mul_nonneg hC (inv_nonneg.mpr ht.le))
      zero_le_one (continuous_torusHeatKernel ht) f.continuous hsup' hmass x
    simpa only [u, flatHeatEvolution_apply_pos_kernel_sub
      (show (0 : ℝ) < (Real.toNNReal t : ℝ) by rwa [Real.coe_toNNReal _ ht.le]),
      Real.coe_toNNReal _ ht.le, smul_eq_mul, Real.one_rpow, mul_one,
      Real.mul_rpow hC (inv_nonneg.mpr ht.le), Real.inv_rpow ht.le, Real.rpow_neg ht.le] using h
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) :
      DifferentiableAt ℝ u s ∧ ‖deriv u s‖ ≤ (S * G) * s ^ ((1 / 2 - 1 / r) - 1) := by
    have hu' := gns_hasDerivAt_flatHeat hs.1 f hf x
    refine ⟨hu'.differentiableAt, ?_⟩
    rw [hu'.deriv]
    have hRow (j : Fin 2) :
        ‖∫ y, torusPartial j (torusHeatKernel s) (x - y) * torusPartial j f y‖ ≤
          c j * s ^ ((1 / 2 - 1 / r) - 1) * G := by
      have h := gns_norm_integral_row_le hrq
        (mul_nonneg (hA j) (Real.rpow_nonneg hs.1.le _))
        (mul_nonneg (hM j) (Real.rpow_nonneg hs.1.le _))
        (continuous_torusPartial ((gns_contDiff_heatKernel hs.1).of_le one_le_two) j)
        (continuous_torusPartial hf j) (hAsup j s hs.1 (hs.2.le.trans ht₁))
        (hMmass j s hs.1) x
      have he : (-(3 / 2 : ℝ)) * (1 / r) + (-(1 / 2 : ℝ)) * (1 / q) =
          (1 / 2 - 1 / r) - 1 := by rw [hq]; ring
      have hfactor :
          (A j * s ^ (-(3 / 2 : ℝ))) ^ (1 / r) *
            (M j * s ^ (-(1 / 2 : ℝ))) ^ (1 / q) = c j * s ^ ((1 / 2 - 1 / r) - 1) := by
        rw [Real.mul_rpow (hA j) (Real.rpow_nonneg hs.1.le _),
          Real.mul_rpow (hM j) (Real.rpow_nonneg hs.1.le _), ← Real.rpow_mul hs.1.le,
          ← Real.rpow_mul hs.1.le, ← he, Real.rpow_add hs.1]
        dsimp only [c]
        ring
      rw [hfactor] at h
      have hg' := gns_lpNorm_le hg (ENNReal.ofReal r) fun y => PiLp.norm_apply_le (grad y) j
      exact h.trans (mul_le_mul_of_nonneg_left hg' (mul_nonneg (hc j)
        (Real.rpow_nonneg hs.1.le _)))
    calc
      _ ≤ ∑ j : Fin 2, ‖∫ y, torusPartial j (torusHeatKernel s) (x - y) * torusPartial j f y‖ :=
        norm_sum_le _ _
      _ ≤ ∑ j : Fin 2, c j * s ^ ((1 / 2 - 1 / r) - 1) * G :=
        Finset.sum_le_sum fun j _ => hRow j
      _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
  have hdiff := gns_norm_sub_le_of_deriv_bound hu ht hb hd
  rw [hu₀, norm_sub_rev] at hdiff
  calc
    ‖f x‖ ≤ ‖u t‖ + ‖f x - u t‖ := norm_le_insert' _ _
    _ ≤ _ := by
      refine add_le_add hmain (hdiff.trans_eq ?_)
      ring

/-- Internal (#97; TeX L3420–3426). Optimize the heat time at the endpoint exponent. -/
private theorem gns_optimize_heat_split {θ r U G C D V : ℝ}
    (hθr : 2 / r ≤ θ) (hU : 0 < U) (hG : 0 ≤ G) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 →
      V ≤ C * t ^ (-(1 / r)) * U + D * t ^ (1 / 2 - 1 / r) * G) :
    V ≤ (1 + C + D) * (U + U ^ (1 - θ) * G ^ θ) := by
  have hmix : 0 ≤ U ^ (1 - θ) * G ^ θ :=
    mul_nonneg (Real.rpow_nonneg hU.le _) (Real.rpow_nonneg hG _)
  have hK : 0 ≤ 1 + C + D := by positivity
  by_cases hGU : G ≤ U
  · have hs := h 1 zero_lt_one le_rfl
    simp only [Real.one_rpow, mul_one] at hs
    calc
      V ≤ (C + D) * U := by nlinarith only [hs, mul_le_mul_of_nonneg_left hGU hD]
      _ ≤ (1 + C + D) * U := by gcongr; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hmix) hK
  · have hUG : U < G := lt_of_not_ge hGU
    have hG₀ : 0 < G := hU.trans hUG
    let s := U / G
    have hs : 0 < s := div_pos hU hG₀
    have hs₁ : s ≤ 1 := (div_le_one hG₀).2 hUG.le
    have hs₂ : s ^ 2 ≤ 1 := by simpa only [one_pow] using (sq_le_sq₀ hs.le zero_le_one).2 hs₁
    have htime := h (s ^ 2) (sq_pos_of_pos hs) hs₂
    have hmass : (s ^ 2) ^ (-(1 / r)) = s ^ (-(2 / r)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le, Nat.cast_ofNat]
      congr 1
      ring
    have hgrad : (s ^ 2) ^ (1 / 2 - 1 / r) * G = s ^ (-(2 / r)) * U := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le, Nat.cast_ofNat,
        show 2 * (1 / 2 - 1 / r) = -(2 / r) + 1 by ring, Real.rpow_add_one hs.ne']
      have hprod : s * G = U := div_mul_cancel₀ U hG₀.ne'
      rw [mul_assoc, hprod]
    have hpower : s ^ (-(2 / r)) * U ≤ U ^ (1 - θ) * G ^ θ := by
      calc
        _ ≤ s ^ (-θ) * U := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge hs hs₁ (neg_le_neg hθr)) hU.le
        _ = _ := by
          have he : s ^ (-θ) * U = (G / U) ^ θ * U := by
            rw [Real.rpow_neg hs.le, ← Real.inv_rpow hs.le, show s⁻¹ = G / U from inv_div U G]
          rw [he, Real.div_rpow hG hU.le, div_eq_mul_inv, ← Real.rpow_neg hU.le,
            mul_assoc, ← Real.rpow_add_one hU.ne', add_comm (-θ), ← sub_eq_add_neg, mul_comm]
    rw [hmass, mul_assoc C, mul_assoc D, hgrad, ← add_mul] at htime
    calc
      _ ≤ (C + D) * (U ^ (1 - θ) * G ^ θ) :=
        htime.trans (mul_le_mul_of_nonneg_left hpower (add_nonneg hC hD))
      _ ≤ (1 + C + D) * (U ^ (1 - θ) * G ^ θ) := by gcongr; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hU.le) hK

/-- Internal (#97; TeX L3420–3426). The scalar torus Sobolev interpolation bound. -/
private theorem gns_exists_scalar_constant {θ r : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hr : 1 ≤ r) (hθr : 2 / r ≤ θ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : C(Torus2, ℝ)), ContDiff ℝ 1 (f ∘ torusProj) →
      let U := lpNorm f (ENNReal.ofReal r) volume
      let G := lpNorm (fun y => WithLp.toLp 2 (fun j : Fin 2 => torusPartial j f y))
        (ENNReal.ofReal r) volume
      ∀ x : Torus2, ‖f x‖ ≤ K * (U + U ^ (1 - θ) * G ^ θ) := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hr₂ : 2 < r := (div_lt_one hr₀).mp (hθr.trans_lt hθ.2)
  obtain ⟨C, D, hC, hD, h⟩ := gns_exists_heat_split hr₂
  refine ⟨1 + C + D, by positivity, ?_⟩
  intro f hf U G x
  have hU : 0 ≤ U := lpNorm_nonneg
  have hG : 0 ≤ G := lpNorm_nonneg
  rcases hU.eq_or_lt with hU | hU
  · have hLp := gns_memLp f.continuous (ENNReal.ofReal r)
    have he := (lpNorm_eq_zero hLp (ENNReal.ofReal_ne_zero_iff.mpr hr₀)).mp hU.symm
    have hf₀ : (f : Torus2 → ℝ) = 0 := Measure.eq_of_ae_eq he f.continuous continuous_const
    change ‖(f : Torus2 → ℝ) x‖ ≤ _
    rw [hf₀]
    simp only [Pi.zero_apply, norm_zero]
    positivity
  · exact gns_optimize_heat_split hθr hU hG hC hD fun t ht ht₁ => h f hf t ht ht₁ x

/-- Internal (#97; TeX L3420–3426). Gauge-covariant Sobolev interpolation for skew actions. -/
theorem exists_covariantGNSConstant [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E]
    (θ r : ℝ) (_hθ : θ ∈ Ioo (0 : ℝ) 1) (_hr : 1 ≤ r) (_hθr : 2 / r ≤ θ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E),
        (∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) →
        ∀ (B : Torus2 → OneFormVal 𝔤) (φ : Torus2 → E),
          ContDiff ℝ 1 (B ∘ torusProj) → ContDiff ℝ 1 (φ ∘ torusProj) →
          let U := (eLpNorm φ (ENNReal.ofReal r) volume).toReal
          let G := (eLpNorm (fun x => (WithLp.toLp 2 (fun j : Fin 2 => covD act B j φ x) :
            OneFormVal E)) (ENNReal.ofReal r) volume).toReal
          (eLpNorm φ ∞ volume).toReal ≤ K * (U + Real.rpow U (1 - θ) * Real.rpow G θ) := by
  obtain ⟨K, hK, hScalar⟩ := gns_exists_scalar_constant _hθ _hr _hθr
  refine ⟨K, hK, ?_⟩
  intro act hact B φ hB hφ U G
  let p := ENNReal.ofReal r
  have hp : 1 ≤ p := by simpa only [p, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal _hr
  have hp₀ : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hφc := continuous_of_continuous_comp_torusProj hφ.continuous
  have hφp := gns_memLp hφc p
  have hφtop := gns_memLp hφc ∞
  let grad (x : Torus2) : OneFormVal E := WithLp.toLp 2 (fun j : Fin 2 => covD act B j φ x)
  have hCov (j : Fin 2) : Continuous (covD act B j φ) :=
    continuous_of_continuous_comp_torusProj
      (contDiff_covD_comp_torusProj act (m := 0) (hB.of_le zero_le)
        (by simpa only [zero_add] using hφ) j).continuous
  have hGrad : Continuous grad :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => E)).comp (continuous_pi hCov)
  have hU : 0 ≤ U := ENNReal.toReal_nonneg
  have hG : 0 ≤ G := ENNReal.toReal_nonneg
  let M (ε : ℝ) := U + Real.sqrt ε * (volume : Measure Torus2).real univ ^ p.toReal⁻¹
  have hMassCont : Continuous M := continuous_const.add (Real.continuous_sqrt.mul continuous_const)
  have hRhs : Continuous (fun ε => K * (M ε + M ε ^ (1 - θ) * G ^ θ)) :=
    (hMassCont.add (((Real.continuous_rpow_const (sub_nonneg.mpr _hθ.2.le)).comp hMassCont).mul
      continuous_const)).const_mul K
  have hReg (ε : ℝ) (hε : 0 < ε) (x : Torus2) :
      ‖φ x‖ ≤ K * (M ε + M ε ^ (1 - θ) * G ^ θ) := by
    have hM : 0 ≤ M ε := add_nonneg hU
      (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg measureReal_nonneg _))
    let w (y : Torus2) := regularizedNorm ε (φ y)
    have hw : ContDiff ℝ 1 (w ∘ torusProj) :=
      ((hφ.norm_sq (𝕜 := ℝ)).add contDiff_const).sqrt fun _ =>
        (add_pos_of_nonneg_of_pos (sq_nonneg _) hε).ne'
    let f : C(Torus2, ℝ) := ⟨w, continuous_of_continuous_comp_torusProj hw.continuous⟩
    have hw₀ (y : Torus2) : 0 ≤ w y := Real.sqrt_nonneg _
    have hMass : lpNorm f p volume ≤ M ε := by
      let g (y : Torus2) := ‖φ y‖ + Real.sqrt ε
      have hg : MemLp g p volume := gns_memLp (hφc.norm.add continuous_const) p
      calc
        _ ≤ lpNorm g p volume := lpNorm_mono_real hg fun y => by
          change ‖w y‖ ≤ g y
          rw [Real.norm_of_nonneg (hw₀ y)]
          exact (sub_le_iff_le_add.mp (regularizedNorm_error hε.le (φ y)).2).trans_eq (add_comm _ _)
        _ ≤ _ := by
          have h := lpNorm_add_le (g := fun _ => Real.sqrt ε) hφp.norm hp
          rw [lpNorm_norm hφc.aestronglyMeasurable p, lpNorm_const' hp₀ ENNReal.ofReal_ne_top,
            Real.norm_of_nonneg (Real.sqrt_nonneg ε)] at h
          exact h
    have hDerivative :
        lpNorm (fun y => WithLp.toLp 2 (fun j : Fin 2 => torusPartial j f y)) p volume ≤ G :=
      gns_lpNorm_le hGrad p (norm_torusPartial_regularizedNorm_le_covD_of_skew act hact B hφ hε)
    have hLower : ‖φ x‖ ≤ ‖f x‖ := by
      change ‖φ x‖ ≤ ‖w x‖
      rw [Real.norm_of_nonneg (hw₀ x)]
      exact sub_nonneg.mp (regularizedNorm_error hε.le (φ x)).1
    refine hLower.trans ((hScalar f hw x).trans (mul_le_mul_of_nonneg_left ?_ hK.le))
    exact add_le_add hMass (mul_le_mul
      (Real.rpow_le_rpow lpNorm_nonneg hMass (sub_nonneg.mpr _hθ.2.le))
      (Real.rpow_le_rpow lpNorm_nonneg hDerivative _hθ.1.le)
      (Real.rpow_nonneg lpNorm_nonneg _) (Real.rpow_nonneg hM _))
  have hBound (x : Torus2) : ‖φ x‖ ≤ K * (U + U ^ (1 - θ) * G ^ θ) := by
    have hT := (hRhs.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖φ x‖ ≤ K * (M ε + M ε ^ (1 - θ) * G ^ θ) :=
      Filter.Eventually.mono self_mem_nhdsWithin fun ε hε => hReg ε hε x
    simpa only [M, Real.sqrt_zero, zero_mul, add_zero] using ge_of_tendsto hT hle
  have hRhs₀ : 0 ≤ K * (U + U ^ (1 - θ) * G ^ θ) :=
    mul_nonneg hK.le (add_nonneg hU (mul_nonneg (Real.rpow_nonneg hU _) (Real.rpow_nonneg hG _)))
  have hTop := eLpNorm_le_of_ae_bound hφtop.aestronglyMeasurable (.of_forall hBound) (p := ∞)
  rw [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] at hTop
  simpa only [ENNReal.toReal_ofReal hRhs₀, Real.rpow_eq_pow] using
    (ENNReal.toReal_le_toReal hφtop.eLpNorm_ne_top ENNReal.ofReal_ne_top).2 hTop

end GagliardoNirenbergSobolev

end YangMillsGlobal

end
