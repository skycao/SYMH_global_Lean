/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffVarianceDefect
import YangMillsGlobal.Heat.KernelRowBounds
import YangMillsGlobal.Stochastic.CutoffVarianceCovariantRows
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.Stochastic.CylindricalDyadicReconstruction
import YangMillsGlobal.Stochastic.FlatBandSigmaDefect
import YangMillsGlobal.Stochastic.TransportedFlatBandCovariance
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-! # Summation and mixed-norm control of cutoff covariance -/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Interval TensorProduct Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y
local notation "eps" m => (((2 : ℝ) ^ m)⁻¹)

private theorem variance_restrict_source_eq_prod (t : ℝ) :
    (volume : Measure (ℝ × Torus2)).restrict (Prod.fst ⁻¹' Ioc 0 t) =
      ((volume : Measure ℝ).restrict (Ioo 0 t)).prod (volume : Measure Torus2) := by
  rw [restrict_Ioo_eq_restrict_Ioc, Measure.volume_eq_prod, ← Set.prod_univ,
    Measure.restrict_prod_eq_prod_univ]

private theorem variance_sum_band_weights {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : χ ∈ dyadicCutoffClass) (m : ℕ) {d : ℝ} (hd : d ∈ Icc (0 : ℝ) 1) :
    ∑ j ∈ Finset.range (m + 2), rhoEps ρ (eps m) d * χ (((2 : ℝ) ^ j) ^ 2 * d) =
      rhoEps ρ (eps m) d := by
  let K : ℝ → Torus2 → ℝ → Torus2 → ℝ →L[ℝ] ℝ := fun _ _ _ _ => ContinuousLinearMap.id ℝ ℝ
  have hLag : d - 0 ∈ Icc (0 : ℝ) 1 := by simpa only [sub_zero] using hd
  have h := sum_dyadic_lagLocalizedCovariantHeatKernel K hρ hχ.2.2.1 hχ.2.2.2 m
    (s := 0) (t := d) hLag 0 0
  have he : ((1 / 2 : ℝ) ^ m) = eps m := by rw [one_div, inv_pow]
  rw [he] at h
  have hh := congrArg (fun a : ℝ →L[ℝ] ℝ => a 1) h
  simpa only [lagLocalizedCovariantHeatKernel, K, sub_zero, sum_apply,
    smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one] using hh

/-- Internal (#106). The finite flat all-pairs partition reconstructs the
full regulated scalar covariance integrand on the source window. -/
theorem integrable_cutoffVariance_flat_source {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : χ ∈ dyadicCutoffClass) (m : ℕ) {t : ℝ} (ht : t ≤ 1) (x : Torus2) :
    IntegrableOn (fun z : ℝ × Torus2 =>
      rhoEps ρ (eps m) (t - z.1) ^ 2 * torusHeatKernel (t - z.1) (x - z.2) ^ 2)
      (Prod.fst ⁻¹' Ioc (0 : ℝ) t) := by
  let A := Finset.range (m + 2)
  let f (j k : ℕ) (z : ℝ × Torus2) :=
    flatBandLagWindow ρ χ (eps m) ((2 : ℝ) ^ j) ((2 : ℝ) ^ k) (t - z.1) *
      torusHeatKernel (t - z.1) (x - z.2) ^ 2
  have hF (j k : ℕ) : IntegrableOn (f j k) (Prod.fst ⁻¹' Ioc (0 : ℝ) t) := by
    simpa only [IntegrableOn, f, mul_one] using
      integrable_flatBandLagWindow_mul hρ.1.continuous hχ.1.continuous
        hχ.2.2.1 (eps m) ((2 : ℝ) ^ j) ((2 : ℝ) ^ k) t x (Φ := fun _ => (1 : ℝ))
        measurable_const zero_le_one (fun _ => abs_one.le)
  have hsum : IntegrableOn (fun z => ∑ j ∈ A, ∑ k ∈ A, f j k z) (Prod.fst ⁻¹' Ioc 0 t) :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hF j k
  apply hsum.congr
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (ℝ × Torus2)))
    (measurableSet_Ioc.preimage measurable_fst)] with z hz
  have hz' : z.1 ∈ Ioc 0 t := hz
  let d := t - z.1
  let g (j : ℕ) := rhoEps ρ (eps m) d * χ (((2 : ℝ) ^ j) ^ 2 * d)
  have hd : d ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hz'.2, (sub_le_self t hz'.1.le).trans ht⟩
  have hs : ∑ j ∈ A, g j = rhoEps ρ (eps m) d := variance_sum_band_weights hρ hχ m hd
  have he (j k : ℕ) : f j k z = g j * g k * torusHeatKernel d (x - z.2) ^ 2 := by
    dsimp only [f, g, flatBandLagWindow, d]
    ring
  simp_rw [he, ← Finset.sum_mul, ← Finset.mul_sum, hs]
  rw [← Finset.sum_mul, hs, ← sq]

private theorem variance_flat_source_integral_eq {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : χ ∈ dyadicCutoffClass) (m : ℕ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (x : Torus2) :
    (∫ z in Prod.fst ⁻¹' Ioc 0 t,
      rhoEps ρ (eps m) (t - z.1) ^ 2 * torusHeatKernel (t - z.1) (x - z.2) ^ 2) =
      ∫ d in (0 : ℝ)..t, rhoEps ρ (eps m) d ^ 2 * torusHeatKernel (2 * d) 0 := by
  have hI := integrable_cutoffVariance_flat_source hρ hχ m ht.2 x
  rw [IntegrableOn, variance_restrict_source_eq_prod] at hI
  let g (d : ℝ) := rhoEps ρ (eps m) d ^ 2 * torusHeatKernel (2 * d) 0
  have he := intervalIntegral.integral_comp_sub_left g (a := 0) (b := t) t
  rw [sub_self, sub_zero] at he
  rw [variance_restrict_source_eq_prod, integral_prod _ hI]
  change _ = ∫ d in (0 : ℝ)..t, g d
  rw [← he, intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  dsimp only [Prod.fst, Prod.snd, g]
  rw [integral_const_mul, integral_torusHeatKernel_sub_sq (sub_pos.mpr hs.2), two_mul]

private noncomputable def varianceTestError (I : Inputs S χ Ω) (t : ℝ) (x : Torus2)
    (u v : Y) (z : ℝ × Torus2) : ℝ :=
  let K := yKernel I.q I.p z.1 z.2 t x
  inner ℝ (K.adjoint u) (K.adjoint v) -
    torusHeatKernel (t - z.1) (x - z.2) ^ 2 * inner ℝ u v

private noncomputable def varianceRemainder (I : Inputs S χ Ω) (ϰ : ℝ) (m : ℕ) (t : ℝ)
    (x : Torus2) : Y₂ :=
  varianceDefect I ϰ m t x - cutoffFlatVarianceDefect I.ρ (eps m) t • noiseCovarianceTensor 𝔤 V

private theorem variance_actual_test_integrable (I : Inputs S χ Ω) {C₀ ϰ T₀ t : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ : 0 < kappaOf ϰ)
    (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀) (m : ℕ) (ht : t ∈ Ioc 0 I.T)
    (x : Torus2) (u v : Y) :
    IntegrableOn (fun z : ℝ × Torus2 => rhoEps I.ρ (eps m) (t - z.1) ^ 2 *
      inner ℝ ((yKernel I.q I.p z.1 z.2 t x).adjoint u) ((yKernel I.q I.p z.1 z.2 t x).adjoint v))
      (Prod.fst ⁻¹' Ioc (0 : ℝ) t) := by
  obtain ⟨F, hF, _⟩ := exists_ae_cutoffVariance_linearSum_rows I hχ hT₀ hκ hκ₁ hI m ht x
  let K (s : ℝ) (y : Torus2) := rhoEps I.ρ (eps m) (t - s) • yKernel I.q I.p s y t x
  let U : Lp Y 2 (volume : Measure (ℝ × Torus2)) := (cylindricalVectorTest F (innerSL ℝ u)).val
  let V₀ : Lp Y 2 (volume : Measure (ℝ × Torus2)) := (cylindricalVectorTest F (innerSL ℝ v)).val
  have hU := ae_cylindricalVectorTest_eq_adjoint K 0 t F u hF
  have hV := ae_cylindricalVectorTest_eq_adjoint K 0 t F v hF
  have h := L2.integrable_inner (𝕜 := ℝ) U V₀
  refine h.integrableOn.congr ?_
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc 0 t
  have hD : MeasurableSet D := measurableSet_Ioc.preimage measurable_fst
  filter_upwards [ae_restrict_of_ae hU, ae_restrict_of_ae hV,
    ae_restrict_mem (μ := (volume : Measure (ℝ × Torus2))) hD] with z hu hv hz
  change inner ℝ (U z) (V₀ z) = _
  change U z = D.indicator (fun z => (K z.1 z.2).adjoint u) z at hu
  change V₀ z = D.indicator (fun z => (K z.1 z.2).adjoint v) z at hv
  rw [hu, hv, indicator_of_mem hz, indicator_of_mem hz]
  simp only [K, adjoint_real_smul_apply, real_inner_smul_left, real_inner_smul_right]
  ring

private theorem variance_test_remainder_eq (I : Inputs S χ Ω) {C₀ ϰ T₀ t : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ : 0 < kappaOf ϰ)
    (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀) (m : ℕ) (ht : t ∈ Ioc 0 I.T)
    (x : Torus2) (u v : Y) :
    let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc 0 t
    let f := fun z : ℝ × Torus2 => rhoEps I.ρ (eps m) (t - z.1) ^ 2 * varianceTestError I t x u v z
    IntegrableOn f D ∧ inner ℝ (u ⊗ₜ[ℝ] v) (varianceRemainder I ϰ m t x) = ∫ z in D, f z := by
  intro D f
  have ht₁ : t ≤ 1 := ht.2.trans (hI.2.2.1.2.trans (hT₀.trans (by norm_num)))
  let K := fun z : ℝ × Torus2 => yKernel I.q I.p z.1 z.2 t x
  let A := fun z : ℝ × Torus2 => rhoEps I.ρ (eps m) (t - z.1) ^ 2 *
    inner ℝ ((K z).adjoint u) ((K z).adjoint v)
  let F := fun z : ℝ × Torus2 => rhoEps I.ρ (eps m) (t - z.1) ^ 2 *
    torusHeatKernel (t - z.1) (x - z.2) ^ 2
  have hA : IntegrableOn A D := variance_actual_test_integrable I hχ hT₀ hκ hκ₁ hI m ht x u v
  have hF : IntegrableOn F D := integrable_cutoffVariance_flat_source hI.2.2.2.1 hχ m ht₁ x
  have hF' : IntegrableOn (fun z => F z * inner ℝ u v) D := hF.mul_const _
  have he (z : ℝ × Torus2) : A z - F z * inner ℝ u v = f z := by
    dsimp only [A, F, K, f, varianceTestError]
    ring
  refine ⟨(hA.sub' hF').congr (Eventually.of_forall he), ?_⟩
  have hC := inner_tmul_varianceDefect I hχ hT₀ hκ hκ₁ hI m ht x u v
  change inner ℝ (u ⊗ₜ[ℝ] v) (varianceDefect I ϰ m t x) =
    (∫ z in D, A z) - sigmaSq I.ρ (eps m) * inner ℝ u v at hC
  have hFlat : cutoffFlatVarianceDefect I.ρ (eps m) t = (∫ z in D, F z) - sigmaSq I.ρ (eps m) := by
    unfold cutoffFlatVarianceDefect
    rw [variance_flat_source_integral_eq hI.2.2.2.1 hχ m ⟨ht.1, ht₁⟩ x]
  have hInner : inner ℝ (u ⊗ₜ[ℝ] v)
      (cutoffFlatVarianceDefect I.ρ (eps m) t • noiseCovarianceTensor 𝔤 V) =
    cutoffFlatVarianceDefect I.ρ (eps m) t * inner ℝ u v := by
    rw [real_inner_smul_right (u ⊗ₜ[ℝ] v) (noiseCovarianceTensor 𝔤 V),
      inner_tmul_noiseCovarianceTensor]
  unfold varianceRemainder
  rw [inner_sub_right, hC, hInner, hFlat, ← integral_congr_ae (Eventually.of_forall he)]
  rw [integral_sub hA hF', integral_mul_const]
  ring

private theorem variance_lintegral_flat_mass {d : ℝ} (hd : 0 < d) (x : Torus2) :
    (∫⁻ y : Torus2, ENNReal.ofReal (torusHeatKernel d (x - y))) = 1 := by
  have hc : Continuous (fun y : Torus2 => torusHeatKernel d (x - y)) :=
    (continuous_torusHeatKernel hd).comp (continuous_const.sub continuous_id)
  have hi : Integrable (fun y : Torus2 => torusHeatKernel d (x - y)) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun y => (torusHeatKernel_pos hd (x - y)).le)]
  have he : (∫ y : Torus2, torusHeatKernel d (x - y)) = 1 := by
    let τ := d.toNNReal
    have hτ : (τ : ℝ) = d := Real.coe_toNNReal _ hd.le
    have h := flatHeatEvolution_apply_pos_kernel_sub (t := τ)
      (show (0 : ℝ) < τ by rw [hτ]; exact hd) (ContinuousMap.const Torus2 (1 : ℝ)) x
    rw [flatHeatEvolution_const] at h
    simpa only [ContinuousMap.const_apply, smul_eq_mul, mul_one, hτ] using h.symm
  rw [he, ENNReal.ofReal_one]

private theorem variance_abs_source_integral_le {T t γ M : ℝ} (ht : 0 < t) (htT : t ≤ T)
    (hγ : γ ∈ Icc (0 : ℝ) (1 / 8)) (hM : 0 ≤ M) (x : Torus2)
    {f : ℝ × Torus2 → ℝ}
    (hf : ∀ s ∈ Ioo 0 t, ∀ y : Torus2, |f (s, y)| ≤
      (M * ((t - s) ^ (-γ) * cutoffVarianceLagEnvelope T t (t - s))) *
        torusHeatKernel (t - s) (x - y)) :
    |∫ z in Prod.fst ⁻¹' Ioc 0 t, f z| ≤ M * (10 * t ^ (-γ)) := by
  let g (d : ℝ) := M * (d ^ (-γ) * cutoffVarianceLagEnvelope T t d)
  let μ := (volume : Measure ℝ).restrict (Ioo 0 t)
  have hg₀ {d : ℝ} (hd : 0 < d) : 0 ≤ g d := by
    unfold g cutoffVarianceLagEnvelope
    refine mul_nonneg hM (mul_nonneg (Real.rpow_nonneg hd.le _) (add_nonneg ?_ ?_))
    · exact mul_nonneg (Real.rpow_nonneg (ht.trans_le htT).le _) (Real.rpow_nonneg hd.le _)
    · by_cases h : d ∈ Ioc (t / 2) t
      · rw [indicator_of_mem h]
        exact inv_nonneg.mpr hd.le
      · rw [indicator_of_notMem h]
  obtain ⟨hg, hgLe⟩ := cutoffVariance_lagEnvelope_integral_le ht htT hγ
  have hJ : IntervalIntegrable g volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr (hg.const_mul M)
  have hgS : Integrable (fun s => g (t - s)) μ := by
    have h := (hJ.comp_sub_left t).symm
    rw [sub_self, sub_zero] at h
    change IntegrableOn (fun s => g (t - s)) (Ioo 0 t)
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp h).mono_set Ioo_subset_Ioc_self
  have hL : (∫⁻ s, ENNReal.ofReal (g (t - s)) ∂μ) ≤ ENNReal.ofReal (M * (10 * t ^ (-γ))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hgS (by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
      exact hg₀ (sub_pos.mpr hs.2))]
    change ENNReal.ofReal (∫ s in Ioo 0 t, g (t - s)) ≤ _
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_comp_sub_left g, sub_self, sub_zero,
      intervalIntegral.integral_of_le ht.le]
    apply ENNReal.ofReal_le_ofReal
    unfold g
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hgLe hM
  rw [variance_restrict_source_eq_prod]
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM
    (mul_nonneg (by norm_num) (Real.rpow_nonneg ht.le _)))).mp
  rw [← Real.norm_eq_abs, ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_prod_le _).trans ?_)
  refine (lintegral_mono_ae ?_).trans hL
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
  have hd : 0 < t - s := sub_pos.mpr hs.2
  calc
    _ ≤ ∫⁻ y : Torus2, ENNReal.ofReal (g (t - s)) *
        ENNReal.ofReal (torusHeatKernel (t - s) (x - y)) := by
      apply lintegral_mono
      intro y
      change ‖f (s, y)‖ₑ ≤ ENNReal.ofReal (g (t - s)) *
        ENNReal.ofReal (torusHeatKernel (t - s) (x - y))
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (hg₀ hd)]
      exact ENNReal.ofReal_le_ofReal (hf s hs y)
    _ = _ := by
      have hc : Continuous (fun y : Torus2 => torusHeatKernel (t - s) (x - y)) :=
        (continuous_torusHeatKernel hd).comp (continuous_const.sub continuous_id)
      rw [lintegral_const_mul _ hc.measurable.ennreal_ofReal,
        variance_lintegral_flat_mass hd, mul_one]

private theorem variance_dyadic_cutoff_le (m j : ℕ) (h : j ≤ m) : (eps m) ≤ (eps j) :=
  inv_anti₀ (pow_pos (by norm_num : (0 : ℝ) < 2) j)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h)

private theorem variance_weight_abs_sub_le {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (m j : ℕ) {d γ : ℝ} (hd : 0 < d) (hγ : 0 ≤ γ) :
    |rhoEps ρ (eps m) d ^ 2 - rhoEps ρ (eps j) d ^ 2| ≤
      (2 * (eps (min m j)) ^ 2) ^ γ * d ^ (-γ) := by
  let e := eps (min m j)
  have hε (k : ℕ) : 0 < eps k := inv_pos.mpr (pow_pos (by norm_num) _)
  by_cases h : 2 * e ^ 2 ≤ d
  · have hm : 2 * (eps m) ^ 2 ≤ d := (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hε m).le (variance_dyadic_cutoff_le m _ (min_le_left _ _)) 2)
      zero_le_two).trans h
    have hj : 2 * (eps j) ^ 2 ≤ d := (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hε j).le (variance_dyadic_cutoff_le j _ (min_le_right _ _)) 2)
      zero_le_two).trans h
    rw [rhoEps_eq_one_of_two_sq_le_lag hρ (hε m) hm, rhoEps_eq_one_of_two_sq_le_lag hρ (hε j) hj,
      sub_self, abs_zero]
    exact mul_nonneg (Real.rpow_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) _)
      (Real.rpow_nonneg hd.le _)
  · have hm := rhoEps_mem_Icc_of_nonneg_lag (ε := eps m) hρ hd.le
    have hj := rhoEps_mem_Icc_of_nonneg_lag (ε := eps j) hρ hd.le
    have hOne : |rhoEps ρ (eps m) d ^ 2 - rhoEps ρ (eps j) d ^ 2| ≤ 1 := abs_le.mpr
      ⟨by linarith only [sq_nonneg (rhoEps ρ (eps m) d), pow_le_one₀ hj.1 hj.2 (n := 2)],
        by linarith only [sq_nonneg (rhoEps ρ (eps j) d), pow_le_one₀ hm.1 hm.2 (n := 2)]⟩
    refine hOne.trans ?_
    calc
      1 = d ^ γ * d ^ (-γ) := by rw [← Real.rpow_add hd, add_neg_cancel, Real.rpow_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hd.le (le_of_not_ge h) hγ) (Real.rpow_nonneg hd.le _)

private theorem variance_late_lag_eq {T d : ℝ} (hT : 0 < T) (hd : 0 < d) :
    (d / T) ^ (1 / 4 : ℝ) / d = T ^ (-(1 / 4 : ℝ)) * d ^ (-(3 / 4 : ℝ)) := by
  rw [Real.div_rpow hd.le hT.le, div_div]
  calc
    d ^ (1 / 4 : ℝ) / (T ^ (1 / 4 : ℝ) * d) =
      (T ^ (1 / 4 : ℝ))⁻¹ * (d ^ (1 / 4 : ℝ) * d⁻¹) := by
        field_simp [hd.ne', (Real.rpow_pos_of_pos hT (1 / 4 : ℝ)).ne']
    _ = _ := by
      rw [← Real.rpow_neg hT.le, ← Real.rpow_neg_one, ← Real.rpow_add hd]
      congr 2
      ring

private theorem variance_early_le_lagEnvelope {T t s : ℝ} (hT : 0 ≤ T) (hs : s ∈ Ioo 0 t)
    (hEarly : s < t - s) : (t - s)⁻¹ ≤ cutoffVarianceLagEnvelope T t (t - s) := by
  have hmem : t - s ∈ Ioc (t / 2) t := ⟨by linarith only [hEarly], sub_le_self _ hs.1.le⟩
  unfold cutoffVarianceLagEnvelope
  rw [indicator_of_mem hmem]
  exact le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hT _)
    (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _))

private theorem variance_late_le_lagEnvelope {T t d : ℝ} (hT : 0 < T) (hd : 0 < d) :
    (d / T) ^ (1 / 4 : ℝ) / d ≤ cutoffVarianceLagEnvelope T t d := by
  rw [variance_late_lag_eq hT hd, cutoffVarianceLagEnvelope]
  apply le_add_of_nonneg_right
  by_cases h : d ∈ Ioc (t / 2) t
  · rw [indicator_of_mem h]
    exact inv_nonneg.mpr hd.le
  · rw [indicator_of_notMem h]

private theorem variance_test_error_bound (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∃ C > (0 : ℝ), ∀ {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω]
      (I : Inputs S χ Ω) {ϰ T₀ t : ℝ},
      T₀ ≤ 1 → roughDataWeightOf ϰ ∈ Icc (0 : ℝ) (1 / 2) → I.Admissible C₀ ϰ T₀ →
      t ∈ Ioc 0 I.T → ∀ (x : Torus2) (u v : Y), ∀ s ∈ Ioo 0 t, ∀ y : Torus2,
        |varianceTestError I t x u v (s, y)| ≤
          ((C * (I.T ^ (-deltaLossOf ϰ)) ^ 2 * (‖u‖ * ‖v‖)) *
            cutoffVarianceLagEnvelope I.T t (t - s)) * torusHeatKernel (t - s) (x - y) := by
  obtain ⟨C₁, hC₁, hEarly⟩ := exists_cutoffVariance_earlyKernel_covariance_le S
  filter_upwards [eventually_cutoffVariance_lateKernel_covariance_le S,
    eventually_ge_atTop (2 * ‖S.bracket.toContinuousBilinearMap‖)] with C₀ hLate hC₀
  obtain ⟨C₂, hC₂, hLate⟩ := hLate
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, ?_⟩
  intro χ Ω _ I ϰ T₀ t hT₀ hα hI ht x u v s hs y
  let G := I.T ^ (-deltaLossOf ϰ)
  let p := torusHeatKernel (t - s) (x - y)
  let B := ‖u‖ * ‖v‖
  let E := cutoffVarianceLagEnvelope I.T t (t - s)
  have hp : 0 ≤ p := (torusHeatKernel_pos (sub_pos.mpr hs.2) _).le
  have hB : 0 ≤ B := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hT : 0 < I.T := hI.2.2.1.1
  have hScale {D d : ℝ} (hD : D ≤ C₁ + C₂) (hD₀ : 0 ≤ D) (hd₀ : 0 ≤ d) (hd : d ≤ E) :
      (D * G ^ 2 * p * d) * B ≤ ((C₁ + C₂) * G ^ 2 * B * E) * p := by
    calc
      _ = (D * G ^ 2 * B * d) * p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (sq_nonneg _)) hB) hd
        hd₀
        (mul_nonneg (mul_nonneg (add_nonneg hC₁.le hC₂.le) (sq_nonneg _)) hB)) hp
  by_cases h : t - s ≤ s
  · have hh := hLate I hT₀ hα hI hs.1 hs.2 ht.2 h x y u v
    exact hh.trans (hScale (le_add_of_nonneg_left hC₁.le) hC₂.le
      (div_nonneg (Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr hs.2.le) hT.le) _)
        (sub_nonneg.mpr hs.2.le))
      (variance_late_le_lagEnvelope hT (sub_pos.mpr hs.2)))
  · have hh := hEarly I hC₀ hT₀ hI hs.1 hs.2 ht.2 x y u v
    refine hh.trans ?_
    rw [div_eq_mul_inv]
    exact hScale (le_add_of_nonneg_right hC₂.le) hC₁.le (inv_nonneg.mpr (sub_nonneg.mpr hs.2.le))
      (variance_early_le_lagEnvelope hT.le hs (lt_of_not_ge h))

private theorem variance_test_remainder_bounds (I : Inputs S χ Ω) {C₀ ϰ T₀ t γ M : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ : 0 < kappaOf ϰ)
    (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀) (ht : t ∈ Ioc 0 I.T)
    (hγ : γ ∈ Icc (0 : ℝ) (1 / 8)) (hM : 0 ≤ M) (x : Torus2) (u v : Y)
    (hEnv : ∀ s ∈ Ioo 0 t, ∀ y : Torus2, |varianceTestError I t x u v (s, y)| ≤
      (M * cutoffVarianceLagEnvelope I.T t (t - s)) * torusHeatKernel (t - s) (x - y))
    (m j : ℕ) :
    |inner ℝ (u ⊗ₜ[ℝ] v) (varianceRemainder I ϰ m t x)| ≤ 10 * M ∧
    |inner ℝ (u ⊗ₜ[ℝ] v) (varianceRemainder I ϰ m t x - varianceRemainder I ϰ j t x)| ≤
      (10 * M * (2 : ℝ) ^ γ) * (eps (min m j)) ^ (2 * γ) * t ^ (-γ) := by
  obtain ⟨hm, heₘ⟩ := variance_test_remainder_eq I hχ hT₀ hκ hκ₁ hI m ht x u v
  obtain ⟨hj, heⱼ⟩ := variance_test_remainder_eq I hχ hT₀ hκ hκ₁ hI j ht x u v
  have hρ := hI.2.2.2.1
  constructor
  · rw [heₘ]
    have h := variance_abs_source_integral_le ht.1 ht.2
      (show (0 : ℝ) ∈ Icc 0 (1 / 8) by norm_num) hM x (f := fun z =>
        rhoEps I.ρ (eps m) (t - z.1) ^ 2 * varianceTestError I t x u v z) (by
      intro s hs y
      have hd := sub_nonneg.mpr hs.2.le
      have hr := rhoEps_mem_Icc_of_nonneg_lag (ε := eps m) hρ hd
      dsimp only
      rw [neg_zero, Real.rpow_zero, one_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hr.1 hr.2 (n := 2))).trans
        (hEnv s hs y))
    simpa only [neg_zero, Real.rpow_zero, mul_one, mul_comm M 10] using h
  · rw [inner_sub_right, heₘ, heⱼ, ← integral_sub hm hj]
    let e := eps (min m j)
    let A := (2 * e ^ 2) ^ γ
    have he : 0 ≤ e := inv_nonneg.mpr (pow_nonneg (by norm_num) _)
    have hA : 0 ≤ A := Real.rpow_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) _
    have h := variance_abs_source_integral_le ht.1 ht.2 hγ (mul_nonneg hM hA) x
      (f := fun z => rhoEps I.ρ (eps m) (t - z.1) ^ 2 * varianceTestError I t x u v z -
        rhoEps I.ρ (eps j) (t - z.1) ^ 2 * varianceTestError I t x u v z) (by
      intro s hs y
      have hd := sub_pos.mpr hs.2
      dsimp only
      rw [← sub_mul, abs_mul]
      calc
        _ ≤ (A * (t - s) ^ (-γ)) * ((M * cutoffVarianceLagEnvelope I.T t (t - s)) *
            torusHeatKernel (t - s) (x - y)) :=
          mul_le_mul (variance_weight_abs_sub_le hρ m j hd hγ.1) (hEnv s hs y)
            (abs_nonneg _) (mul_nonneg hA (Real.rpow_nonneg hd.le _))
        _ = _ := by ring)
    refine h.trans_eq ?_
    have hAeq : A = (2 : ℝ) ^ γ * e ^ (2 * γ) := by
      dsimp only [A]
      rw [Real.mul_rpow zero_le_two (sq_nonneg _), ← Real.rpow_natCast, ← Real.rpow_mul he]
      norm_num
    rw [hAeq]
    change M * ((2 : ℝ) ^ γ * e ^ (2 * γ)) * (10 * t ^ (-γ)) = _
    ring

private theorem variance_tensor_norm_le (w : Y₂) {A : ℝ}
    (hA : ∀ i j, |inner ℝ ((stdOrthonormalBasis ℝ Y) i ⊗ₜ[ℝ]
      (stdOrthonormalBasis ℝ Y) j) w| ≤ A) :
    ‖w‖ ≤ (Module.finrank ℝ Y : ℝ) ^ 2 * A := by
  let e := stdOrthonormalBasis ℝ Y
  let b := e.tensorProduct e
  rw [← b.sum_repr' w]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k : Fin (Module.finrank ℝ Y) × Fin (Module.finrank ℝ Y), A := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_smul, b.norm_eq_one, mul_one, Real.norm_eq_abs]
      rw [show b k = e k.1 ⊗ₜ[ℝ] e k.2 from OrthonormalBasis.tensorProduct_apply' _ _ _]
      exact hA k.1 k.2
    _ = _ := by simp [pow_two]

private theorem variance_remainder_pointwise (I : Inputs S χ Ω) {C₀ ϰ T₀ t γ D : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ : 0 < kappaOf ϰ)
    (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀) (ht : t ∈ Ioc 0 I.T)
    (hγ : γ ∈ Icc (0 : ℝ) (1 / 8)) (hD : 0 ≤ D) (x : Torus2)
    (hEnv : ∀ (u v : Y), ∀ s ∈ Ioo 0 t, ∀ y : Torus2,
      |varianceTestError I t x u v (s, y)| ≤
        ((D * (‖u‖ * ‖v‖)) * cutoffVarianceLagEnvelope I.T t (t - s)) *
          torusHeatKernel (t - s) (x - y))
    (m j : ℕ) :
    let N := (Module.finrank ℝ Y : ℝ) ^ 2
    ‖varianceRemainder I ϰ m t x‖ ≤ 10 * N * D ∧
    ‖varianceRemainder I ϰ m t x - varianceRemainder I ϰ j t x‖ ≤
      (10 * N * D * (2 : ℝ) ^ γ) * (eps (min m j)) ^ (2 * γ) * t ^ (-γ) := by
  intro N
  let e := stdOrthonormalBasis ℝ Y
  have h i j := variance_test_remainder_bounds I hχ hT₀ hκ hκ₁ hI ht hγ hD x
    (e i) (e j) (by simpa only [e.norm_eq_one, mul_one] using hEnv (e i) (e j)) m j
  -- The basis indices vary while the cutoff indices stay fixed.
  have hTest (i k : Fin (Module.finrank ℝ Y)) :=
    variance_test_remainder_bounds I hχ hT₀ hκ hκ₁ hI ht hγ hD x (e i) (e k)
      (by simpa only [e.norm_eq_one, mul_one] using hEnv (e i) (e k)) m j
  constructor
  · refine (variance_tensor_norm_le _ (fun i k => (hTest i k).1)).trans_eq ?_
    change N * (10 * D) = _
    ring
  · refine (variance_tensor_norm_le _ (fun i k => (hTest i k).2)).trans_eq ?_
    change N * ((10 * D * (2 : ℝ) ^ γ) * (eps (min m j)) ^ (2 * γ) * t ^ (-γ)) = _
    ring

private noncomputable abbrev varianceMixedNorm (T q : ℝ) (f : ℝ → Torus2 → Y₂) : ℝ≥0∞ :=
  eLpNorm (fun t => eLpNorm (f t) ⊤ volume) (ENNReal.ofReal q) (volume.restrict (Icc 0 T))

private noncomputable abbrev varianceFlatField (I : Inputs S χ Ω) (m : ℕ) (t : ℝ)
    (_ : Torus2) : Y₂ :=
  cutoffFlatVarianceDefect I.ρ (eps m) t • noiseCovarianceTensor 𝔤 V

private theorem variance_eps_pos (m : ℕ) : 0 < eps m :=
  inv_pos.mpr (pow_pos (by norm_num) _)

private theorem variance_eps_le_one (m : ℕ) : (eps m) ≤ 1 :=
  (variance_dyadic_cutoff_le m 0 (Nat.zero_le _)).trans_eq (by norm_num)

private theorem variance_scalar_meas {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {T : ℝ}
    (hT : T ≤ 1) (m : ℕ) :
    AEStronglyMeasurable (cutoffFlatVarianceDefect ρ (eps m)) (volume.restrict (Icc 0 T)) :=
  ((continuousOn_cutoffFlatVarianceDefect hρ (variance_eps_pos m)).mono
    (Icc_subset_Icc_right hT)).aestronglyMeasurable measurableSet_Icc

private theorem variance_flat_meas (I : Inputs S χ Ω) (hρ : I.ρ ∈ mollifierClass)
    (hT : I.T ≤ 1) (m : ℕ) :
    AEStronglyMeasurable (Function.uncurry (varianceFlatField I m))
      ((volume.restrict (Icc 0 I.T)).prod (volume : Measure Torus2)) := by
  have h := (variance_scalar_meas hρ hT m).smul
    (aestronglyMeasurable_const (b := noiseCovarianceTensor 𝔤 V))
  exact h.comp_fst

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem variance_mixed_le_scalar {T q : ℝ} {f : ℝ → Torus2 → Y₂} {g : ℝ → ℝ}
    (hf : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Icc 0 T)).prod (volume : Measure Torus2)))
    (hfg : ∀ t ∈ Ioc 0 T, ∀ x, ‖f t x‖ ≤ g t) :
    varianceMixedNorm T q f ≤ eLpNorm g (ENNReal.ofReal q) (volume.restrict (Icc 0 T)) := by
  let μ := (volume : Measure ℝ).restrict (Icc 0 T)
  have hm : ∀ᵐ t ∂μ, t ∈ Ioc 0 T := by
    dsimp only [μ]
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioc
  apply eLpNorm_mono_enorm_ae (aestronglyMeasurable_cutoffVariance_spatialNorm hf)
  filter_upwards [hm, Measure.ae_ae_of_ae_prod hf.ae_eq_mk] with t ht hEq
  have hF : StronglyMeasurable (fun x : Torus2 => hf.mk (Function.uncurry f) (t, x)) :=
    hf.stronglyMeasurable_mk.comp_measurable (measurable_const.prodMk measurable_id)
  have hEq' : f t =ᵐ[(volume : Measure Torus2)] fun x => hf.mk (Function.uncurry f) (t, x) := hEq
  have hfₜ : AEStronglyMeasurable (f t) (volume : Measure Torus2) :=
    hF.aestronglyMeasurable.congr hEq'.symm
  rw [enorm_eq_self, eLpNorm_exponent_top hfₜ]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  exact ae_of_all _ fun x => by
    have hg : 0 ≤ g t := (norm_nonneg (f t x)).trans (hfg t ht x)
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg hg]
    exact ENNReal.ofReal_le_ofReal (hfg t ht x)

private theorem variance_time_power_memLp {q γ : ℝ} (hq : 0 < q) (hγ : γ * q < 1) :
    MemLp (fun t : ℝ => t ^ (-γ)) (ENNReal.ofReal q) (volume.restrict (Ioc 0 1)) := by
  have hm : AEStronglyMeasurable (fun t : ℝ => t ^ (-γ)) (volume.restrict (Ioc 0 1)) :=
    (measurable_id.pow_const _).aestronglyMeasurable
  refine (integrable_norm_rpow_iff hm (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top).mp ?_
  have hI : Integrable (fun t : ℝ => t ^ (-(γ * q))) (volume.restrict (Ioc 0 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith only [hγ]))
  refine hI.congr ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
  rw [ENNReal.toReal_ofReal hq.le, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht.1.le _),
    ← Real.rpow_mul ht.1.le, neg_mul]

private theorem variance_time_power_norm_le {q γ T : ℝ} (hT : T ≤ 1)
    (hp : MemLp (fun t : ℝ => t ^ (-γ)) (ENNReal.ofReal q) (volume.restrict (Ioc 0 1)))
    {A : ℝ} (hA : 0 ≤ A) :
    let g := fun t : ℝ => t ^ (-γ)
    let M := (eLpNorm g (ENNReal.ofReal q) (volume.restrict (Ioc 0 1))).toReal
    eLpNorm (fun t => A * g t) (ENNReal.ofReal q) (volume.restrict (Icc 0 T)) ≤
      ENNReal.ofReal (A * M) := by
  intro g M
  change eLpNorm (A • g) (ENNReal.ofReal q) (volume.restrict (Icc 0 T)) ≤ _
  rw [← restrict_Ioc_eq_restrict_Icc]
  refine (eLpNorm_mono_measure (A • g) (Measure.restrict_mono (Ioc_subset_Ioc_right hT) le_rfl)
    ).trans_eq ?_
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hA, ENNReal.ofReal_mul hA,
    ENNReal.ofReal_toReal hp.eLpNorm_ne_top]

private theorem variance_time_const_norm_le {q T : ℝ} (hq : 0 < q) (hT : T ≤ 1) {A : ℝ}
    (hA : 0 ≤ A) :
    eLpNorm (fun _ : ℝ => A) (ENNReal.ofReal q) (volume.restrict (Icc 0 T)) ≤ ENNReal.ofReal A := by
  rw [eLpNorm_const' _ (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top,
    Real.enorm_eq_ofReal hA]
  have hVol : (volume : Measure ℝ).restrict (Icc 0 T) univ ≤ 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
    exact ENNReal.ofReal_le_one.mpr hT
  rw [one_div]
  exact (mul_le_mul_of_nonneg_left
    (ENNReal.rpow_le_one hVol (inv_nonneg.mpr ENNReal.toReal_nonneg)) bot_le).trans_eq (mul_one _)

private theorem variance_parameters {ϰ : ℝ} (hϰ : 0 < ϰ) (hϰ₁ : ϰ < 1 / 2) :
    0 < kappaOf ϰ ∧ kappaOf ϰ ≤ 1 / 4 ∧ 0 ≤ deltaLossOf ϰ ∧ 2 * deltaLossOf ϰ ≤ 1 ∧
      roughDataWeightOf ϰ ∈ Icc (0 : ℝ) (1 / 2) := by
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ _
  have hκ₄ : kappaOf ϰ ≤ 1 / 4 := by
    unfold kappaOf
    refine (pow_le_pow_of_le_one hϰ.le (by linarith only [hϰ₁]) (by norm_num : 2 ≤ 64)).trans ?_
    exact (pow_le_pow_left₀ hϰ.le hϰ₁.le 2).trans (by norm_num)
  have hδ : 0 ≤ deltaLossOf ϰ := pow_nonneg hϰ.le _
  have hδ₂ : deltaLossOf ϰ ≤ 1 / 2 := by
    unfold deltaLossOf
    exact ((pow_le_pow_of_le_one hϰ.le (by linarith only [hϰ₁])
      (by norm_num : 1 ≤ 256)).trans_eq (pow_one _)).trans hϰ₁.le
  refine ⟨hκ, hκ₄, hδ, by linarith only [hδ₂], ?_⟩
  unfold roughDataWeightOf
  exact ⟨mul_nonneg zero_le_two hκ.le, by linarith only [hκ₄]⟩

private theorem variance_loss_sizes {T δ : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1)
    (hδ : 0 ≤ δ) (hδ₁ : 2 * δ ≤ 1) :
    (T ^ (-δ)) ^ 2 = T ^ (-2 * δ) ∧ T ^ (-2 * δ) ≤ T⁻¹ ∧ 1 ≤ T ^ (-2 * δ) := by
  refine ⟨?_, ?_, Real.one_le_rpow_of_pos_of_le_one_of_nonpos hT hT₁ (by linarith only [hδ])⟩
  · rw [← Real.rpow_mul_natCast hT.le]
    congr 1
    push_cast
    ring
  · rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by linarith only [hδ₁])

private theorem variance_remainder_meas (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ : 0 < kappaOf ϰ)
    (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀) (m : ℕ) :
    AEStronglyMeasurable (Function.uncurry (varianceRemainder I ϰ m))
      ((volume.restrict (Icc 0 I.T)).prod (volume : Measure Torus2)) :=
  (aestronglyMeasurable_varianceDefect I hχ hT₀ hκ hκ₁ hI m).sub
    (variance_flat_meas I hI.2.2.2.1 (hI.2.2.1.2.trans (hT₀.trans (by norm_num))) m)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem variance_remainder_mixed_bounds {T q γ A B : ℝ} {f : ℕ → ℝ → Torus2 → Y₂}
    (hq : 0 < q) (hT₁ : T ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : MemLp (fun t : ℝ => t ^ (-γ)) (ENNReal.ofReal q) (volume.restrict (Ioc 0 1)))
    (hm : ∀ m, AEStronglyMeasurable (Function.uncurry (f m))
      ((volume.restrict (Icc 0 T)).prod (volume : Measure Torus2)))
    (h : ∀ m j, ∀ t ∈ Ioc 0 T, ∀ x,
      ‖f m t x‖ ≤ A ∧ ‖f m t x - f j t x‖ ≤ B * (eps (min m j)) ^ (2 * γ) * t ^ (-γ)) :
    let M := (eLpNorm (fun t : ℝ => t ^ (-γ)) (ENNReal.ofReal q)
      (volume.restrict (Ioc 0 1))).toReal
    MixedNormControl T q f A (B * M) (2 * γ) := by
  intro M
  refine ⟨hm, iSup_le fun m => ?_, fun m j => ?_⟩
  · refine (variance_mixed_le_scalar (hm m) (g := fun _ => A)
      (fun t ht x => (h m m t ht x).1)).trans (variance_time_const_norm_le hq hT₁ hA)
  · let e := (eps (min m j)) ^ (2 * γ)
    have he : 0 ≤ e := Real.rpow_nonneg (variance_eps_pos _).le _
    have hNorm := variance_mixed_le_scalar (T := T) (q := q) (f := f m - f j)
      ((hm m).sub (hm j)) (g := fun t => (B * e) * t ^ (-γ)) (fun t ht x => (h m j t ht x).2)
    refine hNorm.trans ((variance_time_power_norm_le hT₁ hp (mul_nonneg hB he)).trans_eq ?_)
    change ENNReal.ofReal (B * e * M) = ENNReal.ofReal (B * M * e)
    congr 1
    ring

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem variance_mixed_mono {T q A B A' B' b : ℝ} {f : ℕ → ℝ → Torus2 → Y₂}
    (h : MixedNormControl T q f A B b) (hA : A ≤ A') (hB : B ≤ B') :
    MixedNormControl T q f A' B' b :=
  ⟨h.1, h.2.1.trans (ENNReal.ofReal_le_ofReal hA), fun m j =>
    (h.2.2 m j).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hB
      (Real.rpow_nonneg (variance_eps_pos _).le _)))⟩

/-- Internal (#106; L11468–11474). The renormalized covariance defect minus its flat scalar
part is controlled in `L^{8/κ}_t L^∞_x`, uniformly and with a two-cutoff rate. -/
theorem cutoffVarianceDefect_covariantRemainder_control
    (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ} (_hχ : χ ∈ dyadicCutoffClass) :
    UniformBound S χ (fun I ϰ C =>
      MixedNormControl I.T (8 / kappaOf ϰ)
        (fun m t x => varianceDefect I ϰ m t x -
          cutoffFlatVarianceDefect I.ρ (((2 : ℝ) ^ m)⁻¹) t • noiseCovarianceTensor 𝔤 V)
        (C * I.T ^ (-2 * deltaLossOf ϰ)) (C * I.T⁻¹) (kappaOf ϰ / 16)) := by
  unfold UniformBound
  filter_upwards [variance_test_error_bound S] with C₀ hC₀
  obtain ⟨C, hC, hEnv⟩ := hC₀
  filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with ϰ hϰ hϰ₁
  obtain ⟨hκ, hκ₄, hδ, hδ₁, hα⟩ := variance_parameters hϰ hϰ₁
  have hκ₁ : kappaOf ϰ < 1 := hκ₄.trans_lt (by norm_num)
  let q := 8 / kappaOf ϰ
  let γ := kappaOf ϰ / 32
  have hq : 0 < q := div_pos (by norm_num) hκ
  have hγ : γ ∈ Icc (0 : ℝ) (1 / 8) := ⟨div_nonneg hκ.le (by norm_num), by
    dsimp only [γ]
    linarith only [hκ₄]⟩
  have hγq : γ * q < 1 := by
    have he : γ * q = 1 / 4 := by
      dsimp only [γ, q]
      field_simp [hκ.ne']
      ring
    rw [he]
    norm_num
  have hγ₂ : 2 * γ = kappaOf ϰ / 16 := by dsimp only [γ]; ring
  have hp := variance_time_power_memLp hq hγq
  let M := (eLpNorm (fun t : ℝ => t ^ (-γ)) (ENNReal.ofReal q)
    (volume.restrict (Ioc 0 1))).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  let N := (Module.finrank ℝ Y : ℝ) ^ 2
  let A := 10 * N * C
  let B := A * (2 : ℝ) ^ γ
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hC.le
  have hB : 0 ≤ B := mul_nonneg hA (Real.rpow_nonneg zero_le_two _)
  let D := 1 + (A + B * M)
  have hD : 0 < D := add_pos_of_pos_of_nonneg zero_lt_one (add_nonneg hA (mul_nonneg hB hM))
  refine ⟨1 / 128, by norm_num, D, hD, ?_⟩
  intro Ω _ I hI
  have hT : 0 < I.T := hI.2.2.1.1
  have hT₁ : I.T ≤ 1 := hI.2.2.1.2.trans (by norm_num)
  obtain ⟨hG, hG₁, _⟩ := variance_loss_sizes hT hT₁ hδ hδ₁
  let G := (I.T ^ (-deltaLossOf ϰ)) ^ 2
  have hG₀ : 0 ≤ G := sq_nonneg _
  have hSize : A * G ≤ D * I.T ^ (-2 * deltaLossOf ϰ) := by
    change G = _ at hG
    rw [← hG]
    exact mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right (mul_nonneg hB hM)).trans (le_add_of_nonneg_left zero_le_one)) hG₀
  have hRate : B * G * M ≤ D * I.T⁻¹ := by
    have hCoeff : B * M ≤ D :=
      (le_add_of_nonneg_left hA).trans (le_add_of_nonneg_left zero_le_one)
    have hG' : G ≤ I.T⁻¹ := hG.le.trans hG₁
    calc
      B * G * M = (B * M) * G := by ring
      _ ≤ D * I.T⁻¹ := mul_le_mul hCoeff hG' hG₀ hD.le
  have hMixed : MixedNormControl I.T q (varianceRemainder I ϰ)
      (A * G) (B * G * M) (2 * γ) := by
    refine variance_remainder_mixed_bounds hq hT₁ (mul_nonneg hA hG₀) (mul_nonneg hB hG₀) hp
      (variance_remainder_meas I _hχ le_rfl hκ hκ₁ hI) ?_
    intro m j t ht x
    have hh := variance_remainder_pointwise I _hχ le_rfl hκ hκ₁ hI ht hγ
      (mul_nonneg hC.le hG₀) x (fun u v => hEnv I (by norm_num) hα hI ht x u v) m j
    have hAeq : 10 * N * (C * G) = A * G := by dsimp only [A]; ring
    have hBeq : 10 * N * (C * G) * (2 : ℝ) ^ γ = B * G := by dsimp only [B, A]; ring
    change ‖varianceRemainder I ϰ m t x‖ ≤ 10 * N * (C * G) ∧
      ‖varianceRemainder I ϰ m t x - varianceRemainder I ϰ j t x‖ ≤
        (10 * N * (C * G) * (2 : ℝ) ^ γ) * (eps (min m j)) ^ (2 * γ) * t ^ (-γ) at hh
    rwa [hBeq, hAeq] at hh
  rw [hγ₂] at hMixed
  exact variance_mixed_mono hMixed hSize hRate

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem variance_mixed_const_smul {T q : ℝ} {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc 0 T))) (v : Y₂) :
    varianceMixedNorm T q (fun t _ => f t • v) =
      ENNReal.ofReal ‖v‖ * eLpNorm f (ENNReal.ofReal q) (volume.restrict (Icc 0 T)) := by
  have h (t : ℝ) : eLpNorm (fun _ : Torus2 => f t • v) ⊤ volume = ‖‖v‖ * f t‖ₑ := by
    rw [eLpNorm_const _ ENNReal.top_ne_zero (NeZero.ne (volume : Measure Torus2))]
    simp only [ENNReal.toReal_top, one_div, inv_zero, ENNReal.rpow_zero, one_mul,
      ← ofReal_norm, norm_smul, Real.norm_eq_abs, abs_mul, abs_norm, mul_comm]
  unfold varianceMixedNorm
  simp_rw [h]
  have hMeas : AEStronglyMeasurable (fun t => ‖v‖ * f t) (volume.restrict (Icc 0 T)) :=
    aestronglyMeasurable_const.mul hf
  rw [eLpNorm_enorm _ hMeas]
  change eLpNorm (‖v‖ • f) _ _ = _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (norm_nonneg v)]

private theorem variance_max_eps (m j : ℕ) : max (eps m) (eps j) = eps (min m j) := by
  rcases le_total m j with h | h
  · rw [min_eq_left h, max_eq_left (variance_dyadic_cutoff_le j m h)]
  · rw [min_eq_right h, max_eq_right (variance_dyadic_cutoff_le m j h)]

private theorem variance_flat_mixed_control {q : ℝ} (hq : 1 ≤ q) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω),
      I.ρ ∈ mollifierClass → 0 < I.T → I.T ≤ 1 →
        MixedNormControl I.T q (varianceFlatField I) C C (1 / (2 * q)) := by
  obtain ⟨D, hD, hNorm⟩ := exists_eLpNorm_cutoffFlatVarianceDefect_bounds hq
  let v := noiseCovarianceTensor 𝔤 V
  let C := ‖v‖ * D + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (mul_nonneg (norm_nonneg v) hD.le) zero_lt_one
  have hCD : ‖v‖ * D ≤ C := le_add_of_nonneg_right zero_le_one
  refine ⟨C, hC, ?_⟩
  intro Ω _ I hρ hT hT₁
  have h (m j : ℕ) := hNorm I.ρ hρ hT hT₁ (variance_eps_pos m) (variance_eps_le_one m)
    (variance_eps_pos j) (variance_eps_le_one j)
  refine ⟨variance_flat_meas I hρ hT₁, iSup_le fun m => ?_, fun m j => ?_⟩
  · change varianceMixedNorm I.T q (fun t _ => cutoffFlatVarianceDefect I.ρ (eps m) t • v) ≤ _
    rw [variance_mixed_const_smul (variance_scalar_meas hρ hT₁ m)]
    exact (mul_le_mul_of_nonneg_left (h m m).1 bot_le).trans
      ((ENNReal.ofReal_mul (norm_nonneg v)).ge.trans (ENNReal.ofReal_le_ofReal hCD))
  · let f := cutoffFlatVarianceDefect I.ρ (eps m) - cutoffFlatVarianceDefect I.ρ (eps j)
    have he : varianceFlatField I m - varianceFlatField I j = fun t _ => f t • v := by
      funext t x
      simp only [Pi.sub_apply, varianceFlatField, f, v, sub_smul]
    change varianceMixedNorm I.T q (varianceFlatField I m - varianceFlatField I j) ≤ _
    rw [he, variance_mixed_const_smul ((variance_scalar_meas hρ hT₁ m).sub
      (variance_scalar_meas hρ hT₁ j))]
    have hh := (h m j).2
    rw [variance_max_eps] at hh
    refine (mul_le_mul_of_nonneg_left hh (show 0 ≤ ENNReal.ofReal ‖v‖ from bot_le)).trans ?_
    rw [← ENNReal.ofReal_mul (norm_nonneg v), ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCD
      (Real.rpow_nonneg (variance_eps_pos _).le _))

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem variance_add_control {T q A B C D b : ℝ} {f g : ℕ → ℝ → Torus2 → Y₂}
    (hq : 1 ≤ q) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : MixedNormControl T q f A B b) (hg : MixedNormControl T q g C D b) :
    MixedNormControl T q (f + g) (A + C) (B + D) b := by
  refine ⟨fun m => (hf.1 m).add (hg.1 m), iSup_le fun m => ?_, fun m j => ?_⟩
  · change varianceMixedNorm T q (f m + g m) ≤ _
    refine (cutoffVariance_mixedNorm_add_le hq (hf.1 m) (hg.1 m)).trans ?_
    rw [ENNReal.ofReal_add hA hC]
    exact add_le_add ((le_iSup (varianceMixedNorm T q ∘ f) m).trans hf.2.1)
      ((le_iSup (varianceMixedNorm T q ∘ g) m).trans hg.2.1)
  · have he : (f + g) m - (f + g) j = (f m - f j) + (g m - g j) := by
      rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    change varianceMixedNorm T q ((f + g) m - (f + g) j) ≤ _
    rw [he]
    refine (cutoffVariance_mixedNorm_add_le (T := T) (f := f m - f j) (g := g m - g j) hq
      ((hf.1 m).sub (hf.1 j))
      ((hg.1 m).sub (hg.1 j))).trans ?_
    let e := (eps (min m j)) ^ b
    have he₀ : 0 ≤ e := Real.rpow_nonneg (variance_eps_pos _).le _
    change _ ≤ ENNReal.ofReal ((B + D) * e)
    rw [add_mul, ENNReal.ofReal_add (mul_nonneg hB he₀) (mul_nonneg hD he₀)]
    exact add_le_add (hf.2.2 m j) (hg.2.2 m j)

/-- Internal (#106; L11468–11474). The renormalized covariance defect of the actual cutoff sum is
controlled in `L^{8/κ}_t L^∞_x`, uniformly and with a two-cutoff rate. -/
theorem cutoffVarianceDefect_control (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (_hχ : χ ∈ dyadicCutoffClass) :
    UniformBound S χ (fun I ϰ C =>
      MixedNormControl I.T (8 / kappaOf ϰ) (varianceDefect I ϰ)
        (C * I.T ^ (-2 * deltaLossOf ϰ)) (C * I.T⁻¹) (kappaOf ϰ / 16)) := by
  unfold UniformBound
  filter_upwards [cutoffVarianceDefect_covariantRemainder_control S _hχ] with C₀ hC₀
  filter_upwards [hC₀, eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with ϰ hR hϰ hϰ₁
  obtain ⟨T₀, hT₀, C, hC, hRem⟩ := hR
  obtain ⟨hκ, hκ₄, hδ, hδ₁, _⟩ := variance_parameters hϰ hϰ₁
  let q := 8 / kappaOf ϰ
  have hq : 1 ≤ q := (le_div_iff₀ hκ).2 (by linarith only [hκ₄])
  have hExp : 1 / (2 * q) = kappaOf ϰ / 16 := by
    dsimp only [q]
    field_simp [hκ.ne']
    ring
  obtain ⟨D, hD, hFlat⟩ := variance_flat_mixed_control (S := S) (χ := χ) hq
  refine ⟨T₀, hT₀, C + D, add_pos hC hD, ?_⟩
  intro Ω _ I hI
  have hT : 0 < I.T := hI.2.2.1.1
  have hT₁ : I.T ≤ 1 := hI.2.2.1.2.trans (hT₀.2.trans (by norm_num))
  obtain ⟨_, _, hG⟩ := variance_loss_sizes hT hT₁ hδ hδ₁
  have hInv : 1 ≤ I.T⁻¹ := (one_le_inv₀ hT).2 hT₁
  have hF := hFlat I hI.2.2.2.1 hT hT₁
  rw [hExp] at hF
  have hR' : MixedNormControl I.T q (varianceRemainder I ϰ)
      (C * I.T ^ (-2 * deltaLossOf ϰ)) (C * I.T⁻¹) (kappaOf ϰ / 16) := hRem I hI
  have hSum := variance_add_control hq (mul_nonneg hC.le (Real.rpow_nonneg hT.le _))
    (mul_nonneg hC.le (inv_nonneg.mpr hT.le)) hD.le hD.le hR' hF
  have he : varianceRemainder I ϰ + varianceFlatField I = varianceDefect I ϰ := by
    funext m t x
    exact sub_add_cancel _ _
  rw [he] at hSum
  apply variance_mixed_mono hSum
  · rw [add_mul]
    exact add_le_add_right ((mul_one D).symm.le.trans (mul_le_mul_of_nonneg_left hG hD.le)) _
  · rw [add_mul]
    exact add_le_add_right ((mul_one D).symm.le.trans (mul_le_mul_of_nonneg_left hInv hD.le)) _

end YangMillsGlobal.Proofs.CutoffEnhancement

end
