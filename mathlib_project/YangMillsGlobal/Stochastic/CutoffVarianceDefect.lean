/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffEnhancementRealizations
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import YangMillsGlobal.Stochastic.CylindricalKernelLimit
import YangMillsGlobal.Stochastic.CutoffLinearJetMoments
import YangMillsGlobal.Stochastic.CutoffLinearMultiplier
import YangMillsGlobal.Stochastic.CutoffVarianceCovariantRows
import YangMillsGlobal.Heat.BackwardKernelEquation
import YangMillsGlobal.LocalTheory.SolutionNormSeries
import YangMillsGlobal.LocalTheory.SpaceTimeWordCalculus
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.Stochastic.CylindricalDyadicReconstruction
public import YangMillsGlobal.Stochastic.FlatVarianceRenormalization
import YangMillsGlobal.Stochastic.TransportedFlatBandCovariance
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Bochner covariance of the full cutoff linear field -/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Interval TensorProduct

namespace YangMillsGlobal.Proofs.CutoffEnhancement

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω]

local notation "Y" => NoiseSpace 𝔤 V

/-- Internal (#106). The tensor in the actual enhanced data uses the literal full
cutoff linear sum, with the deterministic counterterm from `makeEnhancedData`. -/
theorem cutoffPowerTwo_eq_linearSum (I : Inputs S χ Ω) (hχ : χ ∈ dyadicCutoffClass)
    (hρ : I.ρ ∈ mollifierClass) (ϰ : ℝ) (ω : Ω) (m : ℕ) (t : ℝ) (x : Torus2) :
    (I.D ϰ ω m).powerTwo t x = I.L ω m t x ⊗ₜ[ℝ] I.L ω m t x -
      sigmaSq I.ρ (((2 : ℝ) ^ m)⁻¹) • noiseCovarianceTensor 𝔤 V := by
  have hsum : I.L ω m t x =
      ∑ j ∈ cappedScales I.T (m + 1), (I.D ϰ ω m).ansatz.linear j t x := by
    unfold Inputs.L cutoffLinearSum linSum
    exact Finset.sum_congr rfl fun j _ => (cutoffLinear_eq_raw I hχ hρ ϰ ω m j t x).symm
  rw [hsum]
  rfl

/-- Internal (#106). The full cutoff field is square-integrable at every fixed
point of the closed slab. -/
theorem memLp_cutoffVariance_linearSum (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 I.T) (x : Torus2) :
    MemLp (fun ω => I.L ω m t x) 2 I.P := by
  let : IsProbabilityMeasure I.P := hI.1
  have hρ := hI.2.2.2.1
  have hsum (ω : Ω) : I.L ω m t x =
      ∑ j ∈ cappedScales I.T (m + 1), (I.D ϰ ω m).ansatz.linear j t x := by
    unfold Inputs.L cutoffLinearSum linSum
    exact Finset.sum_congr rfl fun j _ => (cutoffLinear_eq_raw I hχ hρ ϰ ω m j t x).symm
  simp only [hsum]
  apply memLp_finsetSum
  intro j _
  rcases ht.1.eq_or_lt with rfl | hpos
  · have hz : (0 : ℝ) ≤ (((2 : ℝ) ^ m)⁻¹) ^ 2 := by positivity
    have hzero (ω : Ω) : (I.D ϰ ω m).ansatz.linear j 0 x = 0 := by
      rw [cutoffLinear_eq_raw I hχ hρ, cutoffLinearConn, cutoffLinearHiggs,
        cutoffLinearBlock_eq_zero_of_early _ _ hρ m j hz x,
        cutoffLinearBlock_eq_zero_of_early _ _ hρ m j hz x, map_zero, map_zero, add_zero]
    simp only [hzero]
    exact MemLp.zero'
  · obtain ⟨F, _, hF⟩ := exists_ae_cutoffLinearWord_rows I hχ hT₀ hκ hκ₁ hI m j []
      ⟨hpos, ht.2⟩ x
    exact (hI.2.1.memLp_cylindricalVectorIntegral F).ae_eq
      (by simpa only [spaceTimeDerivativeWord] using hF.symm)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem integrable_cutoffVariance_tmul {f g : Ω → Y} {P : Measure Ω}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω => f ω ⊗ₜ[ℝ] g ω) P := by
  rw [← memLp_one_iff_integrable]
  exact MemLp.of_bilin (TensorProduct.tmul ℝ) 1 hf hg TensorProduct.continuous_tmul
    (.of_forall fun ω => by simp)

/-- Internal (#106). The integrand defining `varianceDefect` is Bochner integrable
at every point of the closed slab. -/
theorem integrable_varianceDefect_integrand (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 I.T) (x : Torus2) :
    Integrable (fun ω => (I.D ϰ ω m).powerTwo t x) I.P := by
  let : IsProbabilityMeasure I.P := hI.1
  have hL := memLp_cutoffVariance_linearSum I hχ hT₀ hκ hκ₁ hI m ht x
  simpa only [cutoffPowerTwo_eq_linearSum I hχ hI.2.2.2.1] using
    (integrable_cutoffVariance_tmul hL hL).sub'
      (integrable_const (sigmaSq I.ρ (((2 : ℝ) ^ m)⁻¹) • noiseCovarianceTensor 𝔤 V))

/-- Internal (#106). Fixed evaluations of the renormalized tensor are a.e. strongly
measurable in the noise sample. -/
theorem aestronglyMeasurable_varianceDefect_integrand (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 I.T) (x : Torus2) :
    AEStronglyMeasurable (fun ω => (I.D ϰ ω m).powerTwo t x) I.P :=
  (integrable_varianceDefect_integrand I hχ hT₀ hκ hκ₁ hI m ht x).aestronglyMeasurable

/-- Internal (#106). The variance defect is the actual tensor expectation minus the
counterterm. Both terms of the integral split are integrable. -/
theorem varianceDefect_eq_integral_linearSum (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 I.T) (x : Torus2) :
    varianceDefect I ϰ m t x = (∫ ω, I.L ω m t x ⊗ₜ[ℝ] I.L ω m t x ∂I.P) -
      sigmaSq I.ρ (((2 : ℝ) ^ m)⁻¹) • noiseCovarianceTensor 𝔤 V := by
  let : IsProbabilityMeasure I.P := hI.1
  let c := sigmaSq I.ρ (((2 : ℝ) ^ m)⁻¹) • noiseCovarianceTensor 𝔤 V
  have hL := memLp_cutoffVariance_linearSum I hχ hT₀ hκ hκ₁ hI m ht x
  simp only [varianceDefect, cutoffPowerTwo_eq_linearSum I hχ hI.2.2.2.1]
  change (∫ ω, I.L ω m t x ⊗ₜ[ℝ] I.L ω m t x - c ∂I.P) = _
  rw [integral_sub (integrable_cutoffVariance_tmul hL hL) (integrable_const c)]
  simp [c]

private theorem sum_cappedVarianceKernel_eq (I : Inputs S χ Ω) (hχ : χ ∈ dyadicCutoffClass)
    (hρ : I.ρ ∈ mollifierClass) (hT : 0 < I.T) (hT' : I.T ≤ 1 / 128)
    (m : ℕ) {s t : ℝ} (hs : s ∈ Ioc 0 t) (ht : t ≤ I.T) (x y : Torus2) :
    (∑ j ∈ cappedScales I.T (m + 1), cutoffLinearWordKernel I m j [] t x s y) =
      rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹) (t - s) • yKernel I.q I.p s y t x := by
  have hlag : t - s ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hs.2, (sub_le_self _ hs.1.le).trans (ht.trans (hT'.trans (by norm_num)))⟩
  have heps : ((1 / 2 : ℝ) ^ m) = ((2 : ℝ) ^ m)⁻¹ := by rw [one_div, inv_pow]
  have hsum := sum_dyadic_lagLocalizedCovariantHeatKernel (yKernel I.q I.p)
    hρ hχ.2.2.1 hχ.2.2.2 m hlag x y
  rw [heps] at hsum
  simp only [cutoffLinearWordKernel, mixedKernelRow, List.replicate_zero, List.map_nil,
    List.nil_append, spaceTimeDerivativeWord]
  refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).trans hsum
  intro j hj hj'
  have hlow : (2 : ℝ) ^ j < lowDyadicScale I.T :=
    lt_of_not_ge fun h => hj' (Finset.mem_filter.mpr ⟨hj, h⟩)
  have hzero := dyadicCutoffN_eq_zero_of_lt_lowDyadicScale hχ hT hT'
    ((sub_le_self t hs.1.le).trans ht) hlow
  change χ (((2 : ℝ) ^ j) ^ 2 * (t - s)) = 0 at hzero
  simp only [lagLocalizedCovariantHeatKernel, hzero, mul_zero, zero_smul]

/-- Internal (#106). The capped actual cutoff sum uses the closed Wiener rows of the
full kernel with its temporal regulator. The identity uses the finite dyadic partition. -/
theorem exists_ae_cutoffVariance_linearSum_rows (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 I.T) (x : Torus2) :
    let : IsProbabilityMeasure I.P := hI.1
    ∃ F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
      (∀ i, (F i : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (fun s y =>
          rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹) (t - s) • yKernel I.q I.p s y t x) i 0 t) ∧
      (fun ω => I.L ω m t x) =ᵐ[I.P] hI.2.1.cylindricalVectorIntegral F := by
  classical
  let : IsProbabilityMeasure I.P := hI.1
  let A := cappedScales I.T (m + 1)
  let μ : Measure (ℝ × Torus2) := volume
  let K (j : ℕ) := cutoffLinearWordKernel I m j [] t x
  let K₀ (s : ℝ) (y : Torus2) := rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹) (t - s) • yKernel I.q I.p s y t x
  choose G hG hMatch using fun j : ℕ => exists_ae_cutoffLinearWord_rows I hχ hT₀ hκ hκ₁ hI
    m j [] ht x
  let F (i : Fin (Module.finrank ℝ Y)) := ∑ j ∈ A, G j i
  refine ⟨F, ?_, ?_⟩
  · intro i
    have hcoeff : (F i : Lp Y 2 μ) = ∑ j ∈ A, (G j i : Lp Y 2 μ) :=
      map_sum (cylindricalIntervalClosure Y).subtype _ _
    rw [hcoeff]
    filter_upwards [Lp.coeFn_fun_finsetSum A (fun j => (G j i : Lp Y 2 μ)),
      ae_all_iff.2 fun j => hG j i] with z hsum hrow
    simp only [hsum, hrow]
    change (∑ j ∈ A, cylindricalKernelRowOn (K j) i 0 t z) = cylindricalKernelRowOn K₀ i 0 t z
    by_cases hz : z ∈ Prod.fst ⁻¹' Ioc 0 t
    · simp only [cylindricalKernelRowOn, indicator_of_mem hz, cylindricalKernelRow_eq_adjoint]
      have hk : (∑ j ∈ A, K j z.1 z.2) = K₀ z.1 z.2 :=
        sum_cappedVarianceKernel_eq I hχ hI.2.2.2.1 hI.2.2.1.1
          (hI.2.2.1.2.trans hT₀) m hz ht.2 x z.2
      rw [← hk, map_sum, sum_apply]
    · simp [cylindricalKernelRowOn, indicator_of_notMem hz]
  · have hIntegrals (i : Fin (Module.finrank ℝ Y)) :
        (hI.2.1.cylindricalIntegration (F i) : Ω → ℝ) =ᵐ[I.P]
          fun ω => ∑ j ∈ A, hI.2.1.cylindricalIntegration (G j i) ω := by
      rw [show hI.2.1.cylindricalIntegration (F i) =
        ∑ j ∈ A, hI.2.1.cylindricalIntegration (G j i) from map_sum _ _ _]
      exact Lp.coeFn_fun_finsetSum _ _
    filter_upwards [ae_all_iff.2 hMatch, ae_all_iff.2 hIntegrals] with ω hω hsum
    have he (j : ℕ) : (I.D ϰ ω m).ansatz.linear j t x =
        hI.2.1.cylindricalVectorIntegral (G j) ω := by
      simpa only [spaceTimeDerivativeWord] using hω j
    have hL : I.L ω m t x = ∑ j ∈ A, (I.D ϰ ω m).ansatz.linear j t x := by
      unfold Inputs.L cutoffLinearSum linSum
      exact Finset.sum_congr rfl fun _ _ => (cutoffLinear_eq_raw I hχ hI.2.2.2.1 ..).symm
    simp only [hL, he, IsCylindricalWiener.cylindricalVectorIntegral, hsum]
    simp_rw [Finset.sum_smul]
    exact Finset.sum_comm

/-- Internal (#106). The tested second moment of the full cutoff is its deterministic
kernel covariance on the source slab, with both tests on the same Wiener process. -/
theorem integral_mul_inner_cutoffVariance_linearSum (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 I.T)
    (x : Torus2) (u v : Y) :
    (∫ ω, inner ℝ u (I.L ω m t x) * inner ℝ v (I.L ω m t x) ∂I.P) =
      ∫ z in Prod.fst ⁻¹' Ioc 0 t,
        rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹) (t - z.1) ^ 2 *
          inner ℝ ((yKernel I.q I.p z.1 z.2 t x).adjoint u)
            ((yKernel I.q I.p z.1 z.2 t x).adjoint v) := by
  let : IsProbabilityMeasure I.P := hI.1
  obtain ⟨F, hF, hMatch⟩ := exists_ae_cutoffVariance_linearSum_rows I hχ hT₀ hκ hκ₁ hI m ht x
  let K (s : ℝ) (y : Torus2) := rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹) (t - s) • yKernel I.q I.p s y t x
  calc
    _ = ∫ ω, inner ℝ u (hI.2.1.cylindricalVectorIntegral F ω) *
        inner ℝ v (hI.2.1.cylindricalVectorIntegral F ω) ∂I.P :=
      integral_congr_ae (hMatch.mono fun _ h =>
        congrArg (fun z : Y => inner ℝ u z * inner ℝ v z) h)
    _ = ∫ z in Prod.fst ⁻¹' Ioc 0 t, inner ℝ ((K z.1 z.2).adjoint u) ((K z.1 z.2).adjoint v) :=
      hI.2.1.integral_mul_inner_kernelVectorIntegral K K 0 t F F u v hF hF
    _ = _ := by
      apply integral_congr_ae
      exact .of_forall fun z => by
        simp only [K, adjoint_real_smul_apply, real_inner_smul_left, real_inner_smul_right]
        ring

/-- Internal (#106). Testing the canonical noise covariance recovers the noise inner product. -/
theorem inner_tmul_noiseCovarianceTensor (u v : Y) :
    inner ℝ (u ⊗ₜ[ℝ] v) (noiseCovarianceTensor 𝔤 V) = inner ℝ u v := by
  let e := stdOrthonormalBasis ℝ Y
  rw [noiseCovarianceTensor, InnerProductSpace.canonicalCovariantTensor_eq_sum Y e, inner_sum]
  simp only [TensorProduct.inner_tmul]
  calc
    _ = ∑ i, inner ℝ u (inner ℝ (e i) v • e i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_smul_right, real_inner_comm (e i) v, mul_comm]
    _ = _ := by rw [← inner_sum, e.sum_repr']

/-- Internal (#106). Testing the renormalized Bochner expectation gives the
kernel covariance with the exact scalar counterterm. -/
theorem inner_tmul_varianceDefect (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 I.T)
    (x : Torus2) (u v : Y) :
    inner ℝ (u ⊗ₜ[ℝ] v) (varianceDefect I ϰ m t x) =
      (∫ z in Prod.fst ⁻¹' Ioc 0 t,
        rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹) (t - z.1) ^ 2 *
          inner ℝ ((yKernel I.q I.p z.1 z.2 t x).adjoint u)
            ((yKernel I.q I.p z.1 z.2 t x).adjoint v)) -
      sigmaSq I.ρ (((2 : ℝ) ^ m)⁻¹) * inner ℝ u v := by
  have hL := memLp_cutoffVariance_linearSum I hχ hT₀ hκ hκ₁ hI m ⟨ht.1.le, ht.2⟩ x
  have hc : inner ℝ (u ⊗ₜ[ℝ] v)
      (sigmaSq I.ρ (((2 : ℝ) ^ m)⁻¹) • noiseCovarianceTensor 𝔤 V) =
      sigmaSq I.ρ (((2 : ℝ) ^ m)⁻¹) * inner ℝ u v := by
    let σ := sigmaSq I.ρ (((2 : ℝ) ^ m)⁻¹)
    calc
      _ = σ * inner ℝ (u ⊗ₜ[ℝ] v) (noiseCovarianceTensor 𝔤 V) :=
        real_inner_smul_right (u ⊗ₜ[ℝ] v) (noiseCovarianceTensor 𝔤 V) σ
      _ = _ := congrArg (fun z : ℝ => σ * z) (inner_tmul_noiseCovarianceTensor u v)
  rw [varianceDefect_eq_integral_linearSum I hχ hT₀ hκ hκ₁ hI m ⟨ht.1.le, ht.2⟩ x,
    inner_sub_right, hc]
  have he : inner ℝ (u ⊗ₜ[ℝ] v) (∫ ω, I.L ω m t x ⊗ₜ[ℝ] I.L ω m t x ∂I.P) =
      ∫ ω, inner ℝ u (I.L ω m t x) * inner ℝ v (I.L ω m t x) ∂I.P := by
    change innerSL ℝ (u ⊗ₜ[ℝ] v) (∫ ω, I.L ω m t x ⊗ₜ[ℝ] I.L ω m t x ∂I.P) = _
    rw [← ContinuousLinearMap.integral_comp_comm _ (integrable_cutoffVariance_tmul hL hL)]
    simp only [innerSL_apply_apply, TensorProduct.inner_tmul]
  rw [he, integral_mul_inner_cutoffVariance_linearSum I hχ hT₀ hκ hκ₁ hI m ht x u v]

/-- Internal (#106). The Bochner mean is a jointly measurable deterministic field
on the closed time-space slab. -/
theorem aestronglyMeasurable_varianceDefect (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m : ℕ) :
    AEStronglyMeasurable (Function.uncurry (varianceDefect I ϰ m))
      ((volume.restrict (Icc 0 I.T)).prod (volume : Measure Torus2)) := by
  let : IsProbabilityMeasure I.P := hI.1
  obtain ⟨X, hX, hEq⟩ := ae_cutoffLinearRealizations I hχ hT₀ hκ hκ₁ hI
  let L (p : Ω × (ℝ × Torus2)) := ∑ j ∈ cappedScales I.T (m + 1), X m j p
  let c := sigmaSq I.ρ (((2 : ℝ) ^ m)⁻¹) • noiseCovarianceTensor 𝔤 V
  let G (p : Ω × (ℝ × Torus2)) := L p ⊗ₜ[ℝ] L p - c
  have hL : StronglyMeasurable L := Finset.stronglyMeasurable_fun_sum _ fun j _ => hX m j
  have hG : StronglyMeasurable G :=
    (TensorProduct.continuous_tmul.comp_stronglyMeasurable (hL.prodMk hL)).sub
      stronglyMeasurable_const
  apply (hG.integral_prod_left' (μ := I.P)).aestronglyMeasurable.congr
  have hTime : ∀ᵐ t ∂(volume.restrict (Icc 0 I.T)), t ∈ Icc 0 I.T :=
    ae_restrict_mem measurableSet_Icc
  have hSlab : ∀ᵐ p ∂((volume.restrict (Icc 0 I.T)).prod (volume : Measure Torus2)),
      p.1 ∈ Icc 0 I.T := Measure.quasiMeasurePreserving_fst.ae hTime
  filter_upwards [hSlab] with p hp
  symm
  change (∫ ω, (I.D ϰ ω m).powerTwo p.1 p.2 ∂I.P) = ∫ ω, G (ω, p) ∂I.P
  refine integral_congr_ae (hEq.mono fun ω hω => ?_)
  have he : I.L ω m p.1 p.2 = L (ω, p) := by
    unfold Inputs.L cutoffLinearSum linSum L
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hω m j).2 p.1 hp p.2, cutoffLinear_eq_raw I hχ hI.2.2.2.1]
  change (I.D ϰ ω m).powerTwo p.1 p.2 = G (ω, p)
  rw [cutoffPowerTwo_eq_linearSum I hχ hI.2.2.2.1, he]

section MixedNorm

variable {E : Type*} [NormedAddCommGroup E]

/-- Internal (#106). The spatial essential supremum of a jointly a.e. strongly
measurable field is an a.e. strongly measurable function of time. -/
theorem aestronglyMeasurable_cutoffVariance_spatialNorm {μ : Measure ℝ}
    {f : ℝ → Torus2 → E}
    (hf : AEStronglyMeasurable (Function.uncurry f) (μ.prod volume)) :
    AEStronglyMeasurable (fun t => eLpNorm (f t) ⊤ volume) μ := by
  let F := hf.mk (Function.uncurry f)
  have hFm : StronglyMeasurable F := hf.stronglyMeasurable_mk
  have hMeas : Measurable (fun t => eLpNormEssSup (fun x : Torus2 => F (t, x)) volume) := by
    apply measurable_of_Ioi
    intro c
    let D := {z : ℝ × Torus2 | c < ‖F z‖ₑ}
    have hD : MeasurableSet D := measurableSet_lt measurable_const hFm.enorm
    have hSet : (fun t => eLpNormEssSup (fun x : Torus2 => F (t, x)) volume) ⁻¹' Ioi c =
        (fun t => volume (Prod.mk t ⁻¹' D)) ⁻¹' ({0}ᶜ : Set ℝ≥0∞) := by
      ext t
      change c < eLpNormEssSup (fun x : Torus2 => F (t, x)) volume ↔
        volume (Prod.mk t ⁻¹' D) ≠ 0
      rw [← not_le]
      apply not_congr
      change eLpNormEssSup (fun x : Torus2 => F (t, x)) volume ≤ c ↔
        volume {x : Torus2 | c < ‖F (t, x)‖ₑ} = 0
      constructor
      · intro h
        have hh : ∀ᵐ x ∂(volume : Measure Torus2), ¬ c < ‖F (t, x)‖ₑ :=
          (ae_le_eLpNormEssSup (f := fun x : Torus2 => F (t, x))).mono
            fun _ hx => not_lt_of_ge (hx.trans h)
        simpa only [not_not] using (ae_iff.mp hh)
      · intro h
        apply eLpNormEssSup_le_of_ae_enorm_bound
        have hh : ∀ᵐ x ∂(volume : Measure Torus2), ¬ c < ‖F (t, x)‖ₑ := by
          rw [ae_iff]
          simpa only [not_not] using h
        exact hh.mono fun _ hx => le_of_not_gt hx
    rw [hSet]
    exact (measurable_measure_prodMk_left hD) (measurableSet_singleton _).compl
  apply hMeas.aestronglyMeasurable.congr
  filter_upwards [Measure.ae_ae_of_ae_prod hf.ae_eq_mk] with t h
  have hF : StronglyMeasurable (fun x : Torus2 => F (t, x)) :=
    hFm.comp_measurable (measurable_const.prodMk measurable_id)
  exact (eLpNorm_congr_ae h).trans (eLpNorm_exponent_top hF.aestronglyMeasurable) |>.symm

/-- Internal (#106). The mixed time-space norm of a sum is bounded by the sum
of the two mixed norms. -/
theorem cutoffVariance_mixedNorm_add_le {T q : ℝ} (hq : 1 ≤ q)
    {f g : ℝ → Torus2 → E}
    (hf : AEStronglyMeasurable (Function.uncurry f) ((volume.restrict (Icc 0 T)).prod volume))
    (hg : AEStronglyMeasurable (Function.uncurry g) ((volume.restrict (Icc 0 T)).prod volume)) :
    let N (f : ℝ → Torus2 → E) := eLpNorm (fun t => eLpNorm (f t) ⊤ volume)
      (ENNReal.ofReal q) (volume.restrict (Icc 0 T))
    N (f + g) ≤ N f + N g := by
  intro N
  let μ := (volume : Measure ℝ).restrict (Icc 0 T)
  have hfg : AEStronglyMeasurable (Function.uncurry (f + g)) (μ.prod volume) := hf.add hg
  have hp : 1 ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hq
  calc
    N (f + g) ≤ eLpNorm ((fun t => eLpNorm (f t) ⊤ volume) +
        (fun t => eLpNorm (g t) ⊤ volume)) (ENNReal.ofReal q) μ := by
      apply eLpNorm_mono_enorm (aestronglyMeasurable_cutoffVariance_spatialNorm hfg)
      intro t
      simp only [enorm_eq_self, Pi.add_apply]
      exact eLpNorm_add_le le_top
    _ ≤ N f + N g := eLpNorm_add_le hp

/-- Internal (#106). A finite mixed norm controls the negative temporal
regularity norm of the time primitive. -/
theorem timeRegLrENorm_le_cutoffVariance_mixedNorm [NormedSpace ℝ E]
    {T q a : ℝ} (hT₁ : T ≤ 1) (hq : 1 ≤ q)
    (ha : a < 0) (haq : 1 / q ≤ -a) (r : ℝ≥0∞) {f : ℝ → Torus2 → E}
    (hf : AEStronglyMeasurable (Function.uncurry f) ((volume.restrict (Icc 0 T)).prod volume)) :
    let N := eLpNorm (fun t => eLpNorm (f t) ⊤ volume)
      (ENNReal.ofReal q) (volume.restrict (Icc 0 T))
    N < ⊤ → timeRegLrENorm T a r f ≤
      2 * (N * (volume : Measure Torus2) univ ^ r.toReal⁻¹) := by
  intro N hN
  let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
  let ν : Measure Torus2 := volume
  let p := ENNReal.ofReal q
  let β := 1 - 1 / q
  let M := N * ν univ ^ r.toReal⁻¹
  have hβ : 0 ≤ β := sub_nonneg.mpr (div_le_one_of_le₀ hq (by linarith))
  have hβa : 1 + a ≤ β := by dsimp only [β]; linarith
  have hp : 1 ≤ p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hq
  have hf' : AEStronglyMeasurable (Function.uncurry f) (μ.prod ν) := by
    dsimp only [μ, ν]
    rwa [restrict_Ioc_eq_restrict_Icc]
  have hN' : eLpNorm (fun t => eLpNorm (f t) ⊤ ν) p μ < ⊤ := by
    dsimp only [μ, ν, p]
    rwa [restrict_Ioc_eq_restrict_Icc]
  have hSec : ∀ᵐ x ∂ν, MemLp (fun t => f t x) p μ ∧ eLpNorm (fun t => f t x) p μ ≤ N := by
    have h := ae_memLp_time_sections_of_mixed_eLpNorm hf' hN'
    simpa only [μ, ν, p, restrict_Ioc_eq_restrict_Icc, N] using h
  have hInt : ∀ᵐ x ∂ν, IntegrableOn (fun t => f t x) (Ioc 0 T) :=
    hSec.mono fun _ hx => (hx.1.mono_exponent hp).integrable le_rfl
  let L (t : ℝ) (x : Torus2) := ∫ u in (0 : ℝ)..t, f u x
  have hsub {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) : Ioc s t ⊆ Ioc 0 T :=
    Ioc_subset_Ioc hs ht
  have hLpInt (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
      eLpNorm (fun x => ∫ u in s..t, f u x) r ν ≤ M * ENNReal.ofReal (t - s) ^ β := by
    let μst := (volume : Measure ℝ).restrict (Ioc s t)
    have hμst : μst ≤ μ := Measure.restrict_mono (hsub hs hst ht) le_rfl
    have hF : AEStronglyMeasurable (Function.uncurry f) (μst.prod ν) :=
      hf'.mono_measure (Measure.prod_mono hμst le_rfl)
    have hMeas : AEStronglyMeasurable (fun x => ∫ u in s..t, f u x) ν := by
      simp only [intervalIntegral.integral_of_le hst]
      exact hF.prod_swap.integral_prod_right'
    have hPoint : ∀ᵐ x ∂ν, ‖∫ u in s..t, f u x‖ₑ ≤ N * ENNReal.ofReal (t - s) ^ β := by
      filter_upwards [hSec] with x hx
      have hmp : MemLp (fun t => f t x) p μst := hx.1.mono_measure hμst
      have hOne := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hmp.aestronglyMeasurable
      have hμval : μst univ = ENNReal.ofReal (t - s) := by simp [μst, Real.volume_Ioc]
      have hpt : p.toReal = q := ENNReal.toReal_ofReal (zero_le_one.trans hq)
      rw [hμval, hpt, ENNReal.toReal_one, div_one] at hOne
      rw [intervalIntegral.integral_of_le hst]
      calc
        _ ≤ ∫⁻ u, ‖f u x‖ₑ ∂μst := enorm_integral_le_lintegral_enorm _
        _ = eLpNorm (fun u => f u x) 1 μst :=
          (eLpNorm_one_eq_lintegral_enorm (hmp.mono_exponent hp).aestronglyMeasurable).symm
        _ ≤ eLpNorm (fun u => f u x) p μst * ENNReal.ofReal (t - s) ^ β := hOne
        _ ≤ _ := mul_le_mul' ((eLpNorm_mono_measure _ hμst).trans hx.2) le_rfl
    refine (eLpNorm_le_of_ae_enorm_bound hMeas hPoint).trans_eq ?_
    simp only [M, smul_eq_mul]
    ac_rfl
  have hPrim : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Ioc s T,
      (fun x => L t x - L s x) =ᵐ[ν] fun x => ∫ u in s..t, f u x := by
    intro s hs t ht
    filter_upwards [hInt] with x hx
    have h0t : IntervalIntegrable (fun u => f u x) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (hs.1.trans ht.1.le)).2
        (hx.mono_set (Ioc_subset_Ioc_right ht.2))
    have h0s : IntervalIntegrable (fun u => f u x) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).2
        (hx.mono_set (Ioc_subset_Ioc_right hs.2))
    exact intervalIntegral.integral_interval_sub_left h0t h0s
  rw [timeRegLrENorm, ite_eq_left ha, ite_eq_left ⟨hf', hInt⟩, timeHolderLrENorm]
  change (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (L t) r ν) +
      (⨆ s ∈ Icc (0 : ℝ) T, ⨆ t ∈ Ioc s T,
        eLpNorm (L t - L s) r ν / ENNReal.ofReal ((t - s) ^ (1 + a))) ≤ 2 * M
  rw [two_mul M]
  apply add_le_add
  · refine iSup_le fun t => iSup_le fun ht => (hLpInt 0 t le_rfl ht.1 ht.2).trans ?_
    rw [sub_zero]
    have ht₁ : ENNReal.ofReal t ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (ht.2.trans hT₁)
    exact mul_le_of_le_one_right' (ENNReal.rpow_le_one ht₁ hβ)
  · refine iSup_le fun s => iSup_le fun hs => iSup_le fun t => iSup_le fun ht => ?_
    change eLpNorm (fun x => L t x - L s x) r ν /
      ENNReal.ofReal ((t - s) ^ (1 + a)) ≤ M
    rw [eLpNorm_congr_ae (hPrim s hs t ht)]
    apply ENNReal.div_le_of_le_mul
    refine (hLpInt s t hs.1 ht.1.le ht.2).trans (mul_le_mul' le_rfl ?_)
    rw [ENNReal.ofReal_rpow_of_pos (sub_pos.mpr ht.1)]
    apply ENNReal.ofReal_le_ofReal
    exact Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr ht.1)
      ((sub_le_self t hs.1).trans (ht.2.trans hT₁)) hβa

end MixedNorm

section FlatCovariance

/-- Internal (#106). The scalar flat covariance after subtracting the same counterterm. -/
@[expose] noncomputable def cutoffFlatVarianceDefect (ρ : ℝ → ℝ) (ε t : ℝ) : ℝ :=
  (∫ r in (0 : ℝ)..t, rhoEps ρ ε r ^ 2 * torusHeatKernel (2 * r) 0) - sigmaSq ρ ε

private theorem neg_log_le_inv_mul_rpow {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    -Real.log t ≤ b⁻¹ * t ^ (-b) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Real.log t * (-b)))
    (inv_nonneg.mpr hb.le)
  rw [← Real.rpow_def_of_pos ht] at h
  calc
    -Real.log t ≤ b⁻¹ * (Real.log t * (-b) + 1) := by
      rw [mul_add, show b⁻¹ * (Real.log t * (-b)) = -Real.log t by field_simp]
      exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hb.le) zero_le_one)
    _ ≤ _ := h

/-- Internal (#106). The regulated flat defect is continuous on the closed time interval. -/
theorem continuousOn_cutoffFlatVarianceDefect {ρ : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (cutoffFlatVarianceDefect ρ ε) (Icc 0 1) := by
  have hρc : Continuous (rhoEps ρ ε) :=
    hρ.1.continuous.comp (continuous_const.mul continuous_id)
  have hBound := (intervalIntegrable_flatHeatVarianceDefect zero_le_one le_rfl).continuousOn_mul
    (hρc.pow 2).continuousOn
  have hInt : IntervalIntegrable (fun r => rhoEps ρ ε r ^ 2 * torusHeatKernel (2 * r) 0)
      volume 0 1 := by
    refine (hBound.add (intervalIntegrable_sigmaSq_integrand hρ hε le_rfl zero_le_one)).congr ?_
    intro r _
    change rhoEps ρ ε r ^ 2 * (torusHeatKernel (2 * r) 0 - (8 * Real.pi * r)⁻¹) +
      rhoEps ρ ε r ^ 2 / (8 * Real.pi * r) = _
    rw [div_eq_mul_inv]
    ring
  rw [← uIcc_of_le zero_le_one]
  exact ((intervalIntegral.continuousOn_primitive_interval' hInt left_mem_uIcc).sub
    (continuousOn_const (c := sigmaSq ρ ε))).congr fun _ _ => rfl

/-- Internal (#106). The flat variance subtraction has a uniform logarithmic
majorant and a quantitative pointwise bound relative to its common limit. -/
theorem exists_cutoffFlatVarianceDefect_bounds {b : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1) :
    ∃ C > (0 : ℝ), ∀ ρ ∈ mollifierClass, ∀ {ε t : ℝ},
      0 < ε → ε ≤ 1 → 0 < t → t ≤ 1 →
      |cutoffFlatVarianceDefect ρ ε t| ≤ C * (1 + |Real.log t|) ∧
      |cutoffFlatVarianceDefect ρ ε t -
        (Real.log t / (8 * Real.pi) + ∫ r in (0 : ℝ)..t, flatHeatVarianceDefect r)| ≤
        C * ε ^ (2 * b) * t ^ (-2 * b) := by
  obtain ⟨D, hD, hD'⟩ := exists_abs_torusHeatKernel_two_mul_zero_sub_inv_le
  obtain ⟨K, hK, hK'⟩ := exists_abs_integral_cutoff_flatHeatVarianceDefect_sub_le
  let P := (8 * Real.pi)⁻¹
  let C := D + P + K * 2 ^ 10 + (P * 2 * b⁻¹) * (2 : ℝ) ^ b
  have hP : 0 < P := by dsimp [P]; positivity
  have hK₀ : 0 ≤ K * 2 ^ 10 := by positivity
  have hP₀ : 0 ≤ (P * 2 * b⁻¹) * (2 : ℝ) ^ b := by positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro ρ hρ ε t hε hε₁ ht ht₁
  let L := ∫ r in t..1, rhoEps ρ ε r ^ 2 / (8 * Real.pi * r)
  let G := ∫ r in (0 : ℝ)..t, rhoEps ρ ε r ^ 2 * flatHeatVarianceDefect r
  let G₀ := ∫ r in (0 : ℝ)..t, flatHeatVarianceDefect r
  change |cutoffFlatVarianceDefect ρ ε t| ≤ C * (1 + |Real.log t|) ∧
    |cutoffFlatVarianceDefect ρ ε t - (Real.log t / (8 * Real.pi) + G₀)| ≤ _
  have he : cutoffFlatVarianceDefect ρ ε t = -L + G :=
    integral_flatVariance_sub_sigmaSq_eq hρ hε ht.le ht₁
  have hL : |L| ≤ P * |Real.log t| := by
    simpa only [L, P, div_eq_mul_inv, mul_comm] using abs_sigmaSq_tail_le hρ hε ht ht₁
  have hG : |G| ≤ D := by
    rw [← Real.norm_eq_abs]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := D)
      (f := fun r => rhoEps ρ ε r ^ 2 * flatHeatVarianceDefect r) (fun r hr => by
        rw [uIoc_of_le ht.le] at hr
        have hρr := rhoEps_mem_Icc_of_nonneg_lag (ε := ε) hρ hr.1.le
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        calc
          _ ≤ |flatHeatVarianceDefect r| :=
            mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hρr.1 hρr.2)
          _ ≤ D * r ^ 10 := hD' r hr.1 (hr.2.trans ht₁)
          _ ≤ D := mul_le_of_le_one_right hD.le
            (pow_le_one₀ hr.1.le (hr.2.trans ht₁)))
    rw [sub_zero, abs_of_nonneg ht.le] at h
    exact h.trans (mul_le_of_le_one_right hD.le ht₁)
  refine ⟨?_, ?_⟩
  · rw [he]
    refine (abs_add_le ..).trans ?_
    rw [abs_neg]
    refine (add_le_add hL hG).trans ?_
    have hLog : 0 ≤ |Real.log t| := abs_nonneg _
    dsimp only [C]
    nlinarith [mul_nonneg hLog hD.le, mul_nonneg hLog hK₀, mul_nonneg hLog hP₀]
  · let a := ε ^ (2 * b) * t ^ (-2 * b)
    have hpow : (1 : ℝ) ≤ t ^ (-2 * b) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht₁ (by linarith)
    have hεpow : ε ^ (20 : ℕ) ≤ ε ^ (2 * b) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num; linarith)
    have hG' : |G - G₀| ≤ K * 2 ^ 10 * a := calc
      _ ≤ K * (2 * ε ^ 2) ^ 10 := hK' ρ hρ ε hε t ⟨ht.le, ht₁⟩
      _ = K * 2 ^ 10 * ε ^ 20 := by ring
      _ ≤ K * 2 ^ 10 * ε ^ (2 * b) := mul_le_mul_of_nonneg_left hεpow hK₀
      _ ≤ _ := by
        dsimp only [a]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hpow) hK₀
    have hTail : |L + Real.log t / (8 * Real.pi)| ≤ ((P * 2 * b⁻¹) * (2 : ℝ) ^ b) * a := by
      by_cases h : 2 * ε ^ 2 ≤ t
      · have hz := sigmaSq_tail_eq_neg_log hρ hε ht (le_min h (h.trans ht₁))
        change L = _ at hz
        rw [hz, neg_div, neg_add_cancel, abs_zero]
        dsimp only [a]
        positivity
      · have hlog : |Real.log t| = -Real.log t := abs_of_nonpos (Real.log_nonpos ht.le ht₁)
        have hTb : t ^ b ≤ (2 : ℝ) ^ b * ε ^ (2 * b) := by
          calc
            _ ≤ (2 * ε ^ 2) ^ b := Real.rpow_le_rpow ht.le (le_of_not_ge h) hb.le
            _ = _ := by rw [Real.mul_rpow zero_le_two (sq_nonneg _), ← Real.rpow_natCast,
              ← Real.rpow_mul hε.le]; norm_num
        calc
          _ ≤ |L| + |Real.log t / (8 * Real.pi)| := abs_add_le _ _
          _ ≤ P * 2 * (-Real.log t) := by
            rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ 8 * Real.pi), ← hlog]
            exact (add_le_add hL le_rfl).trans_eq (by dsimp [P]; ring)
          _ ≤ (P * 2 * b⁻¹) * t ^ (-b) :=
            (mul_le_mul_of_nonneg_left (neg_log_le_inv_mul_rpow hb ht) (by positivity)).trans_eq
              (by ring)
          _ = (P * 2 * b⁻¹) * (t ^ b * t ^ (-2 * b)) := by
            rw [← Real.rpow_add ht, show b + -2 * b = -b by ring]
          _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTb
            (Real.rpow_nonneg ht.le _)) (by positivity)).trans_eq (by dsimp [a]; ring)
    rw [he, show -L + G - (Real.log t / (8 * Real.pi) + G₀) =
      -(L + Real.log t / (8 * Real.pi)) + (G - G₀) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_neg]
    refine (add_le_add hTail hG').trans ?_
    have hCoeff : ((P * 2 * b⁻¹) * (2 : ℝ) ^ b) + K * 2 ^ 10 ≤ C := by
      dsimp only [C]
      linarith [hD.le, hP.le]
    have ha : 0 ≤ a := by dsimp only [a]; positivity
    exact ((add_mul _ _ _).ge.trans (mul_le_mul_of_nonneg_right hCoeff ha)).trans_eq
      (mul_assoc C (ε ^ (2 * b)) (t ^ (-2 * b))).symm

/-- Internal (#106). The flat scalar contribution has a uniform finite-time
norm and a two-cutoff rate from the initial interval where the tail is regulated. -/
theorem exists_eLpNorm_cutoffFlatVarianceDefect_bounds {q : ℝ} (hq : 1 ≤ q) :
    ∃ C > (0 : ℝ), ∀ ρ ∈ mollifierClass, ∀ {T ε η : ℝ},
      0 < T → T ≤ 1 → 0 < ε → ε ≤ 1 → 0 < η → η ≤ 1 →
      let μ := (volume : Measure ℝ).restrict (Icc 0 T)
      eLpNorm (cutoffFlatVarianceDefect ρ ε) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal C ∧
      eLpNorm (cutoffFlatVarianceDefect ρ ε - cutoffFlatVarianceDefect ρ η)
        (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (C * (max ε η) ^ (1 / (2 * q))) := by
  let b := 1 / (4 * q)
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hb : 0 < b := by dsimp only [b]; positivity
  have hb₁ : b ≤ 1 := by dsimp only [b]; apply div_le_one_of_le₀ <;> linarith
  have hbq : 2 * b = 1 / (2 * q) := by dsimp only [b]; ring
  have hPower : -(2 * b) * q = -(1 / 2 : ℝ) := by dsimp only [b]; field_simp; ring
  let μ₁ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let p := ENNReal.ofReal q
  let g (t : ℝ) := t ^ (-2 * b)
  have hp₀ : p ≠ 0 := (ENNReal.ofReal_pos.mpr hq₀).ne'
  have hgp : MemLp g p μ₁ := by
    have hm : AEStronglyMeasurable g μ₁ := (measurable_id.pow_const _).aestronglyMeasurable
    refine (integrable_norm_rpow_iff hm hp₀ ENNReal.ofReal_ne_top).mp ?_
    have hI : Integrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) μ₁ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    refine hI.congr ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    rw [ENNReal.toReal_ofReal hq₀.le, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht.1.le _),
      ← Real.rpow_mul ht.1.le]
    congr 1
    simpa only [neg_mul] using hPower.symm
  let M := (eLpNorm g p μ₁).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  obtain ⟨D, hD, hBounds⟩ := exists_cutoffFlatVarianceDefect_bounds hb hb₁
  let C := 1 + (D * (1 + (2 * b)⁻¹) + 2 * D) * M
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro ρ hρ T ε η hT hT₁ hε hε₁ hη hη₁ μ
  let μT := (volume : Measure ℝ).restrict (Ioc 0 T)
  have hμ : μ = μT := restrict_Ioc_eq_restrict_Icc.symm
  have le_norm {f : ℝ → ℝ} (hf : AEStronglyMeasurable f μT) {A : ℝ} (hA : 0 ≤ A)
      (hfg : ∀ t ∈ Ioc 0 T, |f t| ≤ A * g t) : eLpNorm f p μT ≤ ENNReal.ofReal (A * M) := by
    have hμ' : μT ≤ μ₁ := Measure.restrict_mono (Ioc_subset_Ioc_right hT₁) le_rfl
    calc
      _ ≤ eLpNorm (A • g) p μT := by
        apply eLpNorm_mono_ae hf
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
        rw [Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hA (Real.rpow_nonneg ht.1.le _))]
        exact hfg t ht
      _ ≤ eLpNorm (A • g) p μ₁ := eLpNorm_mono_measure (A • g) hμ'
      _ = _ := by
        rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hA, ENNReal.ofReal_mul hA,
          ENNReal.ofReal_toReal hgp.eLpNorm_ne_top]
  have hMeas {e : ℝ} (he : 0 < e) : AEStronglyMeasurable (cutoffFlatVarianceDefect ρ e) μT := by
    have hsub : Ioc (0 : ℝ) T ⊆ Icc 0 1 := fun _ h => ⟨h.1.le, h.2.trans hT₁⟩
    exact ((continuousOn_cutoffFlatVarianceDefect hρ he).mono hsub).aestronglyMeasurable
      measurableSet_Ioc
  rw [hμ]
  constructor
  · have hD' : 0 ≤ D * (1 + (2 * b)⁻¹) := by positivity
    refine (le_norm (hMeas hε) hD' fun t ht => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · have ht₁ := ht.2.trans hT₁
      have hG : 1 ≤ g t := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht₁ (by linarith)
      have hLog : |Real.log t| ≤ (2 * b)⁻¹ * g t := by
        rw [abs_of_nonpos (Real.log_nonpos ht.1.le ht₁)]
        simpa only [g, neg_mul] using neg_log_le_inv_mul_rpow (mul_pos zero_lt_two hb) ht.1
      calc
        _ ≤ D * (1 + |Real.log t|) := (hBounds ρ hρ hε hε₁ ht.1 ht₁).1
        _ ≤ D * (g t + (2 * b)⁻¹ * g t) := mul_le_mul_of_nonneg_left (add_le_add hG hLog) hD.le
        _ = _ := by ring
    · dsimp only [C]
      nlinarith [mul_nonneg (mul_nonneg zero_le_two hD.le) hM]
  · let A := 2 * D * (max ε η) ^ (2 * b)
    have hA : 0 ≤ A := by dsimp only [A]; positivity
    refine (le_norm ((hMeas hε).sub (hMeas hη)) hA fun t ht => ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · let l := Real.log t / (8 * Real.pi) + ∫ r in (0 : ℝ)..t, flatHeatVarianceDefect r
      have hTt := ht.2.trans hT₁
      have hε' := (hBounds ρ hρ hε hε₁ ht.1 hTt).2
      have hη' := (hBounds ρ hρ hη hη₁ ht.1 hTt).2
      have hMax (e : ℝ) (he : 0 ≤ e) (he' : e ≤ max ε η) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow he he' (by positivity : 0 ≤ 2 * b)) hD.le)
          (Real.rpow_nonneg ht.1.le (-2 * b))
      change |cutoffFlatVarianceDefect ρ ε t - cutoffFlatVarianceDefect ρ η t| ≤ _
      rw [← sub_sub_sub_cancel_right _ _ l]
      refine ((abs_sub _ _).trans (add_le_add (hε'.trans (hMax ε hε.le (le_max_left ..)))
        (hη'.trans (hMax η hη.le (le_max_right ..))))).trans_eq ?_
      dsimp only [A, g]
      ring
    · rw [← hbq]
      have hCoeff : 2 * D * M ≤ C := by
        calc
          _ ≤ (D * (1 + (2 * b)⁻¹) + 2 * D) * M :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hM
          _ ≤ C := le_add_of_nonneg_left zero_le_one
      calc
        A * M = (2 * D * M) * (max ε η) ^ (2 * b) := by dsimp only [A]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hCoeff (by positivity)

end FlatCovariance

section LagMass

/-- Internal (#106). The lag majorant after spatial integration, with the
early-source term supported where the lag is at least half of the terminal time. -/
@[expose] noncomputable def cutoffVarianceLagEnvelope (T t d : ℝ) : ℝ :=
  T ^ (-(1 / 4 : ℝ)) * d ^ (-(3 / 4 : ℝ)) +
    (Ioc (t / 2) t).indicator (fun r => r⁻¹) d

private theorem variance_integral_Ioc_rpow_zero {t e : ℝ} (ht : 0 ≤ t) (he : -1 < e) :
    (∫ s in Ioc 0 t, s ^ e) = t ^ (e + 1) / (e + 1) := by
  rw [← intervalIntegral.integral_of_le ht, integral_rpow (Or.inl he),
    Real.zero_rpow (by linarith : e + 1 ≠ 0), sub_zero]

/-- Internal (#106). Integration over early sources costs a uniform constant;
an extra inverse lag power costs exactly that power of the terminal time. -/
theorem cutoffVariance_earlySource_integral_le {t γ : ℝ} (ht : 0 < t)
    (hγ : γ ∈ Icc (0 : ℝ) (1 / 8)) :
    IntegrableOn (fun d : ℝ => d ^ (-1 - γ)) (Ioc (t / 2) t) ∧
      (∫ d in Ioc (t / 2) t, d ^ (-1 - γ)) ≤ 2 * t ^ (-γ) := by
  have hhalf : 0 < t / 2 := half_pos ht
  have hle : t / 2 ≤ t := by linarith
  have hInt : IntegrableOn (fun d : ℝ => d ^ (-1 - γ)) (Ioc (t / 2) t) := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp ?_
    refine intervalIntegral.intervalIntegrable_rpow (a := t / 2) (b := t) (Or.inr ?_)
    intro hz
    rw [uIcc_of_le hle] at hz
    exact hhalf.not_ge hz.1
  refine ⟨hInt, ?_⟩
  have hpoint : ∀ d ∈ Ioc (t / 2) t, d ^ (-1 - γ) ≤ (t / 2) ^ (-1 - γ) :=
    fun d hd => Real.rpow_le_rpow_of_nonpos hhalf hd.1.le (by linarith [hγ.1])
  have hconst : IntegrableOn (fun _ : ℝ => (t / 2) ^ (-1 - γ)) (Ioc (t / 2) t) :=
    integrableOn_const ((measure_mono Ioc_subset_Icc_self).trans_lt
      isCompact_Icc.measure_lt_top).ne
  calc
    _ ≤ ∫ _ in Ioc (t / 2) t, (t / 2) ^ (-1 - γ) :=
      setIntegral_mono_on hInt hconst measurableSet_Ioc hpoint
    _ = (t / 2) ^ (-γ) := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hle, smul_eq_mul,
        show t - t / 2 = t / 2 by ring]
      nth_rw 1 [← Real.rpow_one (t / 2)]
      rw [← Real.rpow_add hhalf]
      congr 1
      ring
    _ = t ^ (-γ) * (2 : ℝ) ^ γ := by
      rw [div_eq_mul_inv, Real.mul_rpow ht.le (by norm_num), Real.inv_rpow two_pos.le,
        ← Real.rpow_neg two_pos.le, neg_neg]
    _ ≤ _ := by
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg ht.le _)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two
        (hγ.2.trans (by norm_num : (1 : ℝ) / 8 ≤ 1))

private theorem variance_lateSource_integral_le {T t γ : ℝ} (ht : 0 < t) (htT : t ≤ T)
    (hγ : γ ∈ Icc (0 : ℝ) (1 / 8)) :
    IntegrableOn (fun d : ℝ => T ^ (-(1 / 4 : ℝ)) * d ^ (-(3 / 4 : ℝ) - γ)) (Ioc 0 t) ∧
      (∫ d in Ioc 0 t, T ^ (-(1 / 4 : ℝ)) * d ^ (-(3 / 4 : ℝ) - γ)) ≤ 8 * t ^ (-γ) := by
  have he : -1 < -(3 / 4 : ℝ) - γ := by linarith [hγ.2]
  have hDen : 0 < (1 / 4 : ℝ) - γ := by linarith [hγ.2]
  have hT : 0 < T := ht.trans_le htT
  have hi : IntegrableOn (fun d : ℝ => d ^ (-(3 / 4 : ℝ) - γ)) (Ioc 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
      (intervalIntegral.intervalIntegrable_rpow' he)
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, variance_integral_Ioc_rpow_zero ht.le he,
    show -(3 / 4 : ℝ) - γ + 1 = 1 / 4 - γ by ring, ← mul_div_assoc]
  have hRatio : T ^ (-(1 / 4 : ℝ)) * t ^ (1 / 4 - γ) ≤ t ^ (-γ) := by
    calc
      _ ≤ t ^ (-(1 / 4 : ℝ)) * t ^ (1 / 4 - γ) := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos ht htT (by norm_num)) (Real.rpow_nonneg ht.le _)
      _ = _ := by rw [← Real.rpow_add ht, show -(1 / 4 : ℝ) + (1 / 4 - γ) = -γ by ring]
  apply (div_le_iff₀ hDen).mpr
  refine hRatio.trans ?_
  have hDen' : 1 ≤ 8 * (1 / 4 - γ) := by linarith [hγ.2]
  calc
    t ^ (-γ) ≤ t ^ (-γ) * (8 * (1 / 4 - γ)) :=
      le_mul_of_one_le_right (Real.rpow_nonneg ht.le _) hDen'
    _ = _ := by ring

/-- Internal (#106). The lag envelope is integrable on the source window,
uniformly in the horizon and with the extra lag power used for the cutoff rate. -/
theorem cutoffVariance_lagEnvelope_integral_le {T t γ : ℝ} (ht : 0 < t) (htT : t ≤ T)
    (hγ : γ ∈ Icc (0 : ℝ) (1 / 8)) :
    IntegrableOn (fun d => d ^ (-γ) * cutoffVarianceLagEnvelope T t d) (Ioc 0 t) ∧
      (∫ d in Ioc 0 t, d ^ (-γ) * cutoffVarianceLagEnvelope T t d) ≤ 10 * t ^ (-γ) := by
  let L (d : ℝ) := T ^ (-(1 / 4 : ℝ)) * d ^ (-(3 / 4 : ℝ) - γ)
  let E := (Ioc (t / 2) t).indicator (fun d : ℝ => d ^ (-1 - γ))
  obtain ⟨hL, hLe⟩ := variance_lateSource_integral_le ht htT hγ
  obtain ⟨hE, hEe⟩ := cutoffVariance_earlySource_integral_le ht hγ
  change IntegrableOn L (Ioc 0 t) at hL
  have hEcho : IntegrableOn E (Ioc 0 t) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr hE |>.integrableOn
  have hEq : (fun d => d ^ (-γ) * cutoffVarianceLagEnvelope T t d) =ᵐ[
      (volume : Measure ℝ).restrict (Ioc 0 t)] fun d => L d + E d := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with d hd
    have hInv : d ^ (-γ) * d⁻¹ = d ^ (-1 - γ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hd.1, show -γ + -1 = -1 - γ by ring]
    have hLate : d ^ (-γ) * (T ^ (-(1 / 4 : ℝ)) * d ^ (-(3 / 4 : ℝ))) = L d := by
      change _ = T ^ (-(1 / 4 : ℝ)) * d ^ (-(3 / 4 : ℝ) - γ)
      rw [mul_left_comm, ← Real.rpow_add hd.1, show -γ + -(3 / 4 : ℝ) = -(3 / 4) - γ by ring]
    dsimp only [cutoffVarianceLagEnvelope, E]
    rw [mul_add, hLate]
    by_cases h : d ∈ Ioc (t / 2) t
    · rw [indicator_of_mem h, indicator_of_mem h, hInv]
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
  refine ⟨(hL.add hEcho).congr hEq.symm, ?_⟩
  rw [integral_congr_ae hEq, integral_add hL hEcho]
  have heq : (∫ d in Ioc 0 t, E d) = ∫ d in Ioc (t / 2) t, d ^ (-1 - γ) := by
    dsimp only [E]
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc_left (half_pos ht).le)]
  rw [heq]
  exact (add_le_add hLe hEe).trans_eq (by ring)

end LagMass

end YangMillsGlobal.Proofs.CutoffEnhancement

end
