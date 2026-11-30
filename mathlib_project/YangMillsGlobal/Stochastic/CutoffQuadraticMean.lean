/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffQuadraticWickJets
public import YangMillsGlobal.Stochastic.CutoffDerivativeEntryAlgebra

import Mathlib.MeasureTheory.Integral.Prod
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.Stochastic.CutoffVarianceDefect
import YangMillsGlobal.YMFlow.Bracket

/-! # Pointwise quadratic means and the trace cancellation -/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace TensorProduct

namespace YangMillsGlobal.Proofs.CutoffEnhancement

universe u

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ} {Ω : Type u} [MeasurableSpace Ω]

local notation "Conn" => OneFormVal 𝔤
local notation "Y" => NoiseSpace 𝔤 V

/-- Internal. The unweighted pointwise expectation in the first cubic contraction. -/
@[expose] noncomputable def cutoffQuadraticForcingMean (I : Inputs S χ Ω)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2) (m : ℕ) (t : ℝ) (x : Torus2) : Y :=
  ∫ ω, Q (I.L ω m t x) (covD (yAct S) (I.B t) k (I.L ω m t) x) ∂I.P

/-- Internal. At a fixed positive time the integrand of the quadratic forcing mean is
integrable and the mean is the contraction of the tested value and covariant-gradient rows. -/
theorem cutoffQuadraticForcingMean_rows (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2) (m : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 I.T) (x : Torus2)
    {a : Type*} [Fintype a] (e : OrthonormalBasis a ℝ Y) :
    letI : IsProbabilityMeasure I.P := hI.1
    let W := hI.2.1
    ∃ f g : a → cylindricalIntervalClosure Y,
      (∀ i, (fun ω => inner ℝ (e i) (I.L ω m t x)) =ᵐ[I.P] W.cylindricalIntegration (f i)) ∧
      (∀ i, (fun ω => inner ℝ (e i) (covD (yAct S) (I.B t) k (I.L ω m t) x)) =ᵐ[I.P]
        W.cylindricalIntegration (g i)) ∧
      Integrable (fun ω => Q (I.L ω m t x) (covD (yAct S) (I.B t) k (I.L ω m t) x)) I.P ∧
      cutoffQuadraticForcingMean I Q k m t x =
        ∑ p : a × a, inner ℝ (f p.1) (g p.2) • Q (e p.1) (e p.2) := by
  let : IsProbabilityMeasure I.P := hI.1
  have hF (i : a) := exists_ae_cutoffLinearSum_covD_test I hχ hT₀ hκ hκ₁ hI m ht x k
    (innerSL ℝ (e i)) 0
  have hG (i : a) := exists_ae_cutoffLinearSum_covD_test I hχ hT₀ hκ hκ₁ hI m ht x k
    0 (innerSL ℝ (e i))
  choose f hf using hF
  choose g hg using hG
  have hf' (i : a) :
      (fun ω => inner ℝ (e i) (I.L ω m t x)) =ᵐ[I.P] hI.2.1.cylindricalIntegration (f i) := by
    simpa only [innerSL_apply_apply, zero_apply, add_zero] using hf i
  have hg' (i : a) :
      (fun ω => inner ℝ (e i) (covD (yAct S) (I.B t) k (I.L ω m t) x)) =ᵐ[I.P]
        hI.2.1.cylindricalIntegration (g i) := by
    simpa only [innerSL_apply_apply, zero_apply, zero_add] using hg i
  obtain ⟨hi, hm, _⟩ := cutoffQuadratic_bilinearPair I hI.2.1 e e Q f g hf' hg'
  exact ⟨f, g, hf', hg', hi, hm⟩

/-- Internal. The cutoff forcing mean is a genuine Bochner expectation. -/
theorem integrable_cutoffQuadraticForcing (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2) (m : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 I.T) (x : Torus2) :
    Integrable (fun ω => Q (I.L ω m t x) (covD (yAct S) (I.B t) k (I.L ω m t) x)) I.P := by
  obtain ⟨_, _, _, _, h, _⟩ :=
    cutoffQuadraticForcingMean_rows I hχ hT₀ hκ hκ₁ hI Q k m ht x (stdOrthonormalBasis ℝ Y)
  exact h

/-- Internal. The integrand defining the mean is a.e. strongly measurable at each point. -/
theorem aestronglyMeasurable_cutoffQuadraticForcing (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2) (m : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 I.T) (x : Torus2) :
    AEStronglyMeasurable (fun ω => Q (I.L ω m t x) (covD (yAct S) (I.B t) k (I.L ω m t) x))
      I.P :=
  (integrable_cutoffQuadraticForcing I hχ hT₀ hκ hκ₁ hI Q k m ht x).aestronglyMeasurable

/-- Internal. The pointwise forcing expectation is jointly strongly measurable on the
positive slab after multiplication by any deterministic time power. -/
theorem stronglyMeasurable_weightedCutoffQuadraticForcingMean
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2) (m : ℕ) (β : ℝ) :
    StronglyMeasurable (fun z : (Ioc (0 : ℝ) I.T) × Torus2 =>
      ((z.1 : ℝ) ^ β) • cutoffQuadraticForcingMean I Q k m z.1 z.2) := by
  let : IsProbabilityMeasure I.P := hI.1
  let A := (Ioc (0 : ℝ) I.T) × Torus2
  obtain ⟨X, Z, hX, hZ, hEq⟩ := exists_joint_cutoffLinearSum_covD I hχ hT₀ hκ hκ₁ hI m
  let L := Q.toContinuousBilinearMap
  have hQ : StronglyMeasurable (fun p : Ω × A => Q (X p) (Z k p)) :=
    L.continuous₂.comp_stronglyMeasurable (hX.prodMk (hZ k))
  have he : (fun z : A => ∫ ω, Q (X (ω, z)) (Z k (ω, z)) ∂I.P) =
      fun z : A => cutoffQuadraticForcingMean I Q k m z.1 z.2 := by
    funext z
    exact integral_congr_ae (hEq.mono fun ω h => congrArg₂ (fun a b => Q a b) (h z).1 ((h z).2 k))
  have hMean : StronglyMeasurable (fun z : A => cutoffQuadraticForcingMean I Q k m z.1 z.2) := by
    rw [← he]
    exact hQ.integral_prod_left'
  have hβ : Continuous (fun z : A => (z.1 : ℝ) ^ β) :=
    (continuous_subtype_val.comp continuous_fst).rpow_const (fun z => Or.inl (ne_of_gt z.1.2.1))
  exact hβ.stronglyMeasurable.smul hMean

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem quadraticBilinear_eq_sum_basis
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a : Type*} [Fintype a] (e : OrthonormalBasis a ℝ Y)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] E) (u v : Y) :
    Q u v = ∑ p : a × a, (inner ℝ (e p.1) u * inner ℝ (e p.2) v) • Q (e p.1) (e p.2) := by
  classical
  rw [← Finset.univ_product_univ, Finset.sum_product]
  conv_lhs => rw [← e.sum_repr' u, ← e.sum_repr' v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

private theorem quadraticBilinearTrace_eq_sum_rows
    {a : Type*} [Fintype a] (e : OrthonormalBasis a ℝ Y)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (K J : Y →L[ℝ] Y) :
    (∑ i, Q (K (e i)) (J (e i))) =
      ∑ p : a × a, inner ℝ (K.adjoint (e p.1)) (J.adjoint (e p.2)) • Q (e p.1) (e p.2) := by
  calc
    _ = ∑ i, ∑ p : a × a,
          (inner ℝ (e p.1) (K (e i)) * inner ℝ (e p.2) (J (e i))) •
            Q (e p.1) (e p.2) :=
      Finset.sum_congr rfl fun i _ => quadraticBilinear_eq_sum_basis e Q _ _
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      simpa only [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
        real_inner_comm (J (e _)) (e p.2)] using
        e.sum_inner_mul_inner (K.adjoint (e p.1)) (J.adjoint (e p.2))

/-- Internal. The actual value--gradient expectation is the integral of the corresponding
noise-basis contraction of the unregulated heat kernel and its terminal covariant gradient. -/
theorem cutoffQuadraticForcingMean_eq_kernelTraceIntegral (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2) (m : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 I.T)
    (x : Torus2) {a : Type*} [Fintype a] (e : OrthonormalBasis a ℝ Y) :
    let H (z : ℝ × Torus2) := (rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹) (t - z.1)) ^ 2 •
      ∑ i, Q (yKernel I.q I.p z.1 z.2 t x (e i))
        (cutoffQuadraticGradientKernel I k z.1 z.2 t x (e i))
    let D := Prod.fst ⁻¹' Ioc (0 : ℝ) t
    IntegrableOn H D ∧ cutoffQuadraticForcingMean I Q k m t x = ∫ z in D, H z := by
  classical
  intro H D
  let : IsProbabilityMeasure I.P := hI.1
  let W := hI.2.1
  let K (s : ℝ) (y : Torus2) := rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹) (t - s) • yKernel I.q I.p s y t x
  let J (s : ℝ) (y : Torus2) := rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹) (t - s) •
    cutoffQuadraticGradientKernel I k s y t x
  obtain ⟨F, hF, hValue⟩ := exists_ae_cutoffVariance_linearSum_rows I hχ hT₀ hκ hκ₁ hI m ht x
  obtain ⟨G, hG, hGrad⟩ := exists_ae_cutoffLinearSum_covD_rows I hχ hT₀ hκ hκ₁ hI m k ht x
  let c (p : a × a) (z : ℝ × Torus2) :=
    inner ℝ ((K z.1 z.2).adjoint (e p.1)) ((J z.1 z.2).adjoint (e p.2))
  let v (p : a × a) := Q (e p.1) (e p.2)
  let f (i : a) := cylindricalVectorTest F (innerSL ℝ (e i))
  let g (i : a) := cylindricalVectorTest G (innerSL ℝ (e i))
  have hD : MeasurableSet D := measurableSet_Ioc.preimage measurable_fst
  have hi (p : a × a) : IntegrableOn (c p) D := by
    apply (integrable_indicator_iff hD).1
    refine (L2.integrable_inner (𝕜 := ℝ) (f p.1 : Lp Y 2 volume) (g p.2 : Lp Y 2 volume)).congr ?_
    filter_upwards [ae_cylindricalVectorTest_eq_adjoint K 0 t F (e p.1) hF,
      ae_cylindricalVectorTest_eq_adjoint J 0 t G (e p.2) hG] with z hz₁ hz₂
    change inner ℝ ((f p.1 : Lp Y 2 volume) z) ((g p.2 : Lp Y 2 volume) z) = _
    rw [hz₁, hz₂]
    by_cases hz : z ∈ Prod.fst ⁻¹' Ioc 0 t
    · simp only [D, indicator_of_mem hz, c]
    · simp only [D, indicator_of_notMem hz, inner_zero_left]
  have he (p : a × a) :
      inner ℝ (f p.1) (g p.2) = ∫ z in D, c p z := by
    rw [← W.integral_mul_apply_cylindricalVectorIntegral F G (innerSL ℝ (e p.1))
      (innerSL ℝ (e p.2))]
    exact W.integral_mul_inner_kernelVectorIntegral K J 0 t F G (e p.1) (e p.2) hF hG
  have hV (i : a) : (fun ω => inner ℝ (e i) (I.L ω m t x)) =ᵐ[I.P]
      W.cylindricalIntegration (f i) := by
    have hh : (fun ω => inner ℝ (e i) (I.L ω m t x)) =ᵐ[I.P] fun ω =>
        inner ℝ (e i) (W.cylindricalVectorIntegral F ω) :=
      hValue.mono fun _ h => congrArg (inner ℝ (e i)) h
    exact hh.trans (W.ae_apply_cylindricalVectorIntegral F (innerSL ℝ (e i)))
  have hJ (i : a) : (fun ω => inner ℝ (e i) (covD (yAct S) (I.B t) k (I.L ω m t) x)) =ᵐ[I.P]
      W.cylindricalIntegration (g i) := by
    have hh :
        (fun ω => inner ℝ (e i) (covD (yAct S) (I.B t) k (I.L ω m t) x)) =ᵐ[I.P] fun ω =>
          inner ℝ (e i) (W.cylindricalVectorIntegral G ω) :=
      hGrad.mono fun _ h => congrArg (inner ℝ (e i)) h
    exact hh.trans (W.ae_apply_cylindricalVectorIntegral G (innerSL ℝ (e i)))
  have hsum (z : ℝ × Torus2) : (∑ p, c p z • v p) = H z := by
    rw [show (∑ p, c p z • v p) = ∑ i, Q (K z.1 z.2 (e i)) (J z.1 z.2 (e i)) from
      (quadraticBilinearTrace_eq_sum_rows e Q _ _).symm]
    simp only [K, J, smul_apply, map_smul, LinearMap.smul_apply, smul_smul, ← pow_two,
      Finset.smul_sum, H]
  have hInt (p : a × a) : IntegrableOn (fun z => c p z • v p) D := (hi p).smul_const _
  refine ⟨(integrable_finsetSum _ fun p _ => hInt p).congr (ae_of_all _ hsum), ?_⟩
  have hMean := (cutoffQuadratic_bilinearPair I W e e Q f g hV hJ).2.1
  change cutoffQuadraticForcingMean I Q k m t x = _ at hMean
  calc
    _ = ∑ p, (∫ z in D, c p z) • v p :=
      hMean.trans (Finset.sum_congr rfl fun p _ => congrArg (fun r : ℝ => r • v p) (he p))
    _ = ∫ z in D, ∑ p, c p z • v p := by
      rw [integral_finsetSum _ (fun p _ => hInt p)]
      exact Finset.sum_congr rfl fun p _ => (integral_smul_const (c p) (v p)).symm
    _ = _ := integral_congr_ae (ae_of_all _ hsum)

/-- Internal. An integrable unregulated kernel trace gives a bound and a regulator-free
limit for the weighted expectation at the fixed terminal point. -/
theorem cutoffQuadraticForcingMean_weighted_of_integrable_kernelTrace
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2) {t : ℝ} (ht : t ∈ Ioc 0 I.T)
    (x : Torus2) (β : ℝ) {a : Type*} [Fintype a] (e : OrthonormalBasis a ℝ Y) :
    let H (z : ℝ × Torus2) := ∑ i, Q (yKernel I.q I.p z.1 z.2 t x (e i))
      (cutoffQuadraticGradientKernel I k z.1 z.2 t x (e i))
    let D := Prod.fst ⁻¹' Ioo (0 : ℝ) t
    IntegrableOn H D →
      (∀ m, ‖t ^ β • cutoffQuadraticForcingMean I Q k m t x‖ ≤
        t ^ β * ∫ z in D, ‖H z‖) ∧
      Tendsto (fun m => t ^ β • cutoffQuadraticForcingMean I Q k m t x) atTop
        (nhds (t ^ β • ∫ z in D, H z)) := by
  intro H D hH
  let μ := (volume : Measure (ℝ × Torus2)).restrict D
  let ε (m : ℕ) := ((2 : ℝ) ^ m)⁻¹
  let a (m : ℕ) (z : ℝ × Torus2) := rhoEps I.ρ (ε m) (t - z.1) ^ 2
  have hD : MeasurableSet D := measurableSet_Ioo.preimage measurable_fst
  have hmem : ∀ᵐ z ∂μ, z ∈ D := ae_restrict_mem hD
  have hρ := hI.2.2.2.1
  have ha (m : ℕ) : ∀ᵐ z ∂μ, a m z ∈ Icc (0 : ℝ) 1 :=
    hmem.mono fun z hz => by
      have hpos : 0 < t - z.1 := sub_pos.mpr hz.2
      have hr := rhoEps_mem_Icc_of_nonneg_lag (ε := ε m) hρ hpos.le
      exact ⟨sq_nonneg _, pow_le_one₀ hr.1 hr.2⟩
  have hm (m : ℕ) : StronglyMeasurable (a m) := by
    have hcont : Continuous (rhoEps I.ρ (ε m)) :=
      hρ.1.continuous.comp (continuous_const.mul continuous_id)
    exact ((hcont.comp (continuous_const.sub continuous_fst)).pow 2).stronglyMeasurable
  have heq (m : ℕ) : cutoffQuadraticForcingMean I Q k m t x = ∫ z, a m z • H z ∂μ := by
    have hS : D =ᵐ[(volume : Measure (ℝ × Torus2))] Prod.fst ⁻¹' Ioc (0 : ℝ) t :=
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
        (ν := (volume : Measure Torus2))).preimage_ae_eq Ioo_ae_eq_Ioc
    exact (cutoffQuadraticForcingMean_eq_kernelTraceIntegral I hχ hT₀ hκ hκ₁ hI Q k m ht x e).2
      |>.trans (setIntegral_congr_set hS.symm)
  have hdom (m : ℕ) : ∀ᵐ z ∂μ, ‖a m z • H z‖ ≤ ‖H z‖ :=
    (ha m).mono fun z hz => by
      rw [norm_smul, Real.norm_of_nonneg hz.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hz.2
  refine ⟨fun m => ?_, ?_⟩
  · rw [heq m, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht.1.le _)
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hH.norm (hdom m))
  have hε : Tendsto ε atTop (nhds (0 : ℝ)) := by
    simpa only [ε, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num)
  have hLag : Tendsto (fun m => 2 * ε m ^ 2) atTop (nhds (0 : ℝ)) := by
    simpa using (hε.pow 2).const_mul 2
  have hlim : Tendsto (fun m => ∫ z, a m z • H z ∂μ) atTop (nhds (∫ z, H z ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖H z‖)
      (Eventually.of_forall fun m => (hm m).aestronglyMeasurable.smul hH.aestronglyMeasurable)
      (.of_forall hdom) hH.norm ?_
    filter_upwards [hmem] with z hz
    have hpos : 0 < t - z.1 := sub_pos.mpr hz.2
    refine tendsto_const_nhds.congr' ((hLag.eventually (gt_mem_nhds hpos)).mono fun m hm => ?_)
    simp only [a, rhoEps_eq_one_of_two_sq_le_lag hρ (show 0 < ε m by dsimp [ε]; positivity)
      hm.le, one_pow, one_smul]
  simp_rw [heq]
  exact (continuous_const_smul (t ^ β)).continuousAt.tendsto.comp hlim

private theorem derivativeBracketSlots_noiseCovarianceTensor
    (S : YMHSetting n 𝔤 V) (i j : Fin 2) :
    TensorProduct.lift (derivativeBracketSlots S i j) (noiseCovarianceTensor 𝔤 V) = 0 := by
  classical
  let e := (Pi.orthonormalBasis (fun _ : Fin 2 => stdOrthonormalBasis ℝ 𝔤)).prod
    (stdOrthonormalBasis ℝ V)
  rw [noiseCovarianceTensor, InnerProductSpace.canonicalCovariantTensor_eq_sum Y e, map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [TensorProduct.lift.tmul]
  change S.bracket ((e a).fst i) ((e a).fst j) = 0
  rcases a with ⟨k, a⟩ | a
  · have he : (e (Sum.inl ⟨k, a⟩)).fst =
        PiLp.single 2 k (stdOrthonormalBasis ℝ 𝔤 a) := by
      rw [show e = _ from rfl, OrthonormalBasis.prod_apply]
      exact Pi.orthonormalBasis_apply _ _
    rw [he, PiLp.single_apply, PiLp.single_apply]
    split <;> split <;> simp [S.bracket_self]
  · have he : (e (Sum.inr a)).fst = 0 := by
      rw [show e = _ from rfl, OrthonormalBasis.prod_apply]
      rfl
    simp [he]

/-- Internal. The zeroth-order bracket mean is a projection of Job 6's actual variance
defect. The flat subtraction vanishes under this projection. -/
theorem cutoffQuadratic_connBracketMean_eq_varianceDefect
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    (i j : Fin 2) (m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 I.T) (x : Torus2) :
    (∫ ω, S.bracket ((I.L ω m t x).fst i) ((I.L ω m t x).fst j) ∂I.P) =
      TensorProduct.lift (derivativeBracketSlots S i j) (varianceDefect I ϰ m t x) := by
  let U (ω : Ω) := I.L ω m t x
  let A := (TensorProduct.lift (derivativeBracketSlots S i j)).toContinuousLinearMap
  have hMem := memLp_cutoffVariance_linearSum I hχ hT₀ hκ hκ₁ hI m ht x
  have hInt : Integrable (fun ω => U ω ⊗ₜ[ℝ] U ω) I.P := by
    rw [← memLp_one_iff_integrable]
    exact MemLp.of_bilin (TensorProduct.tmul ℝ) 1 hMem hMem TensorProduct.continuous_tmul
      (.of_forall fun ω => by simp)
  change (∫ ω, A (U ω ⊗ₜ[ℝ] U ω) ∂I.P) = A (varianceDefect I ϰ m t x)
  rw [A.integral_comp_comm hInt, varianceDefect_eq_integral_linearSum I hχ hT₀ hκ hκ₁ hI m ht x,
    map_sub, map_smul, show A (noiseCovarianceTensor 𝔤 V) = 0 from
      derivativeBracketSlots_noiseCovarianceTensor S i j, smul_zero, sub_zero]

/-- Internal. A forcing applied to the connection value and the Higgs first derivative
has zero mean by orthogonality of the two cylindrical noise sectors. -/
theorem cutoffQuadratic_mixedForcing_mean (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Q : Conn →ₗ[ℝ] V →ₗ[ℝ] E) (k : Fin 2) (m : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 I.T) (x : Torus2) :
    let F := fun ω => Q (I.L ω m t x).fst (covD (yAct S) (I.B t) k (I.L ω m t) x).snd
    Integrable F I.P ∧ (∫ ω, F ω ∂I.P) = 0 := by
  let : IsProbabilityMeasure I.P := hI.1
  let W := hI.2.1
  let e := stdOrthonormalBasis ℝ Conn
  let e' := stdOrthonormalBasis ℝ V
  let ℓ (i : Fin (Module.finrank ℝ Conn)) := (innerSL ℝ (e i)).comp (derivativeConnSlot (V := V))
  let ℓ' (i : Fin (Module.finrank ℝ V)) := (innerSL ℝ (e' i)).comp (derivativeHiggsSlot (𝔤 := 𝔤))
  have hℓ (i) : (ℓ i).comp yInr = 0 := by
    ext v
    change inner ℝ (e i) (0 : Conn) = 0
    exact inner_zero_right _
  have hℓ' (i) : (ℓ' i).comp yInl = 0 := by
    ext v
    change inner ℝ (e' i) (0 : V) = 0
    exact inner_zero_right _
  have hF (i) := exists_ae_cutoffLinearSum_covD_projectedTest I hχ hT₀ hκ hκ₁ hI m ht x k
    (ℓ i) 0
  have hG (i) := exists_ae_cutoffLinearSum_covD_projectedTest I hχ hT₀ hκ hκ₁ hI m ht x k
    0 (ℓ' i)
  choose f g hf using hF
  choose f' g' hg using hG
  let c (i) := cylindricalIntervalClosureMap (connectionNoiseEmbedding (V := V)) (f i)
  let d (i) := cylindricalIntervalClosureMap (higgsNoiseEmbedding (𝔤 := 𝔤)) (g' i)
  have hc (i) : (fun ω => inner ℝ (e i) (I.L ω m t x).fst) =ᵐ[I.P]
      W.cylindricalIntegration (c i) := by
    rw [W.cylindricalIntegration_connectionEmbedding (f i)]
    have hz := (hf i).2.1 (hℓ i) (by simp)
    have he := (hf i).2.2
    rw [hz, map_zero] at he
    filter_upwards [he, Lp.coeFn_zero ℝ 2 I.P] with ω hω hzero
    simpa only [ℓ, ContinuousLinearMap.comp_apply, innerSL_apply_apply, derivativeConnSlot,
      WithLp.fstL_apply, zero_apply, hzero, Pi.zero_apply, add_zero] using hω
  have hd (i) :
      (fun ω => inner ℝ (e' i) (covD (yAct S) (I.B t) k (I.L ω m t) x).snd) =ᵐ[I.P]
        W.cylindricalIntegration (d i) := by
    rw [W.cylindricalIntegration_higgsEmbedding (g' i)]
    have hz := (hg i).1 (by simp) (hℓ' i)
    have he := (hg i).2.2
    rw [hz, map_zero] at he
    filter_upwards [he, Lp.coeFn_zero ℝ 2 I.P] with ω hω hzero
    simpa only [ℓ', ContinuousLinearMap.comp_apply, innerSL_apply_apply, derivativeHiggsSlot,
      WithLp.sndL_apply, zero_apply, hzero, Pi.zero_apply, zero_add] using hω
  obtain ⟨hi, hm, _⟩ := cutoffQuadratic_bilinearPair I W e e' Q c d hc hd
  refine ⟨hi, hm.trans ?_⟩
  exact Finset.sum_eq_zero fun p _ => by
    rw [show inner ℝ (c p.1) (d p.2) = 0 from
      inner_cylindricalIntervalClosureMap_connection_higgs _ _, zero_smul]

/-- Internal. The actual mixed forcing coefficient used in the derivative entries has
zero expectation on the positive slab. -/
theorem cutoffQuadraticForcingMean_derivativeMixedQ (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    (k : Fin 2) (m : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 I.T) (x : Torus2) :
    cutoffQuadraticForcingMean I (derivativeMixedQ S k) k m t x = 0 := by
  let Q := (ContinuousLinearMap.coeLM ℝ).comp
    (S.ρStar.comp (PiLp.proj 2 (fun _ : Fin 2 => 𝔤) k).toLinearMap)
  obtain ⟨hi, he⟩ := cutoffQuadratic_mixedForcing_mean I hχ hT₀ hκ hκ₁ hI Q k m ht x
  let F (ω : Ω) := Q (I.L ω m t x).fst (covD (yAct S) (I.B t) k (I.L ω m t) x).snd
  let R : V →L[ℝ] Y := yInr
  have he' : (∫ ω, F ω ∂I.P) = 0 := he
  change (∫ ω, R ((2 : ℝ) • F ω) ∂I.P) = 0
  calc
    _ = R (∫ ω, (2 : ℝ) • F ω ∂I.P) := R.integral_comp_comm (hi.smul (2 : ℝ))
    _ = 0 := by rw [integral_smul, he', smul_zero, map_zero]

/-- Internal. The quarter-turn identities give the connection mean's antisymmetrized
first-derivative expression, before commuting the derivative through expectation. -/
theorem quadraticConn_mean_algebra {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : Fin 2 → Fin 2 → Fin 2 → E)
    (hdiag : ∀ k, C k 0 0 = C k 1 1) (hoff : ∀ k, C k 0 1 = -C k 1 0) (i : Fin 2) :
    (∑ k, ((2 : ℝ) • C k k i - C i k k)) = ∑ k, (C k k i - C k i k) := by
  refine (Fin.forall_fin_two (p := fun i =>
    (∑ k, ((2 : ℝ) • C k k i - C i k k)) = ∑ k, (C k k i - C k i k))).2 ⟨?_, ?_⟩ i
  · simp only [Fin.sum_univ_two, ← hdiag, two_smul]
    rw [hoff 1]
    abel
  · simp only [Fin.sum_univ_two, ← hdiag, two_smul]
    rw [hoff 0]
    abel

/-- Internal. For a trace-zero forcing, the product of the two transported flat leading
terms vanishes. The equality separates the two error terms before estimation. -/
theorem quadraticTraceZero_split
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hTrace : ∑ i, Q (stdOrthonormalBasis ℝ Y i) (stdOrthonormalBasis ℝ Y i) = 0)
    {a : Type*} [Fintype a] (e : OrthonormalBasis a ℝ Y) (U : Y ≃ₗᵢ[ℝ] Y)
    (K D : Y →L[ℝ] Y) (c d : ℝ) :
    (∑ i, Q (K (e i)) (D (e i))) =
      (∑ i, Q (K (e i)) (D (e i) - d • U (e i))) +
        ∑ i, Q (K (e i) - c • U (e i)) (d • U (e i)) := by
  have hU : (∑ i, Q (U (e i)) (U (e i))) = 0 := by
    have h := congrArg (TensorProduct.lift Q)
      ((InnerProductSpace.canonicalCovariantTensor_eq_sum Y (e.map U)).symm.trans
        (InnerProductSpace.canonicalCovariantTensor_eq_sum Y (stdOrthonormalBasis ℝ Y)))
    simpa only [map_sum, TensorProduct.lift.tmul, OrthonormalBasis.map_apply, hTrace] using h
  have h (i : a) : Q (K (e i)) (D (e i)) =
      (Q (K (e i)) (D (e i) - d • U (e i)) +
        Q (K (e i) - c • U (e i)) (d • U (e i))) + (c * d) • Q (U (e i)) (U (e i)) := by
    have he : Q (c • U (e i)) (d • U (e i)) = (c * d) • Q (U (e i)) (U (e i)) := by
      rw [map_smul Q, LinearMap.smul_apply, map_smul, smul_smul]
    rw [map_sub (Q (K (e i))), map_sub Q, LinearMap.sub_apply, he]
    abel
  calc
    _ = ∑ i, ((Q (K (e i)) (D (e i) - d • U (e i)) +
          Q (K (e i) - c • U (e i)) (d • U (e i))) + (c * d) • Q (U (e i)) (U (e i))) :=
      Finset.sum_congr rfl fun i _ => h i
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.smul_sum, hU, smul_zero,
        add_zero]

end YangMillsGlobal.Proofs.CutoffEnhancement

end
