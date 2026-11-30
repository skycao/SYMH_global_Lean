/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.TestedFieldRandomDistribution
public import YangMillsGlobal.Stochastic.CylindricalCutoffResponse
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Identifying the synthesized tested field with the `L²` tested response

Internal support for #106/#107.

* `componentTestDual Λ v`: the scalar test dual `φ ↦ Λ (φ • v)` obtained from a continuous
  linear map on `C(𝕋², Y)` by fixing the component `v`.
* `exists_random_testDual_ae_eq_of_norm_le_cNorm_zero`: an `L²(μ)`-valued test dual bounded by
  the `C⁰` norm has cosine/sine coordinates with uniformly bounded second moments; Fourier
  synthesis of those coordinates gives a random distribution `U` whose evaluation on every test
  `φ` is a version of the `L²` value on `φ`.
* `IsInitialClassFlow.exists_random_testDual_testedCurvatureResponse_component`: the same, for a
  fixed component of the actual uncut tested curvature response `Λ₀` of
  `exists_testedCutoffCurvatureResponse_clm`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

section Component

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A scalar test function times a fixed vector, as a continuous map on the torus. -/
@[expose] noncomputable def testComponentEmbedding (v : Y) : testFunctions →ₗ[ℝ] C(Torus2, Y) where
  toFun φ := ⟨fun x => (φ : Torus2 → ℝ) x • v, (continuous_testFunction φ).smul continuous_const⟩
  map_add' φ ψ := by
    ext x
    simp [add_smul]
  map_smul' c φ := by
    ext x
    simp [mul_smul]

theorem testComponentEmbedding_apply (v : Y) (φ : testFunctions) (x : Torus2) :
    testComponentEmbedding v φ x = (φ : Torus2 → ℝ) x • v := rfl

theorem norm_testComponentEmbedding_le (v : Y) (φ : testFunctions) :
    ‖testComponentEmbedding v φ‖ ≤ ‖v‖ * cNorm 0 φ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg v) (cNorm_nonneg 0 φ))).2
    fun x => ?_
  rw [testComponentEmbedding_apply, norm_smul]
  calc ‖(φ : Torus2 → ℝ) x‖ * ‖v‖ ≤ cNorm 0 φ * ‖v‖ :=
        mul_le_mul_of_nonneg_right (norm_testFunction_le_cNorm_zero φ x) (norm_nonneg v)
    _ = ‖v‖ * cNorm 0 φ := mul_comm _ _

/-- The `v`-component `φ ↦ Λ (φ • v)` of a continuous linear map on `C(𝕋², Y)`. -/
@[expose] noncomputable def componentTestDual (Λ : C(Torus2, Y) →L[ℝ] Z) (v : Y) : TestDual Z :=
  (Λ : C(Torus2, Y) →ₗ[ℝ] Z).comp (testComponentEmbedding v)

theorem componentTestDual_apply (Λ : C(Torus2, Y) →L[ℝ] Z) (v : Y) (φ : testFunctions) :
    componentTestDual Λ v φ = Λ (testComponentEmbedding v φ) := rfl

theorem norm_componentTestDual_le (Λ : C(Torus2, Y) →L[ℝ] Z) (v : Y) (φ : testFunctions) :
    ‖componentTestDual Λ v φ‖ ≤ ‖Λ‖ * ‖v‖ * cNorm 0 φ := by
  rw [componentTestDual_apply, mul_assoc]
  exact (Λ.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_testComponentEmbedding_le v φ) (norm_nonneg Λ))

end Component

theorem cNorm_trigCos_zero_le_one (k : Fin 2 → ℤ) : cNorm 0 (trigCos k) ≤ 1 := by
  simpa using cNorm_trigCos_le 0 k

theorem cNorm_trigSin_zero_le_one (k : Fin 2 → ℤ) : cNorm 0 (trigSin k) ≤ 1 := by
  simpa using cNorm_trigSin_le 0 k

section Identification

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The second moment of a real `L²` element is its squared norm. -/
theorem lintegral_enorm_sq_eq_ofReal_norm_sq (f : Lp ℝ 2 μ) :
    ∫⁻ ω, ‖(f : Ω → ℝ) ω‖ₑ ^ 2 ∂μ = ENNReal.ofReal (‖f‖ ^ 2) := by
  have hint := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  have hsq : ‖f‖ ^ 2 = ∫ ω, ‖(f : Ω → ℝ) ω‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  rw [hsq, ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)]
  refine lintegral_congr fun ω => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg ((f : Ω → ℝ) ω))]

/-- Uniform second-moment bound on tests of unit `C⁰` norm. -/
theorem lintegral_enorm_sq_apply_le {L : TestDual (Lp ℝ 2 μ)} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ φ : testFunctions, ‖L φ‖ ≤ K * cNorm 0 φ) {ψ : testFunctions}
    (hψ : cNorm 0 ψ ≤ 1) :
    ∫⁻ ω, ‖(L ψ : Ω → ℝ) ω‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (K ^ 2) := by
  rw [lintegral_enorm_sq_eq_ofReal_norm_sq]
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  exact (hK ψ).trans (mul_le_of_le_one_right hK0 hψ)

private theorem ae_coeFn_finsetSum {ι : Type*} (s : Finset ι) (F : ι → Lp ℝ 2 μ) :
    ∀ᵐ ω ∂μ, ((∑ k ∈ s, F k : Lp ℝ 2 μ) : Ω → ℝ) ω = ∑ k ∈ s, (F k : Ω → ℝ) ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)] with ω hω
    rw [Finset.sum_empty, Finset.sum_empty, hω, Pi.zero_apply]
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (F a) (∑ k ∈ s, F k), ih] with ω h1 h2
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h1, Pi.add_apply, h2]

/-- One Fourier term of a test, mapped by `L`, is a.e. the synthesis term of the coordinates
`L cos_k`, `L sin_k` (unnormalized coefficients, factor `(2π)⁻²`). -/
private theorem ae_apply_testFourierTerm_eq (L : TestDual (Lp ℝ 2 μ)) (φ : testFunctions)
    (k : Fin 2 → ℤ) :
    ∀ᵐ ω ∂μ, (L (testFourierTerm φ k) : Ω → ℝ) ω =
      fourierSynthesisTerm (fun j => (L (trigCos j) : Ω → ℝ) ω)
        (fun j => (L (trigSin j) : Ω → ℝ) ω) φ k := by
  have hLk : L (testFourierTerm φ k) = (2 * Real.pi)⁻¹ ^ 2 •
      (testCosCoeff φ k • L (trigCos k) + testSinCoeff φ k • L (trigSin k)) := by
    simp only [testFourierTerm, map_add, map_smul]
  rw [hLk]
  filter_upwards [Lp.coeFn_smul ((2 * Real.pi)⁻¹ ^ 2)
      (testCosCoeff φ k • L (trigCos k) + testSinCoeff φ k • L (trigSin k)),
    Lp.coeFn_add (testCosCoeff φ k • L (trigCos k)) (testSinCoeff φ k • L (trigSin k)),
    Lp.coeFn_smul (testCosCoeff φ k) (L (trigCos k)),
    Lp.coeFn_smul (testSinCoeff φ k) (L (trigSin k))] with ω h1 h2 h3 h4
  rw [h1, Pi.smul_apply, h2, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply]
  rfl

/-- Internal: an `L²(μ)`-valued test dual bounded by the `C⁰` norm. Its cosine and sine
coordinates have uniformly bounded second moments, and their Fourier synthesis is a random
distribution `U` with measurable evaluations, the synthesis series summing to `U ω φ` on one
almost-sure event, and `U · φ` a version of `L φ` for every test `φ`. -/
theorem exists_random_testDual_ae_eq_of_norm_le_cNorm_zero (L : TestDual (Lp ℝ 2 μ)) {K : ℝ}
    (hK0 : 0 ≤ K) (hK : ∀ φ : testFunctions, ‖L φ‖ ≤ K * cNorm 0 φ) :
    ∃ U : Ω → TestDual ℝ, (∀ ω, IsDistribution (U ω)) ∧
      (∀ φ : testFunctions, Measurable fun ω => U ω φ) ∧
      (∀ᵐ ω ∂μ, ∀ φ : testFunctions,
        HasSum (fourierSynthesisTerm (fun k => (L (trigCos k) : Ω → ℝ) ω)
          (fun k => (L (trigSin k) : Ω → ℝ) ω) φ) (U ω φ)) ∧
      ∀ φ : testFunctions, (fun ω => U ω φ) =ᵐ[μ] (L φ : Ω → ℝ) := by
  classical
  obtain ⟨U, hUd, hUm, hUsum⟩ := exists_random_testDual_hasSum_fourierSynthesisTerm
    (Xc := fun k => (L (trigCos k) : Ω → ℝ)) (Xs := fun k => (L (trigSin k) : Ω → ℝ))
    (C := ENNReal.ofReal (K ^ 2))
    (fun k => (Lp.aestronglyMeasurable (L (trigCos k))).aemeasurable)
    (fun k => (Lp.aestronglyMeasurable (L (trigSin k))).aemeasurable) ENNReal.ofReal_ne_top
    (fun k => lintegral_enorm_sq_apply_le hK0 hK (cNorm_trigCos_zero_le_one k))
    (fun k => lintegral_enorm_sq_apply_le hK0 hK (cNorm_trigSin_zero_le_one k))
  refine ⟨U, hUd, hUm, hUsum, fun φ => ?_⟩
  -- An exhaustion of `ℤ²` by finite sets.
  obtain ⟨u, hu⟩ : ∃ u : ℕ → Finset (Fin 2 → ℤ), Tendsto u atTop atTop := by
    obtain ⟨e, he⟩ := exists_surjective_nat (Fin 2 → ℤ)
    refine ⟨fun n => (Finset.range n).image e, tendsto_atTop_finset_of_monotone ?_ ?_⟩
    · intro a b hab
      change (Finset.range a).image e ⊆ (Finset.range b).image e
      exact Finset.image_subset_image (Finset.range_mono hab)
    · intro x
      obtain ⟨m, rfl⟩ := he x
      exact ⟨m + 1, Finset.mem_image_of_mem e (Finset.mem_range.2 (Nat.lt_add_one m))⟩
  -- `L²` convergence of `L` on the Fourier partial sums (uniform convergence on tests).
  have hLd : IsDistribution L := ⟨0, K, hK⟩
  have hL : HasSum (fun k => L (testFourierTerm φ k)) (L φ) :=
    hLd.hasSum_apply_testFourierTerm φ
  have hLt : Tendsto (fun s : Finset (Fin 2 → ℤ) => ∑ k ∈ s, L (testFourierTerm φ k)) atTop
      (𝓝 (L φ)) := hL
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hLt.comp hu)).exists_seq_tendsto_ae
  have hsums (n : ℕ) := ae_coeFn_finsetSum (μ := μ) (u n) (fun k => L (testFourierTerm φ k))
  filter_upwards [hae, ae_all_iff.2 hsums, ae_all_iff.2 (ae_apply_testFourierTerm_eq L φ),
    hUsum] with ω hω hs ht hU
  have h1 : Tendsto (fun i => ∑ k ∈ u (ns i), fourierSynthesisTerm
      (fun j => (L (trigCos j) : Ω → ℝ) ω) (fun j => (L (trigSin j) : Ω → ℝ) ω) φ k)
      atTop (𝓝 (U ω φ)) :=
    (show Tendsto (fun s : Finset (Fin 2 → ℤ) => ∑ k ∈ s, fourierSynthesisTerm
        (fun j => (L (trigCos j) : Ω → ℝ) ω) (fun j => (L (trigSin j) : Ω → ℝ) ω) φ k)
        atTop (𝓝 (U ω φ)) from hU φ).comp (hu.comp hns.tendsto_atTop)
  refine tendsto_nhds_unique h1 (hω.congr fun i => ?_)
  refine (hs (ns i)).trans ?_
  exact Finset.sum_congr rfl fun k _ => ht k

end Identification

section CurvatureResponse

variable {n : ℕ} {𝔤 V Ω : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)] [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}

/-- Internal: for a fixed component `v`, the actual uncut tested curvature response `Λ₀`
(the `ε → 0` operator-norm limit of the cutoff responses `Λ ε`) has cosine and sine
coordinates `Λ₀ (cos_k • v)`, `Λ₀ (sin_k • v)` with second moments bounded uniformly in `k`.
Their Fourier synthesis is a random distribution `U` with measurable evaluations, its series
summing to `U ω φ` on one almost-sure event, and `U · φ` a version of `Λ₀ (φ • v)` for every
scalar test `φ`. -/
theorem IsInitialClassFlow.exists_random_testDual_testedCurvatureResponse_component
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) {b : ℝ≥0} (hb : 0 < b) (hbT : (b : ℝ) ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hW : IsCylindricalWiener 𝓕 P W) (v : OneFormVal 𝔤) :
    ∃ (Λ : ℝ → C(Torus2, OneFormVal 𝔤) →L[ℝ] Lp ℝ 2 P)
      (Λ₀ : C(Torus2, OneFormVal 𝔤) →L[ℝ] Lp ℝ 2 P) (C : ℝ) (U : Ω → TestDual ℝ), 0 ≤ C ∧
      (∀ ε, 0 < ε → ∀ φ : C(Torus2, OneFormVal 𝔤),
        ∃ g : cylindricalIntervalClosure (OneFormVal 𝔤),
          (g : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            cylindricalTimeWindow b (fun z => rhoEps ρ ε ((b : ℝ) - z.1) •
              ∫ x : Torus2, (q z.1 z.2 b x).adjoint (φ x)) ∧
          Λ ε φ = hW.cylindricalIntegration g) ∧
      (∀ φ : C(Torus2, OneFormVal 𝔤),
        ∀ hrow : MemLp (spatialTestedRow q b ⇑φ) 2 (volume : Measure (ℝ × Torus2)),
        ∃ j : cylindricalIntervalClosure (OneFormVal 𝔤),
          (j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) = hrow.toLp _ ∧
          Λ₀ φ = hW.cylindricalIntegration j) ∧
      (∀ ε, 0 < ε → ‖Λ ε - Λ₀‖ ≤ C * ε) ∧
      (∀ k, ∫⁻ ω, ‖(componentTestDual Λ₀ v (trigCos k) : Ω → ℝ) ω‖ₑ ^ 2 ∂P ≤
        ENNReal.ofReal ((‖Λ₀‖ * ‖v‖) ^ 2)) ∧
      (∀ k, ∫⁻ ω, ‖(componentTestDual Λ₀ v (trigSin k) : Ω → ℝ) ω‖ₑ ^ 2 ∂P ≤
        ENNReal.ofReal ((‖Λ₀‖ * ‖v‖) ^ 2)) ∧
      (∀ ω, IsDistribution (U ω)) ∧
      (∀ φ : testFunctions, Measurable fun ω => U ω φ) ∧
      (∀ᵐ ω ∂P, ∀ φ : testFunctions,
        HasSum (fourierSynthesisTerm (fun k => (componentTestDual Λ₀ v (trigCos k) : Ω → ℝ) ω)
          (fun k => (componentTestDual Λ₀ v (trigSin k) : Ω → ℝ) ω) φ) (U ω φ)) ∧
      ∀ φ : testFunctions, (fun ω => U ω φ) =ᵐ[P] (componentTestDual Λ₀ v φ : Ω → ℝ) := by
  obtain ⟨Λ, Λ₀, C, hC0, hΛ, hΛ₀, -, hrate⟩ :=
    hI.exists_testedCutoffCurvatureResponse_clm hκ hb hbT hq hρ hW
  have hK0 : 0 ≤ ‖Λ₀‖ * ‖v‖ := mul_nonneg Λ₀.opNorm_nonneg (norm_nonneg v)
  have hK := norm_componentTestDual_le Λ₀ v
  obtain ⟨U, hUd, hUm, hUsum, hUae⟩ :=
    exists_random_testDual_ae_eq_of_norm_le_cNorm_zero (componentTestDual Λ₀ v) hK0 hK
  exact ⟨Λ, Λ₀, C, U, hC0, hΛ, hΛ₀, hrate,
    fun k => lintegral_enorm_sq_apply_le hK0 hK (cNorm_trigCos_zero_le_one k),
    fun k => lintegral_enorm_sq_apply_le hK0 hK (cNorm_trigSin_zero_le_one k),
    hUd, hUm, hUsum, hUae⟩

end CurvatureResponse

end YangMillsGlobal

end

/-!
## Vector-valued tested curvature response

Internal support for #106/#107.

* `IsDistribution.smulRight`, `isDistribution_finsetSum`: finite-order distributions are stable
  under `φ ↦ u φ • v` and finite sums.
* `fourierSynthesisTerm_sum_smul`: Fourier synthesis of basis-expanded coordinates is the
  basis expansion of the component syntheses.
* `exists_random_testDual_of_orthonormalBasis_components`: `L²(μ)`-valued test duals `L i`,
  each bounded by the `C⁰` norm, assemble along an orthonormal basis `e` into one random
  `E`-valued distribution `U` with measurable evaluations, one almost-sure Fourier
  representation for every test, and `⟪e i, U · φ⟫` a version of `L i φ`.
* `IsInitialClassFlow.exists_random_testDual_testedCurvatureResponse`: the same along
  `stdOrthonormalBasis ℝ (OneFormVal 𝔤)` for the components `φ ↦ Λ₀ (φ • e i)` of the single
  actual uncut tested curvature response `Λ₀` of `exists_testedCutoffCurvatureResponse_clm`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

section FiniteSums

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IsDistribution.smulRight {u : TestDual ℝ} (hu : IsDistribution u) (v : E) :
    IsDistribution (u.smulRight v : TestDual E) := by
  obtain ⟨k, C, hC⟩ := hu
  refine ⟨k, C * ‖v‖, fun φ => ?_⟩
  rw [LinearMap.smulRight_apply, norm_smul, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hC φ) (norm_nonneg v)

theorem isDistribution_finsetSum {ι : Type*} (s : Finset ι) {u : ι → TestDual E}
    (hu : ∀ i ∈ s, IsDistribution (u i)) : IsDistribution (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨0, 0, fun φ => by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hu a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))

theorem fourierSynthesisTerm_sum_smul {ι : Type*} [Fintype ι] (ξc ξs : ι → (Fin 2 → ℤ) → ℝ)
    (v : ι → E) (φ : testFunctions) (k : Fin 2 → ℤ) :
    fourierSynthesisTerm (fun k => ∑ i, ξc i k • v i) (fun k => ∑ i, ξs i k • v i) φ k =
      ∑ i, fourierSynthesisTerm (ξc i) (ξs i) φ k • v i := by
  simp only [fourierSynthesisTerm, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_eq_mul]
  module

end FiniteSums

section Assembly

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Internal: `L²(μ)`-valued test duals `L i`, each bounded by a multiple of the `C⁰` norm,
assembled along an orthonormal basis `e`. The result is a random `E`-valued distribution `U`
with measurable evaluations, on one almost-sure event the basis-expanded Fourier series sums
to `U ω φ` for every test `φ`, and for every `φ` and `i`, `⟪e i, U · φ⟫` is a version of
`L i φ`. -/
theorem exists_random_testDual_of_orthonormalBasis_components {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : OrthonormalBasis ι ℝ E) (L : ι → TestDual (Lp ℝ 2 μ)) {K : ι → ℝ}
    (hK0 : ∀ i, 0 ≤ K i) (hK : ∀ i (φ : testFunctions), ‖L i φ‖ ≤ K i * cNorm 0 φ) :
    ∃ U : Ω → TestDual E, (∀ ω, IsDistribution (U ω)) ∧
      (∀ φ : testFunctions, Measurable fun ω => U ω φ) ∧
      (∀ᵐ ω ∂μ, ∀ φ : testFunctions,
        HasSum (fourierSynthesisTerm (fun k => ∑ i, (L i (trigCos k) : Ω → ℝ) ω • e i)
          (fun k => ∑ i, (L i (trigSin k) : Ω → ℝ) ω • e i) φ) (U ω φ)) ∧
      (∀ (φ : testFunctions) (i : ι),
        (fun ω => inner ℝ (e i) (U ω φ)) =ᵐ[μ] (L i φ : Ω → ℝ)) ∧
      ∀ φ : testFunctions,
        (fun ω => U ω φ) =ᵐ[μ] fun ω => ∑ i, (L i φ : Ω → ℝ) ω • e i := by
  classical
  choose u hud hum husum huae using fun i =>
    exists_random_testDual_ae_eq_of_norm_le_cNorm_zero (L i) (hK0 i) (hK i)
  obtain ⟨U, hUd, hU⟩ : ∃ U : Ω → TestDual E, (∀ ω, IsDistribution (U ω)) ∧
      ∀ ω (φ : testFunctions), U ω φ = ∑ i, u i ω φ • e i :=
    ⟨fun ω => ∑ i, (u i ω).smulRight (e i),
      fun ω => isDistribution_finsetSum Finset.univ fun i _ => (hud i ω).smulRight (e i),
      fun ω φ => by simp []⟩
  have hF : Continuous fun c : ι → ℝ => ∑ i, c i • e i :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  refine ⟨U, hUd, fun φ => ?_, ?_, fun φ i => ?_, fun φ => ?_⟩
  · -- a continuous function of the measurable component vector
    have h : (fun ω => U ω φ) = (fun c : ι → ℝ => ∑ i, c i • e i) ∘ fun ω i => u i ω φ :=
      funext fun ω => hU ω φ
    rw [h]
    exact hF.measurable.comp (Measurable.of_eval fun i => hum i φ)
  · -- one almost-sure event for all components (finitely many)
    filter_upwards [ae_all_iff.2 husum] with ω hω φ
    have he : fourierSynthesisTerm (fun k => ∑ i, (L i (trigCos k) : Ω → ℝ) ω • e i)
        (fun k => ∑ i, (L i (trigSin k) : Ω → ℝ) ω • e i) φ =
        fun k => ∑ i, fourierSynthesisTerm (fun j => (L i (trigCos j) : Ω → ℝ) ω)
          (fun j => (L i (trigSin j) : Ω → ℝ) ω) φ k • e i :=
      funext fun k => fourierSynthesisTerm_sum_smul
        (fun i k => (L i (trigCos k) : Ω → ℝ) ω) (fun i k => (L i (trigSin k) : Ω → ℝ) ω) e φ k
    rw [hU, he]
    exact hasSum_sum fun i _ => (hω i φ).smul_const (e i)
  · filter_upwards [huae i φ] with ω hω
    rw [hU, e.orthonormal.inner_right_fintype]
    exact hω
  · filter_upwards [ae_all_iff.2 fun i => huae i φ] with ω hω
    rw [hU]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun r : ℝ => r • e i) (hω i)

end Assembly

section CurvatureResponse

variable {n : ℕ} {𝔤 V Ω : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)] [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}

/-- Internal: the single actual uncut tested curvature response `Λ₀` of
`exists_testedCutoffCurvatureResponse_clm` (operator-norm limit of the cutoff responses `Λ ε`)
gives a random `OneFormVal 𝔤`-valued distribution `U`. Every sample `U ω` is a distribution,
every evaluation `ω ↦ U ω φ` is Borel measurable, on one almost-sure event the Fourier series with
coordinates `∑ᵢ Λ₀ (cos_k • eᵢ) • eᵢ`, `∑ᵢ Λ₀ (sin_k • eᵢ) • eᵢ` sums to `U ω φ` for every test,
and for every `φ` the `eᵢ`-component of `U · φ` is a version of `Λ₀ (φ • eᵢ)`, where
`e = stdOrthonormalBasis ℝ (OneFormVal 𝔤)`. -/
theorem IsInitialClassFlow.exists_random_testDual_testedCurvatureResponse
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) {b : ℝ≥0} (hb : 0 < b) (hbT : (b : ℝ) ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hW : IsCylindricalWiener 𝓕 P W) :
    ∃ (Λ : ℝ → C(Torus2, OneFormVal 𝔤) →L[ℝ] Lp ℝ 2 P)
      (Λ₀ : C(Torus2, OneFormVal 𝔤) →L[ℝ] Lp ℝ 2 P) (C : ℝ)
      (U : Ω → TestDual (OneFormVal 𝔤)), 0 ≤ C ∧
      (∀ ε, 0 < ε → ∀ φ : C(Torus2, OneFormVal 𝔤),
        ∃ g : cylindricalIntervalClosure (OneFormVal 𝔤),
          (g : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            cylindricalTimeWindow b (fun z => rhoEps ρ ε ((b : ℝ) - z.1) •
              ∫ x : Torus2, (q z.1 z.2 b x).adjoint (φ x)) ∧
          Λ ε φ = hW.cylindricalIntegration g) ∧
      (∀ φ : C(Torus2, OneFormVal 𝔤),
        ∀ hrow : MemLp (spatialTestedRow q b ⇑φ) 2 (volume : Measure (ℝ × Torus2)),
        ∃ j : cylindricalIntervalClosure (OneFormVal 𝔤),
          (j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) = hrow.toLp _ ∧
          Λ₀ φ = hW.cylindricalIntegration j) ∧
      (∀ ε, ε ≤ 0 → Λ ε = Λ₀) ∧
      (∀ ε, 0 < ε → ‖Λ ε - Λ₀‖ ≤ C * ε) ∧
      (∀ ω, IsDistribution (U ω)) ∧
      (∀ φ : testFunctions, Measurable fun ω => U ω φ) ∧
      (∀ᵐ ω ∂P, ∀ φ : testFunctions,
        HasSum (fourierSynthesisTerm
          (fun k => ∑ i, (Λ₀ (testComponentEmbedding (stdOrthonormalBasis ℝ (OneFormVal 𝔤) i)
            (trigCos k)) : Ω → ℝ) ω • stdOrthonormalBasis ℝ (OneFormVal 𝔤) i)
          (fun k => ∑ i, (Λ₀ (testComponentEmbedding (stdOrthonormalBasis ℝ (OneFormVal 𝔤) i)
            (trigSin k)) : Ω → ℝ) ω • stdOrthonormalBasis ℝ (OneFormVal 𝔤) i) φ) (U ω φ)) ∧
      (∀ (φ : testFunctions) (i : Fin (Module.finrank ℝ (OneFormVal 𝔤))),
        (fun ω => inner ℝ (stdOrthonormalBasis ℝ (OneFormVal 𝔤) i) (U ω φ)) =ᵐ[P]
          (Λ₀ (testComponentEmbedding (stdOrthonormalBasis ℝ (OneFormVal 𝔤) i) φ) : Ω → ℝ)) ∧
      ∀ φ : testFunctions, (fun ω => U ω φ) =ᵐ[P] fun ω =>
        ∑ i, (Λ₀ (testComponentEmbedding (stdOrthonormalBasis ℝ (OneFormVal 𝔤) i) φ) :
          Ω → ℝ) ω • stdOrthonormalBasis ℝ (OneFormVal 𝔤) i := by
  obtain ⟨Λ, Λ₀, C, hC0, hΛ, hΛ₀, hΛneg, hrate⟩ :=
    hI.exists_testedCutoffCurvatureResponse_clm hκ hb hbT hq hρ hW
  obtain ⟨U, hUd, hUm, hUsum, hUinner, hUvec⟩ :=
    exists_random_testDual_of_orthonormalBasis_components (μ := P)
      (stdOrthonormalBasis ℝ (OneFormVal 𝔤))
      (fun i => componentTestDual Λ₀ (stdOrthonormalBasis ℝ (OneFormVal 𝔤) i))
      (K := fun i => ‖Λ₀‖ * ‖stdOrthonormalBasis ℝ (OneFormVal 𝔤) i‖)
      (fun i => mul_nonneg Λ₀.opNorm_nonneg (norm_nonneg _))
      (fun i => norm_componentTestDual_le Λ₀ _)
  exact ⟨Λ, Λ₀, C, U, hC0, hΛ, hΛ₀, hΛneg, hrate, hUd, hUm, hUsum, hUinner, hUvec⟩

end CurvatureResponse

end YangMillsGlobal

end
