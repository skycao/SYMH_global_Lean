module

public import YangMillsGlobal.Stochastic.TestedFieldIdentification
public import YangMillsGlobal.Stochastic.CylindricalKernelLollipopRows
public import YangMillsGlobal.Stochastic.LinearObjectNegHolderSummation
public import YangMillsGlobal.Heat.CurvaturePropagationKernelPairing
public import YangMillsGlobal.Heat.RoughPropagation
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import YangMillsGlobal.Stochastic.CylindricalTimeLocalization
public import YangMillsGlobal.Stochastic.CylindricalKernelCovariance
public import YangMillsGlobal.Stochastic.CylindricalKernelDyadicSmoothing

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Maps.OpenQuotient
import YangMillsGlobal.Stochastic.CylindricalCutoffResponse
import YangMillsGlobal.Stochastic.CylindricalKernelGaussianBounds
import YangMillsGlobal.Stochastic.CylindricalKernelMeasurability
import YangMillsGlobal.Stochastic.CylindricalTimeIntegralVersion
import YangMillsGlobal.Stochastic.DerivativeDuhamelClosedRows
import YangMillsGlobal.YMFlow.TorusCalculus
import YangMillsGlobal.Heat.CovariantLpContraction
import YangMillsGlobal.Heat.CurvatureKernelBounds
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.KernelRowBounds
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.Stochastic.RefinedExpectations
import YangMillsGlobal.Stochastic.RefinedFluctuations
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.Stochastic.CylindricalKernelInitialRegulator
import YangMillsGlobal.Stochastic.CylindricalPathIntegral
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel

/-!
# Propagation of the lollipop distribution from its initial time

At a fixed terminal point, pairing the random initial distribution with the
propagation kernel recovers the cylindrical response on the original noise window.

The last section tests the fixed-time lag band of the actual curvature kernel against a
continuous field on the same Wiener process. It gives moment bounds for differences of tests
on one jointly measurable version, and bounds the flat heat smoothing moment by
`√(p+2) · G · min(1, (N√r)⁻¹) · ‖v‖`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

section Deterministic

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Summing the component embeddings of the matrix entries `⟪e_j, K(·) e_i⟫` over `i`
gives the adjoint row `z ↦ K(z)† e_j`. -/
theorem coe_sum_testComponentEmbedding_kernelEntry (K : Torus2 → Y →L[ℝ] Y)
    (φ : Fin (Module.finrank ℝ Y) → Fin (Module.finrank ℝ Y) → testFunctions)
    (hφ : ∀ i j, (φ i j : Torus2 → ℝ) =
      fun y => inner ℝ (stdOrthonormalBasis ℝ Y j) (K y (stdOrthonormalBasis ℝ Y i)))
    (j : Fin (Module.finrank ℝ Y)) :
    ⇑(∑ i, testComponentEmbedding (stdOrthonormalBasis ℝ Y i) (φ i j)) =
      fun z => (K z).adjoint (stdOrthonormalBasis ℝ Y j) := by
  funext z
  rw [ContinuousMap.coe_sum, Finset.sum_apply]
  conv_rhs => rw [← (stdOrthonormalBasis ℝ Y).sum_repr' ((K z).adjoint (stdOrthonormalBasis ℝ Y j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [testComponentEmbedding_apply, hφ]
  have hInner : inner ℝ (stdOrthonormalBasis ℝ Y j) (K z (stdOrthonormalBasis ℝ Y i)) =
      inner ℝ (stdOrthonormalBasis ℝ Y i) ((K z).adjoint (stdOrthonormalBasis ℝ Y j)) :=
    (ContinuousLinearMap.adjoint_inner_left (K z) (stdOrthonormalBasis ℝ Y i)
      (stdOrthonormalBasis ℝ Y j)).symm.trans (real_inner_comm _ _)
  exact congrArg (fun c : ℝ => c • (stdOrthonormalBasis ℝ Y) i) hInner

end Deterministic

section TestedCutoff

variable {Ω Y ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype ι]

/-- Operator-norm convergence of the tested responses gives convergence in measure
of their vector evaluations on each test. This uses the same finite family of component
representatives as the synthesized random distribution. -/
theorem tendstoInMeasure_tested_dyadicCutoff_of_opNorm_le
    (e : ι → Y) (φ : testFunctions)
    {Λ : ℝ → C(Torus2, Y) →L[ℝ] Lp ℝ 2 P} {Λ₀ : C(Torus2, Y) →L[ℝ] Lp ℝ 2 P}
    {C : ℝ} (hRate : ∀ ε, 0 < ε → ‖Λ ε - Λ₀‖ ≤ C * ε)
    {F : ℕ → Ω → TestDual Y} {u : Ω → TestDual Y}
    (hF : ∀ k, (fun ω => F k ω φ) =ᵐ[P] fun ω =>
      ∑ i, (Λ ((1 / 2 : ℝ) ^ k) (testComponentEmbedding (e i) φ) : Ω → ℝ) ω • e i)
    (hu : (fun ω => u ω φ) =ᵐ[P] fun ω =>
      ∑ i, (Λ₀ (testComponentEmbedding (e i) φ) : Ω → ℝ) ω • e i) :
    (∀ k, AEStronglyMeasurable (fun ω => F k ω φ) P) ∧
      TendstoInMeasure P (fun k ω => F k ω φ) atTop (fun ω => u ω φ) := by
  let L (i : ι) : ℝ →L[ℝ] Y := ContinuousLinearMap.toSpanSingleton ℝ (e i)
  let lift (i : ι) : Lp ℝ 2 P →L[ℝ] Lp Y 2 P := (L i).compLpL 2 P
  let f (A : C(Torus2, Y) →L[ℝ] Lp ℝ 2 P) : Lp Y 2 P :=
    ∑ i, lift i (A (testComponentEmbedding (e i) φ))
  have hRep (A : C(Torus2, Y) →L[ℝ] Lp ℝ 2 P) :
      (f A : Ω → Y) =ᵐ[P] fun ω =>
        ∑ i, (A (testComponentEmbedding (e i) φ) : Ω → ℝ) ω • e i := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun i => lift i (A (testComponentEmbedding (e i) φ))),
      ae_all_iff.2 fun i => (L i).coeFn_compLpL (A (testComponentEmbedding (e i) φ))]
      with ω hsum hcomp
    exact hsum.trans (Finset.sum_congr rfl fun i _ => hcomp i)
  have hΛ : Tendsto (fun k : ℕ => Λ ((1 / 2 : ℝ) ^ k)) atTop (𝓝 Λ₀) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hScalar := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul C
    rw [mul_zero] at hScalar
    exact squeeze_zero (fun _ => norm_nonneg _) (fun k => hRate _ (by positivity)) hScalar
  have hCont : Continuous f := continuous_finsetSum Finset.univ fun i _ =>
    (lift i).continuous.comp
      (ContinuousLinearMap.apply ℝ (Lp ℝ 2 P) (testComponentEmbedding (e i) φ)).continuous
  have hEval (k : ℕ) := (hRep (Λ ((1 / 2 : ℝ) ^ k))).trans (hF k).symm
  refine ⟨fun k => (Lp.aestronglyMeasurable _).congr (hEval k), ?_⟩
  exact TendstoInMeasure.congr hEval ((hRep Λ₀).trans hu.symm)
    (tendstoInMeasure_of_tendsto_Lp ((hCont.tendsto Λ₀).comp hΛ))

/-- The tested dyadic cutoffs identify an almost sure uniform negative Hölder
limit at a fixed base time and transfer little Hölder membership to the tested field. -/
theorem ae_eq_and_mem_negHolderSpace_of_uniformLimit_of_tested_dyadicCutoff
    [CompleteSpace Y] [IsFiniteMeasure P]
    (e : ι → Y) {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2) {I : Set ℝ} {t : ℝ} (ht : t ∈ I)
    {Λ : ℝ → C(Torus2, Y) →L[ℝ] Lp ℝ 2 P} {Λ₀ : C(Torus2, Y) →L[ℝ] Lp ℝ 2 P}
    {C : ℝ} (hRate : ∀ ε, 0 < ε → ‖Λ ε - Λ₀‖ ≤ C * ε)
    {F : ℕ → Ω → ℝ → TestDual Y} {u : Ω → ℝ → TestDual Y} {ψ : Ω → TestDual Y}
    (hF : ∀ᵐ ω ∂P, ∀ k, F k ω t ∈ negHolderSpace (-κ))
    (hu : ∀ᵐ ω ∂P, IsDistribution (u ω t) ∧
      TendstoNegHolderUniformlyOn (-κ) I (fun k => F k ω) (u ω) atTop)
    (hψ : ∀ᵐ ω ∂P, IsDistribution (ψ ω))
    (hFCutoff : ∀ k φ, (fun ω => F k ω t φ) =ᵐ[P] fun ω =>
      ∑ i, (Λ ((1 / 2 : ℝ) ^ k) (testComponentEmbedding (e i) φ) : Ω → ℝ) ω • e i)
    (hψTested : ∀ φ, (fun ω => ψ ω φ) =ᵐ[P] fun ω =>
      ∑ i, (Λ₀ (testComponentEmbedding (e i) φ) : Ω → ℝ) ω • e i) :
    ∀ᵐ ω ∂P, u ω t = ψ ω ∧ ψ ω ∈ negHolderSpace (-κ) := by
  have tests (φ : testFunctions) :=
    tendstoInMeasure_tested_dyadicCutoff_of_opNorm_le e φ hRate
      (fun k => hFCutoff k φ) (hψTested φ)
  exact ae_eq_and_mem_negHolderSpace_of_uniformLimit_of_trig_tests_in_measure hκ hκ₂ ht
    hF hψ hu (fun k => (tests (trigCos k)).1) (fun k => (tests (trigSin k)).1)
    (fun k => (tests (trigCos k)).2) (fun k => (tests (trigSin k)).2)

end TestedCutoff

section LagZeroPairing

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P]

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- An actual continuous cutoff response with the lower-time path limit has the
same test evaluations as the tested cutoff operator, on the original Wiener space. -/
theorem IsInitialClassFlow.ae_torusContinuousTestDual_cutoff_eq_tested
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B) (hκ : κ < 1)
    {b : ℝ≥0} (hb : 0 < b) (hbT : (b : ℝ) ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε)
    {W : Ω → ℝ → TestDual (OneFormVal 𝔤)} (hW : IsCylindricalWiener 𝓕 P W)
    {U : Ω → C(Torus2, OneFormVal 𝔤)}
    (hU : Measurable fun p : Torus2 × Ω => U p.2 p.1)
    (hPath : ∀ x, ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω)
      (fun s y => rhoEps ρ ε ((b : ℝ) - s) • q s y b x) r b) (𝓝[>] (0 : ℝ)) (𝓝 (U ω x)))
    {Λ : C(Torus2, OneFormVal 𝔤) →L[ℝ] Lp ℝ 2 P}
    (hΛ : ∀ v : C(Torus2, OneFormVal 𝔤), ∃ G : cylindricalIntervalClosure (OneFormVal 𝔤),
      (G : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalTimeWindow b (fun z => rhoEps ρ ε ((b : ℝ) - z.1) •
          ∫ x : Torus2, (q z.1 z.2 b x).adjoint (v x)) ∧ Λ v = hW.cylindricalIntegration G)
    (φ : testFunctions) :
    (fun ω => torusContinuousTestDual (U ω) φ) =ᵐ[P] fun ω =>
      ∑ i, (Λ (testComponentEmbedding (stdOrthonormalBasis ℝ (OneFormVal 𝔤) i) φ) : Ω → ℝ) ω •
        stdOrthonormalBasis ℝ (OneFormVal 𝔤) i := by
  let e := stdOrthonormalBasis ℝ (OneFormVal 𝔤)
  let v i : C(Torus2, OneFormVal 𝔤) := testComponentEmbedding (e i) φ
  have hComponent (i : Fin (Module.finrank ℝ (OneFormVal 𝔤))) :
      (fun ω => inner ℝ (e i) (torusContinuousTestDual (U ω) φ)) =ᵐ[P] (Λ (v i) : Ω → ℝ) := by
    obtain ⟨_, G, X, hX, _, hXlim, _, _, hTest, hG⟩ :=
      hI.exists_tested_cutoffCurvatureResponse_sameWiener hκ hb hbT hq hρ hε hW (v i)
    obtain ⟨G', hG', hΛ'⟩ := hΛ (v i)
    have hEq : G = G' := Subtype.ext (Lp.ext (hG.trans hG'.symm))
    rw [hEq, ← hΛ'] at hTest
    have hSections (x : Torus2) : ∀ᵐ ω ∂P, U ω x = X (x, ω) := by
      filter_upwards [hPath x, hXlim x] with ω hUω hXω
      exact tendsto_nhds_unique hUω hXω
    have hSpatial : ∀ᵐ ω ∂P, ∀ᵐ x ∂(volume : Measure Torus2), U ω x = X (x, ω) :=
      (Measure.ae_ae_comm (p := fun x ω => U ω x = X (x, ω))
        (measurableSet_eq_fun hU hX)).1 (ae_of_all _ hSections)
    filter_upwards [hSpatial, hTest] with ω hSpatialω hTestω
    have hInt : Integrable (fun x => (φ : Torus2 → ℝ) x • U ω x) :=
      ((continuous_testFunction φ).smul (U ω).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    change (innerSL ℝ (e i)) (∫ x, (φ : Torus2 → ℝ) x • U ω x) = _
    rw [← (innerSL ℝ (e i)).integral_comp_comm hInt, ← hTestω]
    refine integral_congr_ae (hSpatialω.mono fun x hx => ?_)
    change inner ℝ (e i) ((φ : Torus2 → ℝ) x • U ω x) =
      inner ℝ (testComponentEmbedding (e i) φ x) (X (x, ω))
    rw [hx, testComponentEmbedding_apply, real_inner_smul_left, real_inner_smul_right]
  filter_upwards [ae_all_iff.2 hComponent] with ω hω
  calc torusContinuousTestDual (U ω) φ
      = ∑ i, inner ℝ (e i) (torusContinuousTestDual (U ω) φ) • e i := (e.sum_repr' _).symm
    _ = _ := Finset.sum_congr rfl fun i _ => congrArg (fun c : ℝ => c • e i) (hω i)

/-- The rough initial class gives the actual `L¹_t L^∞_x` curvature norm as a
finite Bochner integral at time zero. -/
theorem IsInitialClassFlow.twoFormL1LinfNorm_eq_ofReal_integral_curvatureSup
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B) (hκ : κ < 1) :
    twoFormL1LinfNorm (fun r => curvature S (B r)) 0 T =
      ENNReal.ofReal (∫ r in (0 : ℝ)..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) := by
  obtain ⟨_, hInt, _⟩ := hI.exists_integral_curvatureSup_le hκ
  obtain ⟨C, hC⟩ := hI.2.1
  have hT := hI.1.1.le
  rw [twoFormL1LinfNorm_eq_Ioc, intervalIntegral.integral_of_le hT,
    ofReal_integral_eq_lintegral_ofReal hInt.1
      (ae_of_all _ fun _ => Real.iSup_nonneg fun _ => norm_nonneg _)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := T))]
    with r hr
  simp_rw [twoFormNorm_curvature_eq_norm S (B r)]
  have hPositive := Real.rpow_pos_of_pos hr.1 ((1 + κ) / 2)
  have hBound : BddAbove (range fun z : Torus2 => ‖curvature S (B r) z 0 1‖) := by
    refine ⟨C / r ^ ((1 + κ) / 2), ?_⟩
    rintro _ ⟨z, rfl⟩
    have hz := hC r hr z
    rw [twoFormNorm_curvature_eq_norm] at hz
    exact (le_div_iff₀ hPositive).2 ((mul_comm _ _).trans_le hz)
  exact le_antisymm
    (iSup_le fun z => ENNReal.ofReal_le_ofReal (le_ciSup hBound z))
    (ofReal_iSup_le_iSup_ofReal _)

/-- The unregularized curved-kernel rows on the original noise interval have
`L²` classes in the cylindrical interval closure on a rough initial background. -/
theorem IsInitialClassFlow.exists_cylindricalIntervalClosure_lollipop_base
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B) (hκ : κ < 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) {t τ : ℝ}
    (ht : 0 < t) (htτ : t < τ) (hτ : τ ≤ T) (hτ₂ : τ ≤ 2) (x : Torus2) :
    ∃ F : Fin (Module.finrank ℝ (OneFormVal 𝔤)) → cylindricalIntervalClosure (OneFormVal 𝔤),
      ∀ j, (F j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (fun s y => q s y τ x) j 0 t := by
  have hH : twoFormL1LinfNorm (fun r => curvature S (B r)) 0 T ≠ ⊤ := by
    rw [hI.twoFormL1LinfNorm_eq_ofReal_integral_curvatureSup hκ]
    exact ENNReal.ofReal_ne_top
  choose F hF using fun j => exists_mem_cylindricalIntervalClosure_row_curv_bracket
    S hI.1.2.1 hH hq le_rfl ht htτ hτ (by simpa only [sub_zero] using hτ₂) x j
  exact ⟨F, hF⟩

/-- Internal (TeX L11638–11640 at lag zero): testing the base slice `t` of the actual curved
kernel against `z ↦ (q t z τ x)† e_j` reproduces the row of the fixed terminal point `(τ,x)`
on `(0,t]`, up to the null time slice `{t} × 𝕋²`. -/
theorem spatialTestedRow_adjoint_terminalSlice_ae_eq_rowOn
    (S : YMHSetting n 𝔤 V) {T t τ : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (htτ : t < τ) (hτT : τ ≤ T)
    (x : Torus2) (j : Fin (Module.finrank ℝ (OneFormVal 𝔤))) :
    spatialTestedRow q t
        (fun z => (q t z τ x).adjoint (stdOrthonormalBasis ℝ (OneFormVal 𝔤) j))
      =ᵐ[volume] cylindricalKernelRowOn (fun s y => q s y τ x) j 0 t := by
  have hne : ∀ᵐ p ∂(volume : Measure (ℝ × Torus2)), p.1 ≠ t :=
    Measure.quasiMeasurePreserving_fst.ae ((volume : Measure ℝ).ae_ne t)
  filter_upwards [hne] with p hp
  by_cases hmem : p.1 ∈ Ioo (0 : ℝ) t
  · have hU : p ∈ Ioo (0 : ℝ) t ×ˢ (univ : Set Torus2) := ⟨hmem, mem_univ _⟩
    have hR : p ∈ (Prod.fst ⁻¹' Ioc (0 : ℝ) t : Set (ℝ × Torus2)) :=
      Ioo_subset_Ioc_self hmem
    rw [spatialTestedRow, indicator_of_mem hU, cylindricalKernelRowOn, indicator_of_mem hR,
      cylindricalKernelRow_eq_adjoint]
    exact (Proofs.isCovHeatKernelCurv_bracket_adjoint_comp_apply S hB hq hmem.1 hmem.2 htτ hτT
      p.2 x _).symm
  · have hU : p ∉ Ioo (0 : ℝ) t ×ˢ (univ : Set Torus2) := fun h => hmem h.1
    have hR : p ∉ (Prod.fst ⁻¹' Ioc (0 : ℝ) t : Set (ℝ × Torus2)) := fun h =>
      hmem ⟨h.1, lt_of_le_of_ne h.2 hp⟩
    rw [spatialTestedRow, indicator_of_notMem hU, cylindricalKernelRowOn, indicator_of_notMem hR]

/-- Internal (stochastic pairing; `Λ₀`, `Ψ` abstract with the exact shape returned by
`IsInitialClassFlow.exists_random_testDual_testedCurvatureResponse`). For a kernel `K` smooth
on the lift and closure elements `F j` whose classes are the tested rows of the adjoint
rows `K(·)† e_j`, a.s. `pairKernel (Ψ ω) K = Σ_j I(F j)(ω) e_j`. -/
theorem IsCylindricalWiener.ae_pairKernel_eq_sum_cylindricalIntegration_of_tested
    {W : Ω → ℝ → TestDual (OneFormVal 𝔤)} (hW : IsCylindricalWiener 𝓕 P W)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤} {b : ℝ}
    {K : Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤} (hK : ContDiff ℝ (⊤ : ℕ∞) (K ∘ torusProj))
    {Λ₀ : C(Torus2, OneFormVal 𝔤) →L[ℝ] Lp ℝ 2 P}
    (hΛ₀ : ∀ φ : C(Torus2, OneFormVal 𝔤),
      ∀ hrow : MemLp (spatialTestedRow q b ⇑φ) 2 (volume : Measure (ℝ × Torus2)),
      ∃ j : cylindricalIntervalClosure (OneFormVal 𝔤),
        (j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) = hrow.toLp _ ∧
        Λ₀ φ = hW.cylindricalIntegration j)
    {Ψ : Ω → TestDual (OneFormVal 𝔤)}
    (hΨ : ∀ (φ : testFunctions) (i : Fin (Module.finrank ℝ (OneFormVal 𝔤))),
      (fun ω => inner ℝ (stdOrthonormalBasis ℝ (OneFormVal 𝔤) i) (Ψ ω φ)) =ᵐ[P]
        (Λ₀ (testComponentEmbedding (stdOrthonormalBasis ℝ (OneFormVal 𝔤) i) φ) : Ω → ℝ))
    (F : Fin (Module.finrank ℝ (OneFormVal 𝔤)) → cylindricalIntervalClosure (OneFormVal 𝔤))
    (hF : ∀ j, (F j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      spatialTestedRow q b
        (fun z => (K z).adjoint (stdOrthonormalBasis ℝ (OneFormVal 𝔤) j))) :
    ∀ᵐ ω ∂P, pairKernel (Ψ ω) K =
      ∑ j, (hW.cylindricalIntegration (F j) : Ω → ℝ) ω •
        stdOrthonormalBasis ℝ (OneFormVal 𝔤) j := by
  classical
  let e := stdOrthonormalBasis ℝ (OneFormVal 𝔤)
  let φ (i j : Fin (Module.finrank ℝ (OneFormVal 𝔤))) : testFunctions :=
    pairKernelMatrixTest K hK i j
  have hφ : ∀ i j, (φ i j : Torus2 → ℝ) = fun y => inner ℝ (e j) (K y (e i)) :=
    fun _ _ => rfl
  have hψ (j) := coe_sum_testComponentEmbedding_kernelEntry K φ hφ j
  have hcomp (j) : Λ₀ (∑ i, testComponentEmbedding (e i) (φ i j)) =
      hW.cylindricalIntegration (F j) := by
    have hrow : MemLp (spatialTestedRow q b ⇑(∑ i, testComponentEmbedding (e i) (φ i j))) 2
        (volume : Measure (ℝ × Torus2)) := by
      rw [hψ j]
      exact (Lp.memLp _).ae_eq (hF j)
    obtain ⟨J, hJ, hΛJ⟩ := hΛ₀ _ hrow
    rw [hΛJ]
    congr 1
    refine Subtype.ext (Lp.ext ?_)
    rw [hJ]
    refine hrow.coeFn_toLp.trans ?_
    rw [hψ j]
    exact (hF j).symm
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun j => hΨ (φ i j) i,
    ae_all_iff.2 fun j => Lp.coeFn_fun_finsetSum Finset.univ
      (fun i => Λ₀ (testComponentEmbedding (e i) (φ i j)))] with ω hΨω hsumω
  rw [pairKernel_eq_sum_matrixTests (Ψ ω) K hK, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  calc ∑ i, inner ℝ (Ψ ω (φ i j)) (e i)
      = ∑ i, (Λ₀ (testComponentEmbedding (e i) (φ i j)) : Ω → ℝ) ω :=
        Finset.sum_congr rfl fun i _ => (real_inner_comm _ _).trans (hΨω i j)
    _ = ((∑ i, Λ₀ (testComponentEmbedding (e i) (φ i j)) : Lp ℝ 2 P) : Ω → ℝ) ω :=
        (hsumω j).symm
    _ = _ := by rw [← map_sum, hcomp j]

/-- Internal (TeX L11616–11647 at base lag zero). With `Ψ` the random `TestDual` tested
by `Λ₀` at base time `t`, `v ω` its propagation along `B(t + ·)`, and `F j` the
closure elements of the actual rows on `(0,t]` at terminal point `(τ,x)`, a.s.
`v ω (τ − t) x = Σ_j I(F j)(ω) e_j`. -/
theorem IsCylindricalWiener.ae_isCovHeatPropagationCurv_lollipop_base_eq
    (S : YMHSetting n 𝔤 V) {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 P W)
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2)
    {t : ℝ≥0} {τ : ℝ} (ht : 0 < (t : ℝ)) (htτ : (t : ℝ) < τ) (hτ : τ ≤ T)
    {Λ₀ : C(Torus2, OneFormVal 𝔤) →L[ℝ] Lp ℝ 2 P}
    (hΛ₀ : ∀ φ : C(Torus2, OneFormVal 𝔤),
      ∀ hrow : MemLp (spatialTestedRow q t ⇑φ) 2 (volume : Measure (ℝ × Torus2)),
      ∃ j : cylindricalIntervalClosure (OneFormVal 𝔤),
        (j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) = hrow.toLp _ ∧
        Λ₀ φ = hW.cylindricalIntegration j)
    {Ψ : Ω → TestDual (OneFormVal 𝔤)}
    (hΨ : ∀ (φ : testFunctions) (i : Fin (Module.finrank ℝ (OneFormVal 𝔤))),
      (fun ω => inner ℝ (stdOrthonormalBasis ℝ (OneFormVal 𝔤) i) (Ψ ω φ)) =ᵐ[P]
        (Λ₀ (testComponentEmbedding (stdOrthonormalBasis ℝ (OneFormVal 𝔤) i) φ) : Ω → ℝ))
    (x : Torus2)
    (F : Fin (Module.finrank ℝ (OneFormVal 𝔤)) → cylindricalIntervalClosure (OneFormVal 𝔤))
    (hF : ∀ j, (F j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (fun s y => q s y τ x) j 0 t)
    {v : Ω → ℝ → Torus2 → OneFormVal 𝔤}
    (hv : ∀ᵐ ω ∂P, IsCovHeatPropagationCurv S S.bracket κ (T - t) (fun r => B (t + r))
      (Ψ ω) (v ω)) :
    ∀ᵐ ω ∂P, v ω (τ - t) x =
      ∑ j, (hW.cylindricalIntegration (F j) : Ω → ℝ) ω •
        stdOrthonormalBasis ℝ (OneFormVal 𝔤) j := by
  let b : ℝ := τ - t
  have hb : 0 < b := sub_pos.mpr htτ
  have hbT : b ≤ T - t := sub_le_sub_right hτ _
  have hTerminal : (t : ℝ) + b = τ := by dsimp only [b]; ring
  have hShift : IsYMFlowOn S (Icc 0 (T - t)) (fun r => B (t + r)) :=
    (hB.comp_const_add t).mono fun r hr =>
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hqShift := IsCovHeatKernelCurv.comp_const_add S S.bracket ht.le hq
  have hTested (j : Fin (Module.finrank ℝ (OneFormVal 𝔤))) :=
    (hF j).trans (spatialTestedRow_adjoint_terminalSlice_ae_eq_rowOn S hB hq htτ hτ x j).symm
  have hK : ContDiff ℝ (⊤ : ℕ∞) ((fun y => q t y τ x) ∘ torusProj) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    rw [← contDiffOn_univ]
    exact hq.1.comp (contDiff_const.prodMk (contDiff_id.prodMk
      (contDiff_const.prodMk contDiff_const))).contDiffOn
      (fun _ _ => ⟨ht, htτ, hτ⟩)
  have hSource (z : Torus2) :
      Tendsto (fun r : ℝ => q (t + r) z ((t : ℝ) + b) x) (𝓝[>] 0) (𝓝 (q t z τ x)) := by
    rw [hTerminal]
    obtain ⟨η, rfl⟩ := torusProj_surjective z
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    have hContinuous : ContinuousOn
        (fun r : ℝ => q (t + r) (torusProj η) τ (torusProj ξ)) (Icc 0 (b / 2)) :=
      hq.1.continuousOn.comp ((continuous_const.add continuous_id).prodMk
        (continuous_const (y := (η, τ, ξ)))).continuousOn fun r hr => by
          change 0 < (t : ℝ) + r ∧ (t : ℝ) + r < τ ∧ τ ≤ T
          have hrle : r ≤ (τ - (t : ℝ)) / 2 := hr.2
          exact ⟨add_pos_of_pos_of_nonneg ht hr.1, by linarith, hτ⟩
    have hnhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 (b / 2)] 0 := by
      rw [← nhdsWithin_Ioc_eq_nhdsGT (half_pos hb)]
      exact nhdsWithin_mono _ Ioc_subset_Icc_self
    simpa only [add_zero] using
      (hContinuous 0 ⟨le_rfl, (half_pos hb).le⟩).tendsto.mono_left hnhds
  filter_upwards [hv,
    hW.ae_pairKernel_eq_sum_cylindricalIntegration_of_tested hK hΛ₀ hΨ F hTested]
    with ω hvω hpair
  exact (IsCovHeatPropagationCurv.apply_eq_pairKernel_sourceSlice hShift hqShift hκ hκ₂
    hvω hb hbT hSource).trans hpair

end LagZeroPairing

section LinearBandRows

private theorem integrable_of_continuous_torus2 {f : Torus2 → ℝ} (hf : Continuous f) :
    Integrable f :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The lag band of `χ(N² ·)`: `supp χ ⊆ [1/16,16]` forces `N⁻²/16 ≤ u ≤ 16 N⁻²`. -/
private theorem lagBand_bounds_of_ne_zero {χ : ℝ → ℝ}
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16) {N u : ℝ} (hN : 0 < N)
    (h : χ (N ^ 2 * u) ≠ 0) :
    (N ^ 2)⁻¹ / 16 ≤ u ∧ u ≤ 16 * (N ^ 2)⁻¹ := by
  have hu := hSupp h
  have hN2 : 0 < N ^ 2 := pow_pos hN 2
  have hinv : 0 ≤ (N ^ 2)⁻¹ := inv_nonneg.2 hN2.le
  have key : u = N ^ 2 * u * (N ^ 2)⁻¹ := by
    rw [mul_comm (N ^ 2) u, mul_inv_cancel_right₀ hN2.ne']
  constructor
  · calc (N ^ 2)⁻¹ / 16 = 1 / 16 * (N ^ 2)⁻¹ := by ring
      _ ≤ N ^ 2 * u * (N ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hu.1 hinv
      _ = u := key.symm
  · calc u = N ^ 2 * u * (N ^ 2)⁻¹ := key
      _ ≤ 16 * (N ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hu.2 hinv

/-- Slice bounds supported in a time interval `[lo, hi]` integrate to the interval length. -/
private theorem lintegral_enorm_sq_le_of_slices {Y : Type*} [NormedAddCommGroup Y]
    (R : ℝ × Torus2 → Y) {lo hi : ℝ} {c : ℝ≥0∞}
    (h : ∀ s, (∫⁻ y, ‖R (s, y)‖ₑ ^ (2 : ℕ)) ≤ (Icc lo hi).indicator (fun _ => c) s) :
    (∫⁻ z, ‖R z‖ₑ ^ (2 : ℕ)) ≤ ENNReal.ofReal (hi - lo) * c := by
  rw [Measure.volume_eq_prod]
  refine (lintegral_prod_le (fun z : ℝ × Torus2 => ‖R z‖ₑ ^ (2 : ℕ))).trans ?_
  refine (lintegral_mono h).trans ?_
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, mul_comm]

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (`L²` slice). For `0 < s < b ≤ T` the spatially tested lag-localized slice has
squared `L²` mass `≤ w(b−s)² · exp(4‖[·,·]‖ ∫_s^b sup|F₀₁|) · ‖φ‖₂²`, by
`integral_sum_sq_integral_inner_isCovHeatKernelCurv_le`. -/
private theorem lintegral_enorm_sq_testedLagBandSlice_le_L2 (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) {b s : ℝ} (hs : 0 < s) (hsb : s < b)
    (hbT : b ≤ T) (ρ χ : ℝ → ℝ) (ε N : ℝ) (φ : C(Torus2, OneFormVal 𝔤)) :
    (∫⁻ y, ‖∫ x : Torus2,
        (lagLocalizedCovariantHeatKernel q ρ χ ε N b x s y).adjoint (φ x)‖ₑ ^ (2 : ℕ)) ≤
      ENNReal.ofReal ((rhoEps ρ ε (b - s) * χ (N ^ 2 * (b - s))) ^ 2 *
        (Real.exp (4 * ‖S.bracket.toContinuousBilinearMap‖ *
          ∫ r in s..b, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) * ∫ x, ‖φ x‖ ^ 2)) := by
  let e := stdOrthonormalBasis ℝ (OneFormVal 𝔤)
  let w : ℝ := rhoEps ρ ε (b - s) * χ (N ^ 2 * (b - s))
  have hφ : MemLp (⇑φ) 2 (volume : Measure Torus2) :=
    (memLp_two_iff_integrable_sq_norm φ.continuous.aestronglyMeasurable).2
      (integrable_of_continuous_torus2 (φ.continuous.norm.pow 2))
  obtain ⟨hInt, hle⟩ := integral_sum_sq_integral_inner_isCovHeatKernelCurv_le S hB hq hs hsb
    hbT hφ e
  have hid (y : Torus2) :
      ‖∫ x : Torus2, (lagLocalizedCovariantHeatKernel q ρ χ ε N b x s y).adjoint (φ x)‖ ^ 2 =
        w ^ 2 * ∑ i, (∫ x, inner ℝ (φ x) (q s y b x (e i))) ^ 2 := by
    have hqc : Continuous fun x => q s y b x :=
      (Proofs.continuous_fundamentalSol_spatial_pair_lp
        (show IsFundamentalSolOn _ _ q from hq) hs hsb hbT).comp
        (continuous_const.prodMk continuous_id)
    have hLc : Continuous fun x => lagLocalizedCovariantHeatKernel q ρ χ ε N b x s y := by
      simp only [lagLocalizedCovariantHeatKernel]
      exact (continuous_const (y := rhoEps ρ ε (b - s) * χ (N ^ 2 * (b - s)))).smul hqc
    have hUi : Integrable fun x =>
        (lagLocalizedCovariantHeatKernel q ρ χ ε N b x s y).adjoint (φ x) :=
      ((ContinuousLinearMap.adjoint.isometry.continuous.comp hLc).clm_apply
        φ.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hinner (i : Fin (Module.finrank ℝ (OneFormVal 𝔤))) :
        inner ℝ (e i) (∫ x : Torus2,
            (lagLocalizedCovariantHeatKernel q ρ χ ε N b x s y).adjoint (φ x)) =
          w * ∫ x, inner ℝ (φ x) (q s y b x (e i)) := by
      rw [← integral_inner hUi, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change inner ℝ (e i) ((lagLocalizedCovariantHeatKernel q ρ χ ε N b x s y).adjoint (φ x)) =
        w * inner ℝ (φ x) (q s y b x (e i))
      rw [ContinuousLinearMap.adjoint_inner_right]
      simp only [lagLocalizedCovariantHeatKernel, ContinuousLinearMap.smul_apply,
        real_inner_smul_left]
      rw [real_inner_comm]
    rw [← e.sum_sq_inner_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hinner i, mul_pow]
  calc (∫⁻ y, ‖∫ x : Torus2,
        (lagLocalizedCovariantHeatKernel q ρ χ ε N b x s y).adjoint (φ x)‖ₑ ^ (2 : ℕ))
      = ∫⁻ y, ENNReal.ofReal
          (w ^ 2 * ∑ i, (∫ x, inner ℝ (φ x) (q s y b x (e i))) ^ 2) :=
        lintegral_congr fun y => by
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hid y]
    _ = ENNReal.ofReal (∫ y, w ^ 2 * ∑ i, (∫ x, inner ℝ (φ x) (q s y b x (e i))) ^ 2) :=
        (ofReal_integral_eq_lintegral_ofReal (hInt.const_mul _)
          (ae_of_all _ fun y => by positivity)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)

/-- Internal (TeX L11564–11572, `L²` half of `‖P_K X_N(t,x)‖_{L²(Ω)} ≲ min(1, K/N)`).
For the actual regulated curvature kernel localized at lag scale `N`, the time-space row
tested against `φ` has squared `L²` norm `≤ G² · 16 N⁻² · ‖φ‖₂²`, where
`G = lollipopRowGronwallFactor S B b`. -/
theorem lintegral_enorm_sq_testedLagBandRow_curv_bracket_le_L2
    (S : YMHSetting n 𝔤 V) {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hH : twoFormL1LinfNorm (fun r => curvature S (B r)) 0 T ≠ ⊤)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) {b : ℝ≥0} (hbT : (b : ℝ) ≤ T)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16) (ε : ℝ) {N : ℝ} (hN : 0 < N)
    (φ : C(Torus2, OneFormVal 𝔤)) :
    (∫⁻ z, ‖cylindricalTimeWindow b (fun z => ∫ x : Torus2,
        (lagLocalizedCovariantHeatKernel q ρ χ ε N b x z.1 z.2).adjoint (φ x)) z‖ₑ ^ (2 : ℕ)) ≤
      ENNReal.ofReal (lollipopRowGronwallFactor S B b ^ 2 * (16 * (N ^ 2)⁻¹) *
        ∫ x, ‖φ x‖ ^ 2) := by
  set M : ℝ := lollipopRowGronwallFactor S B b with hM
  have hInt : IntervalIntegrable (fun r => ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖)
      volume 0 b :=
    intervalIntegrable_iSup_curvature01_of_twoFormL1LinfNorm_ne_top S b.coe_nonneg hbT
      (hB.mono fun u hu => ⟨hu.1, hu.2.trans hbT⟩) (fun _ _ => rfl) hH
  have hN2 : 0 < N ^ 2 := pow_pos hN 2
  have hΦ0 : 0 ≤ ∫ x, ‖φ x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hD0 : 0 ≤ M ^ 2 * ∫ x, ‖φ x‖ ^ 2 := mul_nonneg (sq_nonneg _) hΦ0
  have hsmall : 0 ≤ (N ^ 2)⁻¹ / 16 := by positivity
  set R : ℝ × Torus2 → OneFormVal 𝔤 := cylindricalTimeWindow b (fun z => ∫ x : Torus2,
    (lagLocalizedCovariantHeatKernel q ρ χ ε N b x z.1 z.2).adjoint (φ x)) with hR
  have hslice : ∀ s, (∫⁻ y, ‖R (s, y)‖ₑ ^ (2 : ℕ)) ≤
      (Icc ((b : ℝ) - 16 * (N ^ 2)⁻¹) (b - (N ^ 2)⁻¹ / 16)).indicator
        (fun _ => ENNReal.ofReal (M ^ 2 * ∫ x, ‖φ x‖ ^ 2)) s := by
    intro s
    by_cases hband : s ∈ Ioc (0 : ℝ) b ∧ χ (N ^ 2 * (b - s)) ≠ 0
    · obtain ⟨⟨hs, -⟩, hχs⟩ := hband
      obtain ⟨hlo, hhi⟩ := lagBand_bounds_of_ne_zero hSupp hN hχs
      have hpos : 0 < (N ^ 2)⁻¹ / 16 := by positivity
      have hsb : s < b := by linarith
      rw [indicator_of_mem (show s ∈ Icc ((b : ℝ) - 16 * (N ^ 2)⁻¹) (b - (N ^ 2)⁻¹ / 16) from
        ⟨by linarith, by linarith⟩)]
      have hEq : (∫⁻ y, ‖R (s, y)‖ₑ ^ (2 : ℕ)) = ∫⁻ y, ‖∫ x : Torus2,
          (lagLocalizedCovariantHeatKernel q ρ χ ε N b x s y).adjoint (φ x)‖ₑ ^ (2 : ℕ) :=
        lintegral_congr fun y => by
          rw [hR, cylindricalTimeWindow, indicator_of_mem (show (s, y) ∈
            (Prod.fst ⁻¹' Ioc (0 : ℝ) b : Set (ℝ × Torus2)) from ⟨hs, hsb.le⟩)]
      rw [hEq]
      refine (lintegral_enorm_sq_testedLagBandSlice_le_L2 S hB hq hs hsb hbT ρ χ ε N φ).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hr : 0 < (b : ℝ) - s := sub_pos.mpr hsb
      have hρs := rhoEps_mem_Icc_of_nonneg_lag hρ (ε := ε) hr.le
      have hχs' := hχ (N ^ 2 * (b - s)) (mul_nonneg hN2.le hr.le)
      have hw2 : (rhoEps ρ ε (b - s) * χ (N ^ 2 * (b - s))) ^ 2 ≤ 1 :=
        pow_le_one₀ (mul_nonneg hρs.1 hχs'.1) (mul_le_one₀ hρs.2 hχs'.1 hχs'.2)
      have hIs : (∫ r in s..(b : ℝ), ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ≤
          ∫ r in (0 : ℝ)..b, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖ :=
        intervalIntegral.integral_mono_interval hs.le hsb.le le_rfl
          (ae_restrict_of_forall_mem measurableSet_Ioc
            fun u _ => Real.iSup_nonneg fun z => norm_nonneg _) hInt
      have hK := mul_le_mul_of_nonneg_left hIs (norm_nonneg S.bracket.toContinuousBilinearMap)
      have hexp : Real.exp (4 * ‖S.bracket.toContinuousBilinearMap‖ *
          ∫ r in s..(b : ℝ), ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ≤ M ^ 2 := by
        rw [hM, lollipopRowGronwallFactor, sq, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      calc (rhoEps ρ ε (b - s) * χ (N ^ 2 * (b - s))) ^ 2 *
            (Real.exp (4 * ‖S.bracket.toContinuousBilinearMap‖ *
              ∫ r in s..(b : ℝ), ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) *
              ∫ x, ‖φ x‖ ^ 2)
          ≤ 1 * (M ^ 2 * ∫ x, ‖φ x‖ ^ 2) :=
            mul_le_mul hw2 (mul_le_mul_of_nonneg_right hexp hΦ0)
              (mul_nonneg (Real.exp_nonneg _) hΦ0) zero_le_one
        _ = M ^ 2 * ∫ x, ‖φ x‖ ^ 2 := one_mul _
    · have hzero : ∀ y, R (s, y) = 0 := by
        intro y
        rw [hR, cylindricalTimeWindow]
        by_cases hs : s ∈ Ioc (0 : ℝ) b
        · have hχs : χ (N ^ 2 * (b - s)) = 0 := by
            by_contra h
            exact hband ⟨hs, h⟩
          rw [indicator_of_mem (show (s, y) ∈ (Prod.fst ⁻¹' Ioc (0 : ℝ) b :
            Set (ℝ × Torus2)) from hs)]
          simp only [lagLocalizedCovariantHeatKernel, hχs, mul_zero, zero_smul, map_zero,
            ContinuousLinearMap.zero_apply, integral_zero]
        · exact indicator_of_notMem (show (s, y) ∉ (Prod.fst ⁻¹' Ioc (0 : ℝ) b :
            Set (ℝ × Torus2)) from hs) _
      simp only [hzero, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), lintegral_zero]
      exact zero_le
  refine (lintegral_enorm_sq_le_of_slices R hslice).trans ?_
  rw [← ENNReal.ofReal_mul (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlen : ((b : ℝ) - (N ^ 2)⁻¹ / 16) - (b - 16 * (N ^ 2)⁻¹) ≤ 16 * (N ^ 2)⁻¹ := by
    linarith
  calc ((b : ℝ) - (N ^ 2)⁻¹ / 16 - (b - 16 * (N ^ 2)⁻¹)) * (M ^ 2 * ∫ x, ‖φ x‖ ^ 2)
      ≤ 16 * (N ^ 2)⁻¹ * (M ^ 2 * ∫ x, ‖φ x‖ ^ 2) := mul_le_mul_of_nonneg_right hlen hD0
    _ = _ := by ring

/-- A real quadratic `A t² − 2 B t + C` that is nonnegative for every `t`, with `A ≥ 0`,
has `B² ≤ A C`. -/
private theorem sq_le_mul_of_forall_quadratic_nonneg {A B C : ℝ} (hA : 0 ≤ A)
    (h : ∀ t : ℝ, 0 ≤ A * (t * t) + (-2 * B) * t + C) : B ^ 2 ≤ A * C := by
  rcases hA.lt_or_eq with hA | hA
  · have hAA : A * A⁻¹ = 1 := mul_inv_cancel₀ hA.ne'
    have h1 := h (B * A⁻¹)
    have key : A * (A * (B * A⁻¹ * (B * A⁻¹)) + (-2 * B) * (B * A⁻¹) + C) =
        A * C - B ^ 2 := by
      linear_combination (B ^ 2 * (A * A⁻¹ - 1)) * hAA
    have h2 := mul_nonneg hA.le h1
    rw [key] at h2
    linarith
  · by_cases hB : B = 0
    · rw [hB, ← hA]
      simp
    · exfalso
      have hBB : B * B⁻¹ = 1 := mul_inv_cancel₀ hB
      have h1 := h ((C + 1) * B⁻¹ / 2)
      have key : A * ((C + 1) * B⁻¹ / 2 * ((C + 1) * B⁻¹ / 2)) +
          (-2 * B) * ((C + 1) * B⁻¹ / 2) + C = -1 := by
        rw [← hA]
        linear_combination (-(C + 1)) * hBB
      linarith

/-- Weighted Cauchy–Schwarz on the torus: `(∫ w u)² ≤ (∫ w)(∫ w u²)` for `w ≥ 0`. -/
private theorem sq_integral_mul_le_integral_mul_integral_mul_sq {w u : Torus2 → ℝ}
    (hw : Continuous w) (hu : Continuous u) (hw0 : ∀ x, 0 ≤ w x) :
    (∫ x, w x * u x) ^ 2 ≤ (∫ x, w x) * ∫ x, w x * u x ^ 2 := by
  have hquad (t : ℝ) : 0 ≤ (∫ x, w x) * (t * t) + (-2 * ∫ x, w x * u x) * t +
      ∫ x, w x * u x ^ 2 := by
    have hfun : (fun x => w x * (u x - t) ^ 2) =
        fun x => ((t * t) * w x + (-2 * t) * (w x * u x)) + w x * u x ^ 2 := by
      funext x
      ring
    have hEq : (∫ x, w x * (u x - t) ^ 2) =
        (∫ x, w x) * (t * t) + (-2 * ∫ x, w x * u x) * t + ∫ x, w x * u x ^ 2 := by
      have h1 : Integrable (fun x : Torus2 => t * t * w x) :=
        integrable_of_continuous_torus2 (continuous_const.mul hw)
      have h2 : Integrable (fun x : Torus2 => -2 * t * (w x * u x)) :=
        integrable_of_continuous_torus2 (continuous_const.mul (hw.mul hu))
      have h3 : Integrable (fun x : Torus2 => w x * u x ^ 2) :=
        integrable_of_continuous_torus2 (hw.mul (hu.pow 2))
      have h12 : Integrable (fun x : Torus2 => t * t * w x + -2 * t * (w x * u x)) :=
        h1.add h2
      rw [hfun, integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul]
      ring
    rw [← hEq]
    exact integral_nonneg fun x => mul_nonneg (hw0 x) (sq_nonneg _)
  exact sq_le_mul_of_forall_quadratic_nonneg (integral_nonneg hw0) hquad

private theorem continuous_integral_torus2_of_continuous {F : Torus2 → Torus2 → ℝ}
    (hF : Continuous (Function.uncurry F)) : Continuous fun y => ∫ x, F y x := by
  simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
    (μ := (volume : Measure Torus2)) (s := univ) hF isCompact_univ

/-- The `L¹` route for a heat-convolved slice: `∫_y (∫_x p_r(x−y) f(x))² ≤ ‖f‖₁² p_{2r}(0)`
(weighted Cauchy–Schwarz with weight `f`, then the square mass of the heat kernel). -/
private theorem integral_sq_heatConv_le_sq_integral_mul_diag {r : ℝ} (hr : 0 < r)
    {f : Torus2 → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) :
    (∫ y, (∫ x, torusHeatKernel r (x - y) * f x) ^ 2) ≤
      (∫ x, f x) ^ 2 * torusHeatKernel (2 * r) 0 := by
  have hp : Continuous fun z : Torus2 × Torus2 => torusHeatKernel r (z.2 - z.1) :=
    (continuous_torusHeatKernel hr).comp (continuous_snd.sub continuous_fst)
  have hconv : Continuous fun y => ∫ x, torusHeatKernel r (x - y) * f x :=
    continuous_integral_torus2_of_continuous (F := fun y x => torusHeatKernel r (x - y) * f x)
      (hp.mul (hf.comp continuous_snd))
  let G (y x : Torus2) := f x * torusHeatKernel r (x - y) ^ 2
  have hG : Continuous (Function.uncurry G) := (hf.comp continuous_snd).mul (hp.pow 2)
  have hGi : Integrable (Function.uncurry G) (volume.prod volume) :=
    hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hK : Continuous fun y => ∫ x, G y x := continuous_integral_torus2_of_continuous hG
  calc (∫ y, (∫ x, torusHeatKernel r (x - y) * f x) ^ 2)
      ≤ ∫ y, (∫ x, f x) * ∫ x, G y x := by
        refine integral_mono (integrable_of_continuous_torus2 (hconv.pow 2))
          (integrable_of_continuous_torus2 (hK.const_mul _)) fun y => ?_
        have hu : Continuous fun x : Torus2 => torusHeatKernel r (x - y) :=
          (continuous_torusHeatKernel hr).comp (continuous_id.sub continuous_const)
        have hc : (fun x => torusHeatKernel r (x - y) * f x) =
            fun x => f x * torusHeatKernel r (x - y) := funext fun _ => mul_comm _ _
        change (∫ x, torusHeatKernel r (x - y) * f x) ^ 2 ≤
          (∫ x, f x) * ∫ x, f x * torusHeatKernel r (x - y) ^ 2
        rw [hc]
        exact sq_integral_mul_le_integral_mul_integral_mul_sq hf hu hf0
    _ = (∫ x, f x) * ∫ x, ∫ y, G y x := by
        rw [integral_const_mul]
        congr 1
        exact integral_integral_swap hGi
    _ = (∫ x, f x) * ∫ x, f x * torusHeatKernel (2 * r) 0 := by
        congr 1
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [G]
        rw [integral_const_mul, Proofs.integral_torusHeatKernel_sub_sq hr x]
    _ = _ := by
        rw [integral_mul_const]
        ring

/-- A spatial slice dominated by `c g`, `g` continuous, has squared `L²` mass `≤ c² ∫ g²`. -/
private theorem lintegral_enorm_sq_le_of_norm_le_mul {Y : Type*} [NormedAddCommGroup Y]
    {G : Torus2 → Y} {g : Torus2 → ℝ} (hg : Continuous g) {c : ℝ}
    (h : ∀ y, ‖G y‖ ≤ c * g y) :
    (∫⁻ y, ‖G y‖ₑ ^ (2 : ℕ)) ≤ ENNReal.ofReal (c ^ 2 * ∫ y, g y ^ 2) := by
  have hgi : Integrable (fun y : Torus2 => c ^ 2 * g y ^ 2) :=
    integrable_of_continuous_torus2 (continuous_const.mul (hg.pow 2))
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal hgi
    (ae_of_all _ fun y => mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  refine lintegral_mono fun y => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (h y) 2)

/-- Internal (TeX L11564–11572, `L¹` half of `‖P_K X_N(t,x)‖_{L²(Ω)} ≲ min(1, K/N)`).
For the actual regulated curvature kernel localized at lag scale `N`, the time-space row
tested against `φ` has squared `L²` norm `≤ G² · 256 C · ‖φ‖₁²`, where
`G = lollipopRowGronwallFactor S B b` and `C` is the constant of the flat diagonal bound
`p(2u, 0) ≤ C/u` for `0 < u ≤ 2`. The inverse lag is cancelled by the lag band
`u ∈ [N⁻²/16, 16 N⁻²]` of `χ(N² u)`. -/
theorem exists_const_lintegral_enorm_sq_testedLagBandRow_curv_bracket_le_L1 :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
      (_hB : IsYMFlowOn S (Ioc 0 T) B)
      (_hH : twoFormL1LinfNorm (fun r => curvature S (B r)) 0 T ≠ ⊤)
      {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      (_hq : IsCovHeatKernelCurv S S.bracket T B q) {b : ℝ≥0} (_hbT : (b : ℝ) ≤ T)
      (_hb₂ : (b : ℝ) ≤ 2) {ρ χ : ℝ → ℝ} (_hρ : ρ ∈ mollifierClass)
      (_hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) (_hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
      (ε : ℝ) {N : ℝ} (_hN : 0 < N) (φ : C(Torus2, OneFormVal 𝔤)),
      (∫⁻ z, ‖cylindricalTimeWindow b (fun z => ∫ x : Torus2,
          (lagLocalizedCovariantHeatKernel q ρ χ ε N b x z.1 z.2).adjoint (φ x)) z‖ₑ ^ (2 : ℕ)) ≤
        ENNReal.ofReal (lollipopRowGronwallFactor S B b ^ 2 * (256 * C) *
          (∫ x, ‖φ x‖) ^ 2) := by
  obtain ⟨C, hC, hdiag⟩ := exists_torusHeatKernel_two_mul_zero_le_div_of_le_two
  refine ⟨C, hC, ?_⟩
  intro S T B hB hH q hq b hbT hb₂ ρ χ hρ hχ hSupp ε N hN φ
  set M : ℝ := lollipopRowGronwallFactor S B b with hM
  have hInt : IntervalIntegrable (fun r => ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖)
      volume 0 b :=
    intervalIntegrable_iSup_curvature01_of_twoFormL1LinfNorm_ne_top S b.coe_nonneg hbT
      (hB.mono fun u hu => ⟨hu.1, hu.2.trans hbT⟩) (fun _ _ => rfl) hH
  have hN2 : 0 < N ^ 2 := pow_pos hN 2
  have hNN : N ^ 2 * (N ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hN2.ne'
  have hf : Continuous fun x => ‖φ x‖ := φ.continuous.norm
  have hsmall : 0 ≤ (N ^ 2)⁻¹ / 16 := by positivity
  have hD0 : 0 ≤ M ^ 2 * (∫ x, ‖φ x‖) ^ 2 * (C * (16 * N ^ 2)) := by positivity
  set R : ℝ × Torus2 → OneFormVal 𝔤 := cylindricalTimeWindow b (fun z => ∫ x : Torus2,
    (lagLocalizedCovariantHeatKernel q ρ χ ε N b x z.1 z.2).adjoint (φ x)) with hR
  have hslice : ∀ s, (∫⁻ y, ‖R (s, y)‖ₑ ^ (2 : ℕ)) ≤
      (Icc ((b : ℝ) - 16 * (N ^ 2)⁻¹) (b - (N ^ 2)⁻¹ / 16)).indicator
        (fun _ => ENNReal.ofReal (M ^ 2 * (∫ x, ‖φ x‖) ^ 2 * (C * (16 * N ^ 2)))) s := by
    intro s
    by_cases hband : s ∈ Ioc (0 : ℝ) b ∧ χ (N ^ 2 * (b - s)) ≠ 0
    · obtain ⟨⟨hs, -⟩, hχs⟩ := hband
      obtain ⟨hlo, hhi⟩ := lagBand_bounds_of_ne_zero hSupp hN hχs
      have hpos : 0 < (N ^ 2)⁻¹ / 16 := by positivity
      have hsb : s < b := by linarith
      rw [indicator_of_mem (show s ∈ Icc ((b : ℝ) - 16 * (N ^ 2)⁻¹) (b - (N ^ 2)⁻¹ / 16) from
        ⟨by linarith, by linarith⟩)]
      have hr : 0 < (b : ℝ) - s := sub_pos.mpr hsb
      have hρs := rhoEps_mem_Icc_of_nonneg_lag hρ (ε := ε) hr.le
      have hχs' := hχ (N ^ 2 * (b - s)) (mul_nonneg hN2.le hr.le)
      have hw : |rhoEps ρ ε (b - s) * χ (N ^ 2 * (b - s))| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg hρs.1 hχs'.1)]
        exact mul_le_one₀ hρs.2 hχs'.1 hχs'.2
      have hIs : (∫ r in s..(b : ℝ), ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ≤
          ∫ r in (0 : ℝ)..b, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖ :=
        intervalIntegral.integral_mono_interval hs.le hsb.le le_rfl
          (ae_restrict_of_forall_mem measurableSet_Ioc
            fun u _ => Real.iSup_nonneg fun z => norm_nonneg _) hInt
      have hexp : Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
          ∫ r in s..(b : ℝ), ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ≤ M := by
        rw [hM, lollipopRowGronwallFactor]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hIs (by positivity))
      have hconv : Continuous fun y => ∫ x, torusHeatKernel ((b : ℝ) - s) (x - y) * ‖φ x‖ :=
        continuous_integral_torus2_of_continuous
          (F := fun y x => torusHeatKernel ((b : ℝ) - s) (x - y) * ‖φ x‖)
          (((continuous_torusHeatKernel hr).comp (continuous_snd.sub continuous_fst)).mul
            (hf.comp continuous_snd))
      have hptw : ∀ y, ‖R (s, y)‖ ≤
          M * ∫ x, torusHeatKernel ((b : ℝ) - s) (x - y) * ‖φ x‖ := by
        intro y
        have hcont : Continuous fun x => torusHeatKernel ((b : ℝ) - s) (x - y) * ‖φ x‖ :=
          ((continuous_torusHeatKernel hr).comp (continuous_id.sub continuous_const)).mul hf
        rw [hR, cylindricalTimeWindow, indicator_of_mem (show (s, y) ∈
          (Prod.fst ⁻¹' Ioc (0 : ℝ) b : Set (ℝ × Torus2)) from ⟨hs, hsb.le⟩)]
        change ‖∫ x : Torus2,
            (lagLocalizedCovariantHeatKernel q ρ χ ε N b x s y).adjoint (φ x)‖ ≤
          M * ∫ x, torusHeatKernel ((b : ℝ) - s) (x - y) * ‖φ x‖
        refine (norm_integral_le_integral_norm _).trans ?_
        rw [← integral_const_mul]
        refine integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _)
          (integrable_of_continuous_torus2 (hcont.const_mul _)) (ae_of_all _ fun x => ?_)
        have hq' := Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel S hB hq hs hsb
          hbT y x
        have hp0 := (torusHeatKernel_pos hr (x - y)).le
        change ‖(lagLocalizedCovariantHeatKernel q ρ χ ε N b x s y).adjoint (φ x)‖ ≤
          M * (torusHeatKernel ((b : ℝ) - s) (x - y) * ‖φ x‖)
        calc ‖(lagLocalizedCovariantHeatKernel q ρ χ ε N b x s y).adjoint (φ x)‖
            ≤ ‖(lagLocalizedCovariantHeatKernel q ρ χ ε N b x s y).adjoint‖ * ‖φ x‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = |rhoEps ρ ε (b - s) * χ (N ^ 2 * (b - s))| * ‖q s y b x‖ * ‖φ x‖ := by
              rw [ContinuousLinearMap.adjoint.norm_map]
              simp only [lagLocalizedCovariantHeatKernel]
              rw [norm_smul, Real.norm_eq_abs]
          _ ≤ 1 * (M * torusHeatKernel ((b : ℝ) - s) (x - y)) * ‖φ x‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hw (hq'.trans (mul_le_mul_of_nonneg_right hexp hp0))
                  (norm_nonneg _) zero_le_one) (norm_nonneg _)
          _ = M * (torusHeatKernel ((b : ℝ) - s) (x - y) * ‖φ x‖) := by ring
      refine (lintegral_enorm_sq_le_of_norm_le_mul hconv hptw).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have h1 := integral_sq_heatConv_le_sq_integral_mul_diag hr hf
        (fun x => norm_nonneg (φ x))
      have h2 := hdiag ((b : ℝ) - s) hr (by linarith)
      have hNu : 1 ≤ 16 * N ^ 2 * ((b : ℝ) - s) := by
        have h := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ 16 * N ^ 2)
        have hone : 16 * N ^ 2 * ((N ^ 2)⁻¹ / 16) = 1 := by
          linear_combination hNN
        linarith
      have h3 : C / ((b : ℝ) - s) ≤ C * (16 * N ^ 2) := by
        rw [div_le_iff₀ hr]
        calc C = C * 1 := (mul_one C).symm
          _ ≤ C * (16 * N ^ 2 * ((b : ℝ) - s)) := mul_le_mul_of_nonneg_left hNu hC.le
          _ = C * (16 * N ^ 2) * ((b : ℝ) - s) := by ring
      calc M ^ 2 * ∫ y, (∫ x, torusHeatKernel ((b : ℝ) - s) (x - y) * ‖φ x‖) ^ 2
          ≤ M ^ 2 * ((∫ x, ‖φ x‖) ^ 2 * torusHeatKernel (2 * ((b : ℝ) - s)) 0) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ ≤ M ^ 2 * ((∫ x, ‖φ x‖) ^ 2 * (C * (16 * N ^ 2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (h2.trans h3) (sq_nonneg _)) (sq_nonneg _)
        _ = M ^ 2 * (∫ x, ‖φ x‖) ^ 2 * (C * (16 * N ^ 2)) := by ring
    · have hzero : ∀ y, R (s, y) = 0 := by
        intro y
        rw [hR, cylindricalTimeWindow]
        by_cases hs : s ∈ Ioc (0 : ℝ) b
        · have hχs : χ (N ^ 2 * (b - s)) = 0 := by
            by_contra h
            exact hband ⟨hs, h⟩
          rw [indicator_of_mem (show (s, y) ∈ (Prod.fst ⁻¹' Ioc (0 : ℝ) b :
            Set (ℝ × Torus2)) from hs)]
          simp only [lagLocalizedCovariantHeatKernel, hχs, mul_zero, zero_smul, map_zero,
            ContinuousLinearMap.zero_apply, integral_zero]
        · exact indicator_of_notMem (show (s, y) ∉ (Prod.fst ⁻¹' Ioc (0 : ℝ) b :
            Set (ℝ × Torus2)) from hs) _
      simp only [hzero, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), lintegral_zero]
      exact zero_le
  refine (lintegral_enorm_sq_le_of_slices R hslice).trans ?_
  rw [← ENNReal.ofReal_mul (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlen : ((b : ℝ) - (N ^ 2)⁻¹ / 16) - (b - 16 * (N ^ 2)⁻¹) ≤ 16 * (N ^ 2)⁻¹ := by
    linarith
  calc ((b : ℝ) - (N ^ 2)⁻¹ / 16 - (b - 16 * (N ^ 2)⁻¹)) *
        (M ^ 2 * (∫ x, ‖φ x‖) ^ 2 * (C * (16 * N ^ 2)))
      ≤ 16 * (N ^ 2)⁻¹ * (M ^ 2 * (∫ x, ‖φ x‖) ^ 2 * (C * (16 * N ^ 2))) :=
        mul_le_mul_of_nonneg_right hlen hD0
    _ = M ^ 2 * (256 * C) * (∫ x, ‖φ x‖) ^ 2 := by
        linear_combination (256 * C * M ^ 2 * (∫ x, ‖φ x‖) ^ 2) * hNN

end LinearBandRows

section TestedLagBand

private theorem volume_lagBandWindow_ne_top (b : ℝ) :
    (volume : Measure (ℝ × Torus2)) (Prod.fst ⁻¹' Ioc (0 : ℝ) b) ≠ ∞ := by
  have he : (Prod.fst ⁻¹' Ioc (0 : ℝ) b : Set (ℝ × Torus2)) =
      Ioc (0 : ℝ) b ×ˢ (univ : Set Torus2) := by
    ext z
    simp
  rw [he, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A closure element represented by a time-space function has squared norm bounded by the
squared `L²` mass of the representative. -/
private theorem norm_sq_lagBandClosure_le_of_lintegral
    {G : cylindricalIntervalClosure (OneFormVal 𝔤)} {R : ℝ × Torus2 → OneFormVal 𝔤}
    (hG : (G : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume] R)
    {U : ℝ} (hU : 0 ≤ U) (hR : (∫⁻ z, ‖R z‖ₑ ^ (2 : ℕ)) ≤ ENNReal.ofReal U) :
    ‖G‖ ^ 2 ≤ U := by
  let μ : Measure (ℝ × Torus2) := volume
  let f : Lp (OneFormVal 𝔤) 2 μ := G
  have hRm : AEStronglyMeasurable R μ := (Lp.aestronglyMeasurable f).congr hG
  have hF₂ : ‖f‖ₑ ^ (2 : ℕ) = ∫⁻ z, ‖R z‖ₑ ^ (2 : ℕ) ∂μ := by
    rw [Lp.enorm_def, eLpNorm_congr_ae hG,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hRm,
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul_natCast,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one]
    exact lintegral_congr fun z => by exact_mod_cast ENNReal.rpow_natCast ‖R z‖ₑ 2
  have hbound : ‖f‖ₑ ^ (2 : ℕ) ≤ ENNReal.ofReal U := hF₂.trans_le hR
  apply (ENNReal.ofReal_le_ofReal_iff hU).1
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact hbound

/-- At a fixed source point, the actual lag-band row at terminal time `b` is continuous in the
terminal point `x`. At `s = b` the lag cutoff vanishes since `χ(0) = 0`. -/
private theorem continuous_lagBandRow_terminalPoint (S : YMHSetting n 𝔤 V) {T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) {b : ℝ} (hbT : b ≤ T)
    {χ : ℝ → ℝ} (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16) (ρ : ℝ → ℝ) (ε N : ℝ)
    (j : Fin (Module.finrank ℝ (OneFormVal 𝔤))) (z : ℝ × Torus2) :
    Continuous (fun x : Torus2 =>
      cylindricalKernelRowOn (lagLocalizedCovariantHeatKernel q ρ χ ε N b x) j 0 b z) := by
  by_cases hz : z.1 ∈ Ioc (0 : ℝ) b
  · simp only [cylindricalKernelRowOn, indicator_of_mem
      (show z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) b from hz), cylindricalKernelRow_eq_adjoint]
    by_cases h : z.1 < b
    · obtain ⟨η, hη⟩ := torusProj_surjective z.2
      let g (ξ : Fin 2 → ℝ) : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) := (z.1, η, b, ξ)
      have hg : Continuous g :=
        continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      have hLift : Continuous (fun ξ : Fin 2 → ℝ => q z.1 z.2 b (torusProj ξ)) := by
        rw [← hη]
        exact continuousOn_univ.1 (hq.1.continuousOn.comp hg.continuousOn
          (fun _ _ => ⟨hz.1, h, hbT⟩))
      have hRaw : Continuous (fun x : Torus2 => q z.1 z.2 b x) :=
        continuous_of_continuous_comp_torusProj hLift
      have hCont : Continuous (fun x : Torus2 =>
          lagLocalizedCovariantHeatKernel q ρ χ ε N b x z.1 z.2) := by
        simp only [lagLocalizedCovariantHeatKernel]
        exact (continuous_const (y := rhoEps ρ ε (b - z.1) * χ (N ^ 2 * (b - z.1)))).smul hRaw
      exact ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := OneFormVal 𝔤)
        (F := OneFormVal 𝔤)).continuous.comp hCont).clm_apply continuous_const
    · have he : z.1 = b := le_antisymm hz.2 (le_of_not_gt h)
      have hzero (x : Torus2) : lagLocalizedCovariantHeatKernel q ρ χ ε N b x z.1 z.2 = 0 :=
        lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem q hSupp ρ ε N b x z.1 z.2 (by
          rw [he, sub_self, mul_zero]
          exact fun h0 => (by norm_num : ¬ (1 / 16 : ℝ) ≤ 0) h0.1)
      exact (continuous_const (y := (0 : OneFormVal 𝔤))).congr fun x => by simp [hzero x]
  · simp only [cylindricalKernelRowOn, indicator_of_notMem
      (show z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) b from hz)]
    exact continuous_const

/-- The actual lag-band kernel is jointly continuous in the terminal point and the source point
on the window `(0, b]`. Near `s = b` the lag cutoff vanishes identically. -/
private theorem continuousOn_lagBand_joint (S : YMHSetting n 𝔤 V) {T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) {b : ℝ} (hbT : b ≤ T)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16) (ε : ℝ) {N : ℝ} (hN : 0 < N) :
    ContinuousOn (fun p : Torus2 × (ℝ × Torus2) =>
      lagLocalizedCovariantHeatKernel q ρ χ ε N b p.1 p.2.1 p.2.2)
      (Prod.snd ⁻¹' (Prod.fst ⁻¹' Ioc (0 : ℝ) b)) := by
  let X := Fin 2 → ℝ
  let π : X × (ℝ × X) → Torus2 × (ℝ × Torus2) :=
    Prod.map torusProj (Prod.map id torusProj)
  have hπ : IsOpenQuotientMap π :=
    torusProj_isOpenQuotientMap.prodMap (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap)
  let f (p : Torus2 × (ℝ × Torus2)) :=
    lagLocalizedCovariantHeatKernel q ρ χ ε N b p.1 p.2.1 p.2.2
  let δ := (N ^ 2)⁻¹ / 32
  have hn : 0 < N ^ 2 := pow_pos hN _
  have hδ : 0 < δ := div_pos (inv_pos.2 hn) (by norm_num)
  let Aset : Set (X × (ℝ × X)) := (Prod.fst ∘ Prod.snd) ⁻¹' Ioo (0 : ℝ) b
  let Cset : Set (X × (ℝ × X)) := (Prod.fst ∘ Prod.snd) ⁻¹' Ioi (b - δ)
  have hTime : Continuous (Prod.fst ∘ Prod.snd : X × (ℝ × X) → ℝ) :=
    continuous_fst.comp continuous_snd
  have hOpenA : IsOpen Aset := isOpen_Ioo.preimage hTime
  have hOpenC : IsOpen Cset := isOpen_Ioi.preimage hTime
  let g (p : X × (ℝ × X)) : ℝ × X × ℝ × X := (p.2.1, p.2.2, b, p.1)
  have hg : Continuous g := hTime.prodMk
    ((continuous_snd.comp continuous_snd).prodMk (continuous_const.prodMk continuous_fst))
  have hRaw := hq.1.continuousOn.comp (s := Aset) hg.continuousOn
    (fun _ hp => ⟨hp.1, hp.2, hbT⟩)
  have hLag : Continuous (fun p : X × (ℝ × X) => b - p.2.1) := continuous_const.sub hTime
  have hρc : Continuous (rhoEps ρ ε) :=
    hρ.1.continuous.comp (continuous_const.mul continuous_id)
  have hCoeff : Continuous (fun p : X × (ℝ × X) =>
      rhoEps ρ ε (b - p.2.1) * χ (N ^ 2 * (b - p.2.1))) :=
    (hρc.comp hLag).mul (hχsmooth.continuous.comp (continuous_const.mul hLag))
  have hA : ContinuousOn (f ∘ π) Aset :=
    (hCoeff.continuousOn.smul hRaw).congr fun _ _ => rfl
  have hC : ContinuousOn (f ∘ π) Cset := by
    refine (continuousOn_const (c := (0 : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤))).congr
      fun p hp => ?_
    have hpTime : b - δ < p.2.1 := hp
    have hd : N ^ 2 * δ = 1 / 32 := by
      dsimp only [δ]
      rw [← mul_div_assoc, mul_inv_cancel₀ hn.ne']
    have hs : b - p.2.1 < δ := by linarith
    have hsmall : N ^ 2 * (b - p.2.1) < 1 / 16 :=
      (mul_lt_mul_of_pos_left hs hn).trans (by rw [hd]; norm_num)
    exact lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem q hSupp ρ ε N b
      (torusProj p.1) p.2.1 (torusProj p.2.2) (fun h => (not_le_of_gt hsmall) h.1)
  let D : Set (Torus2 × (ℝ × Torus2)) := Prod.snd ⁻¹' (Prod.fst ⁻¹' Ioc (0 : ℝ) b)
  have hCover : π ⁻¹' D ⊆ Aset ∪ Cset := by
    intro p hp
    have hpI : p.2.1 ∈ Ioc (0 : ℝ) b := hp
    by_cases hb : p.2.1 < b
    · exact Or.inl ⟨hpI.1, hb⟩
    · exact Or.inr ((sub_lt_self b hδ).trans_le (le_of_not_gt hb))
  apply continuousOn_iff_continuous_domRestrict.2
  apply (hπ.restrictPreimage D).continuous_comp_iff.1
  exact continuousOn_iff_continuous_domRestrict.1
    ((hA.union_of_isOpen hC hOpenA hOpenC).mono hCover)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P] {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}

/-- Internal (TeX L11564–11572). A single jointly measurable version of the regulated
curvature band at terminal time `b` works for every continuous spatial test. For each test,
the pairing is almost surely the original Wiener integral of the corresponding tested row. -/
theorem IsInitialClassFlow.exists_tested_lagBandCurvatureFamily_sameWiener
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1) {b : ℝ≥0} (hbT : (b : ℝ) ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {N : ℝ} (hN : 0 < N) (hW : IsCylindricalWiener 𝓕 P W) :
    ∃ (F : Torus2 → Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
        cylindricalIntervalClosure (OneFormVal 𝔤))
      (X : Torus2 × Ω → OneFormVal 𝔤),
      Measurable X ∧
      (∀ x, (fun ω => X (x, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F x)) ∧
      (∀ x j, (F x j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (lagLocalizedCovariantHeatKernel q ρ χ ε N b x) j 0 b) ∧
      ∀ φ : C(Torus2, OneFormVal 𝔤), ∃ G : cylindricalIntervalClosure (OneFormVal 𝔤),
        Integrable (fun p : Torus2 × Ω => inner ℝ (φ p.1) (X p)) (volume.prod P) ∧
        (fun ω => ∫ x, inner ℝ (φ x) (X (x, ω))) =ᵐ[P] (hW.cylindricalIntegration G : Ω → ℝ) ∧
        (G : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalTimeWindow b (fun z => ∫ x : Torus2,
            (lagLocalizedCovariantHeatKernel q ρ χ ε N b x z.1 z.2).adjoint (φ x)) ∧
        ∀ p : ℝ, 2 ≤ p →
          eLpNorm (fun ω => ∫ x, inner ℝ (φ x) (X (x, ω))) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (Real.sqrt (p + 2) * ‖G‖) := by
  classical
  let Y := OneFormVal 𝔤
  let μ : Measure (ℝ × Torus2) := volume
  let ν : Measure Torus2 := volume
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ)
  let J (x : Torus2) := lagLocalizedCovariantHeatKernel q ρ χ ε N b x
  let : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  let : CompleteSpace (cylindricalIntervalClosure Y) :=
    (cylindricalIntervalSteps Y).isClosed_topologicalClosure.completeSpace_coe
  obtain ⟨M, hM⟩ := exists_norm_lagLocalizedCurvature_le hI hκ hT hq hρ hχ hSupp ε N
  have hbI : (b : ℝ) ∈ Icc (0 : ℝ) T := ⟨b.coe_nonneg, hbT⟩
  -- Closure representatives of the actual rows, from the terminal-time family at `t = b`.
  have hRows (x : Torus2) (j : Fin (Module.finrank ℝ Y)) :
      ∃ R : cylindricalIntervalClosure Y,
        (R : Lp Y 2 μ) =ᵐ[μ] cylindricalKernelRowOn (J x) j 0 b := by
    obtain ⟨F, -, hF⟩ :=
      hI.exists_continuous_lagLocalizedCurvature_inputs hκ hT hq hρ hχsmooth hχ hSupp ε hN x
    exact ⟨F ⟨(b : ℝ), hbI⟩ j, hF ⟨(b : ℝ), hbI⟩ j⟩
  choose F hFRep using hRows
  have hF (j : Fin (Module.finrank ℝ Y)) : Continuous (fun x => F x j) :=
    continuous_fixedWindow_closedRows (K := J) (fun x => F x j) (fun x => hFRep x j) M
      (fun x s hs y => hM b hbI s hs x y)
      (continuous_lagBandRow_terminalPoint S hq hbT hSupp ρ ε N j)
  obtain ⟨X, hX, hVersion⟩ :=
    hW.exists_measurable_cylindricalVectorIntegral_family_of_continuous F hF
  refine ⟨F, X, hX, hVersion, hFRep, ?_⟩
  intro φ
  -- Spatial testing commutes with the original Wiener integral.
  let L (x : Torus2) : Y →L[ℝ] ℝ := innerSL ℝ (φ x)
  have hL : Continuous L := (innerSL ℝ).continuous.comp φ.continuous
  let E (x : Torus2) := cylindricalVectorTest (F x) (L x)
  have hE : Continuous E := by
    unfold E cylindricalVectorTest
    exact continuous_finsetSum Finset.univ (fun j _ =>
      (hL.clm_apply continuous_const).smul (hF j))
  have hEInt : Integrable E ν := hE.integrable_of_hasCompactSupport (.of_compactSpace _)
  let G : cylindricalIntervalClosure Y := ∫ x, E x ∂ν
  let I := hW.cylindricalIntegration.toContinuousLinearMap
  let Z (p : Torus2 × Ω) := L p.1 (X p)
  have hZ : Measurable Z := by
    have heval : Continuous (fun p : (Y →L[ℝ] ℝ) × Y => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact heval.measurable.comp ((hL.measurable.comp measurable_fst).prodMk hX)
  have hZae (x : Torus2) : (fun ω => Z (x, ω)) =ᵐ[P] hW.cylindricalIntegration (E x) := by
    filter_upwards [hVersion x, hW.ae_apply_cylindricalVectorIntegral (F x) (L x)]
      with ω hω hTest
    change L x (X (x, ω)) = _
    rw [hω]
    exact hTest
  have hInt : Integrable (fun x => I (E x)) ν := I.integrable_comp hEInt
  obtain ⟨hTestInt, hTest⟩ :=
    integrable_and_ae_integral_eq_integral_Lp_two_of_joint hInt hZ (Eventually.of_forall hZae)
  rw [I.integral_comp_comm hEInt] at hTest
  have hTest' : (fun ω => ∫ x, inner ℝ (φ x) (X (x, ω))) =ᵐ[P]
      (hW.cylindricalIntegration G : Ω → ℝ) := hTest
  -- The time-space representative of `G` (product-measure Fubini in the closure).
  have hD : MeasurableSet D := measurableSet_Ioc.preimage measurable_fst
  let R (p : Torus2 × (ℝ × Torus2)) :=
    D.indicator (fun z => (J p.1 z.1 z.2).adjoint (φ p.1)) p.2
  have hJCont := continuousOn_lagBand_joint S hq hbT hρ hχsmooth hSupp ε hN
  have hRcont : ContinuousOn (fun p : Torus2 × (ℝ × Torus2) =>
      (J p.1 p.2.1 p.2.2).adjoint (φ p.1)) (Prod.snd ⁻¹' D) :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp_continuousOn hJCont).clm_apply
      (φ.continuous.comp continuous_fst).continuousOn
  have hRmeas : Measurable R :=
    hRcont.measurable_piecewise continuousOn_const (hD.preimage measurable_snd)
  have hFin : (ν.prod μ) (univ ×ˢ D) ≠ ∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (volume_lagBandWindow_ne_top b)
  have hR0 (p : Torus2 × (ℝ × Torus2)) (hp : p.2 ∉ D) : R p = 0 := indicator_of_notMem hp _
  have hRBound (p : Torus2 × (ℝ × Torus2)) : ‖R p‖ ≤ (M : ℝ) * ‖φ‖ := by
    by_cases hp : p.2 ∈ D
    · have hr : p.2.1 ∈ Ioc (0 : ℝ) (b : ℝ) := hp
      rw [show R p = (J p.1 p.2.1 p.2.2).adjoint (φ p.1) from indicator_of_mem hp _]
      refine ((J p.1 p.2.1 p.2.2).adjoint.le_opNorm _).trans ?_
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul (hM b hbI p.2.1 hr p.1 p.2.2) (φ.norm_coe_le_norm p.1)
        (norm_nonneg _) M.coe_nonneg
    · rw [hR0 p hp, norm_zero]
      exact mul_nonneg M.coe_nonneg (norm_nonneg _)
  have hRInt : Integrable R (ν.prod μ) := by
    have hInside := (integrableOn_const (C := (M : ℝ) * ‖φ‖) hFin).mono'
      (hRmeas.aestronglyMeasurable (μ := (ν.prod μ).restrict (univ ×ˢ D)))
      (ae_of_all _ hRBound)
    exact IntegrableOn.integrable_of_forall_notMem_eq_zero hInside
      (fun p hp => hR0 p (fun hz => hp ⟨mem_univ _, hz⟩))
  have hERep (x : Torus2) : (fun z => R (x, z)) =ᵐ[μ] (E x : Lp Y 2 μ) :=
    (ae_cylindricalVectorTest_eq_adjoint (J x) 0 b (F x) (φ x) (hFRep x)).symm
  have hGWin : (G : Lp Y 2 μ) =ᵐ[μ] cylindricalTimeWindow b (fun z => ∫ x : Torus2,
      (lagLocalizedCovariantHeatKernel q ρ χ ε N b x z.1 z.2).adjoint (φ x)) := by
    refine (ae_integral_cylindricalIntervalClosure hEInt hRInt
      (Eventually.of_forall hERep)).trans (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ D
    · change (∫ x, R (x, z) ∂ν) = (D.indicator _) z
      rw [indicator_of_mem hz]
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      simp only [R, J, indicator_of_mem hz]
    · change (∫ x, R (x, z) ∂ν) = (D.indicator _) z
      simp only [R, indicator_of_notMem hz, integral_zero]
  refine ⟨G, hTestInt, hTest', hGWin, fun p hp => ?_⟩
  -- Gaussian moments of the single Wiener integral `I(G)`.
  have hGauss := hW.eLpNorm_sub_cylindricalIntegration_le_sqrt_add_two G 0 hp
  rw [sub_zero] at hGauss
  have hEq : (fun ω => hW.cylindricalIntegration G ω - hW.cylindricalIntegration 0 ω) =ᵐ[P]
      fun ω => ∫ x, inner ℝ (φ x) (X (x, ω)) := by
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P), hTest'] with ω h0 hω
    have hz : hW.cylindricalIntegration 0 ω = 0 := by
      rw [map_zero]
      exact h0
    rw [hz, sub_zero]
    exact hω.symm
  exact (eLpNorm_congr_ae hEq).symm.trans_le hGauss

/-- Internal (TeX L11564–11572). Testing the actual regulated curvature lag band against
`φ` gives the original Wiener integral of its tested row, with real moments of order
`p ≥ 2` bounded by `√(p+2) ‖G‖`. -/
theorem IsInitialClassFlow.exists_tested_lagBandCurvature_sameWiener
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1) {b : ℝ≥0} (hbT : (b : ℝ) ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {N : ℝ} (hN : 0 < N) (hW : IsCylindricalWiener 𝓕 P W)
    (φ : C(Torus2, OneFormVal 𝔤)) :
    ∃ (F : Torus2 → Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
        cylindricalIntervalClosure (OneFormVal 𝔤))
      (G : cylindricalIntervalClosure (OneFormVal 𝔤)) (X : Torus2 × Ω → OneFormVal 𝔤),
      Measurable X ∧
      (∀ x, (fun ω => X (x, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F x)) ∧
      (∀ x j, (F x j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (lagLocalizedCovariantHeatKernel q ρ χ ε N b x) j 0 b) ∧
      Integrable (fun p : Torus2 × Ω => inner ℝ (φ p.1) (X p)) (volume.prod P) ∧
      (fun ω => ∫ x, inner ℝ (φ x) (X (x, ω))) =ᵐ[P] (hW.cylindricalIntegration G : Ω → ℝ) ∧
      (G : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalTimeWindow b (fun z => ∫ x : Torus2,
          (lagLocalizedCovariantHeatKernel q ρ χ ε N b x z.1 z.2).adjoint (φ x)) ∧
      ∀ p : ℝ, 2 ≤ p →
        eLpNorm (fun ω => ∫ x, inner ℝ (φ x) (X (x, ω))) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (Real.sqrt (p + 2) * ‖G‖) := by
  obtain ⟨F, X, hX, hVersion, hFRep, hTests⟩ :=
    hI.exists_tested_lagBandCurvatureFamily_sameWiener hκ hT hbT hq hρ hχsmooth hχ hSupp ε hN hW
  obtain ⟨G, hG⟩ := hTests φ
  exact ⟨F, G, X, hX, hVersion, hFRep, hG⟩

/-- Internal (TeX L11564–11659). Two continuous spatial tests of the same regulated
curvature band differ by the original Wiener integral of the difference test. The moment
bound uses the smaller of the `L¹` and the lag-width-weighted squared `L²` test estimates.
Taking the two tests at different flat heat smoothing scales gives the same-noise reduction
for the smoothing increment. -/
theorem exists_const_tested_lagBandCurvature_increment_moment_le
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)] :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
      {B : ℝ → Torus2 → OneFormVal 𝔤} (_hI : IsInitialClassFlow S κ T A₀ B) (_hκ : κ < 1)
      (_hT : T ≤ 1) {b : ℝ≥0} (_hbT : (b : ℝ) ≤ T)
      {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      (_hq : IsCovHeatKernelCurv S S.bracket T B q) {ρ χ : ℝ → ℝ} (_hρ : ρ ∈ mollifierClass)
      (_hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ) (_hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
      (_hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
      (ε : ℝ) {N : ℝ} (_hN : 0 < N) (hW : IsCylindricalWiener 𝓕 P W),
      ∃ (F : Torus2 → Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
          cylindricalIntervalClosure (OneFormVal 𝔤)) (X : Torus2 × Ω → OneFormVal 𝔤),
        Measurable X ∧
        (∀ x, (fun ω => X (x, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F x)) ∧
        (∀ x j, (F x j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (lagLocalizedCovariantHeatKernel q ρ χ ε N b x) j 0 b) ∧
        ∀ φ₁ φ₂ : C(Torus2, OneFormVal 𝔤),
          let ψ := φ₂ - φ₁
          let ΔX := fun ω => (∫ x, inner ℝ (φ₂ x) (X (x, ω))) - ∫ x, inner ℝ (φ₁ x) (X (x, ω))
          ∃ G : cylindricalIntervalClosure (OneFormVal 𝔤),
            ΔX =ᵐ[P] (hW.cylindricalIntegration G : Ω → ℝ) ∧
            (G : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
              cylindricalTimeWindow b (fun z => ∫ x : Torus2,
                (lagLocalizedCovariantHeatKernel q ρ χ ε N b x z.1 z.2).adjoint (ψ x)) ∧
            ∀ p : ℝ, 2 ≤ p →
              eLpNorm ΔX (ENNReal.ofReal p) P ≤ ENNReal.ofReal (Real.sqrt (p + 2) *
                (lollipopRowGronwallFactor S B b * Real.sqrt
                  (min (C * (∫ x, ‖ψ x‖) ^ 2) (16 * (N ^ 2)⁻¹ * ∫ x, ‖ψ x‖ ^ 2)))) := by
  obtain ⟨C, hC, hL₁⟩ :=
    exists_const_lintegral_enorm_sq_testedLagBandRow_curv_bracket_le_L1 (n := n) (𝔤 := 𝔤)
      (V := V)
  refine ⟨256 * C, mul_pos (by norm_num) hC, ?_⟩
  intro S κ T A₀ B hI hκ hT b hbT q hq ρ χ hρ hχsmooth hχ hSupp ε N hN hW
  obtain ⟨F, X, hX, hVersion, hFRep, hTests⟩ :=
    hI.exists_tested_lagBandCurvatureFamily_sameWiener hκ hT hbT hq hρ hχsmooth hχ hSupp ε hN hW
  refine ⟨F, X, hX, hVersion, hFRep, ?_⟩
  intro φ₁ φ₂
  let ψ := φ₂ - φ₁
  obtain ⟨_, hInt₁, -⟩ := hTests φ₁
  obtain ⟨_, hInt₂, -⟩ := hTests φ₂
  obtain ⟨G, -, hTest, hGWin, hMom⟩ := hTests ψ
  have hEq : (fun ω => (∫ x, inner ℝ (φ₂ x) (X (x, ω))) -
        ∫ x, inner ℝ (φ₁ x) (X (x, ω))) =ᵐ[P]
      (fun ω => ∫ x, inner ℝ (ψ x) (X (x, ω))) := by
    filter_upwards [hInt₁.prod_left_ae, hInt₂.prod_left_ae] with ω h₁ h₂
    simpa only [ψ, Pi.sub_apply, ContinuousMap.sub_apply, inner_sub_left] using
      (integral_sub h₂ h₁).symm
  refine ⟨G, hEq.trans hTest, hGWin, fun p hp => ?_⟩
  have hH : twoFormL1LinfNorm (fun r => curvature S (B r)) 0 T ≠ ⊤ := by
    rw [hI.twoFormL1LinfNorm_eq_ofReal_integral_curvatureSup hκ]
    exact ENNReal.ofReal_ne_top
  have hb₂ : (b : ℝ) ≤ 2 := by linarith
  have h₁ : ‖G‖ ^ 2 ≤ lollipopRowGronwallFactor S B b ^ 2 * (256 * C) *
      (∫ x, ‖ψ x‖) ^ 2 :=
    norm_sq_lagBandClosure_le_of_lintegral hGWin (by positivity)
      (hL₁ S hI.1.2.1 hH hq hbT hb₂ hρ hχ hSupp ε hN ψ)
  have h₂ : ‖G‖ ^ 2 ≤ lollipopRowGronwallFactor S B b ^ 2 * (16 * (N ^ 2)⁻¹) *
      ∫ x, ‖ψ x‖ ^ 2 :=
    norm_sq_lagBandClosure_le_of_lintegral hGWin (by positivity)
      (lintegral_enorm_sq_testedLagBandRow_curv_bracket_le_L2 S hI.1.2.1 hH hq hbT hρ hχ
        hSupp ε hN ψ)
  let M := lollipopRowGronwallFactor S B b
  let Vmin := min (256 * C * (∫ x, ‖ψ x‖) ^ 2) (16 * (N ^ 2)⁻¹ * ∫ x, ‖ψ x‖ ^ 2)
  have hM : 0 ≤ M := Real.exp_nonneg _
  have hSq : ‖G‖ ^ 2 ≤ M ^ 2 * Vmin := by
    dsimp only [Vmin]
    rw [mul_min_of_nonneg _ _ (sq_nonneg _)]
    exact le_min (by simpa only [M, ← mul_assoc] using h₁)
      (by simpa only [M, ← mul_assoc] using h₂)
  have hNorm : ‖G‖ ≤ M * Real.sqrt Vmin := by
    calc ‖G‖ = Real.sqrt (‖G‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (M ^ 2 * Vmin) := Real.sqrt_le_sqrt hSq
      _ = M * Real.sqrt Vmin := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM]
  exact (eLpNorm_congr_ae hEq).le.trans ((hMom p hp).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hNorm (Real.sqrt_nonneg _))))

/-- Internal (TeX L11564–11572). Testing the actual curvature lag band at time `b` with the
flat heat test `p_r(x₀ − ·) v` gives the original Wiener integral with moments bounded by
`√(p+2) · C · G · min(1, (N√r)⁻¹) · ‖v‖`, where `G = lollipopRowGronwallFactor S B b`.
The two branches use the `L¹` test mass and the lag-width-weighted squared `L²` test mass. -/
theorem exists_const_tested_lagBandCurvature_heatSmoothing_moment_le
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)] :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
      {B : ℝ → Torus2 → OneFormVal 𝔤} (_hI : IsInitialClassFlow S κ T A₀ B) (_hκ : κ < 1)
      (_hT : T ≤ 1) {b : ℝ≥0} (_hbT : (b : ℝ) ≤ T)
      {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      (_hq : IsCovHeatKernelCurv S S.bracket T B q) {ρ χ : ℝ → ℝ} (_hρ : ρ ∈ mollifierClass)
      (_hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ) (_hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
      (_hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16) (ε : ℝ) {N : ℝ} (_hN : 0 < N)
      (hW : IsCylindricalWiener 𝓕 P W) {r : ℝ} (hr : 0 < r) (_hr₁ : r ≤ 1)
      (x₀ : Torus2) (v : OneFormVal 𝔤),
      ∃ (F : Torus2 → Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
          cylindricalIntervalClosure (OneFormVal 𝔤))
        (G : cylindricalIntervalClosure (OneFormVal 𝔤)) (X : Torus2 × Ω → OneFormVal 𝔤),
        Measurable X ∧
        (∀ x, (fun ω => X (x, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F x)) ∧
        (∀ x j, (F x j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (lagLocalizedCovariantHeatKernel q ρ χ ε N b x) j 0 b) ∧
        (fun ω => ∫ x, inner ℝ (torusHeatSmoothingTest hr x₀ v x) (X (x, ω))) =ᵐ[P]
          (hW.cylindricalIntegration G : Ω → ℝ) ∧
        ‖G‖ ≤ C * lollipopRowGronwallFactor S B b * min 1 (N * Real.sqrt r)⁻¹ * ‖v‖ ∧
        ∀ p : ℝ, 2 ≤ p →
          eLpNorm (fun ω => ∫ x, inner ℝ (torusHeatSmoothingTest hr x₀ v x) (X (x, ω)))
              (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (Real.sqrt (p + 2) * (C * lollipopRowGronwallFactor S B b *
              min 1 (N * Real.sqrt r)⁻¹ * ‖v‖)) := by
  obtain ⟨C₁, hC₁, hL1⟩ :=
    exists_const_lintegral_enorm_sq_testedLagBandRow_curv_bracket_le_L1 (n := n) (𝔤 := 𝔤)
      (V := V)
  obtain ⟨C₂, hC₂, hL2test⟩ :=
    exists_integral_norm_sq_torusHeatSmoothingTest_le (E := OneFormVal 𝔤)
  refine ⟨Real.sqrt (256 * C₁ + 16 * C₂), Real.sqrt_pos.2 (by positivity), ?_⟩
  intro S κ T A₀ B hI hκ hT b hbT q hq ρ χ hρ hχsmooth hχ hSupp ε N hN hW r hr hr₁ x₀ v
  obtain ⟨F, G, X, hX, hVersion, hFRep, -, hTest, hGWin, hMom⟩ :=
    hI.exists_tested_lagBandCurvature_sameWiener hκ hT hbT hq hρ hχsmooth hχ hSupp ε hN hW
      (torusHeatSmoothingTest hr x₀ v)
  have hH : twoFormL1LinfNorm (fun r => curvature S (B r)) 0 T ≠ ⊤ := by
    rw [hI.twoFormL1LinfNorm_eq_ofReal_integral_curvatureSup hκ]
    exact ENNReal.ofReal_ne_top
  have hM0 : 0 ≤ lollipopRowGronwallFactor S B b := Real.exp_nonneg _
  have hb2 : (b : ℝ) ≤ 2 := by linarith
  -- `L¹` branch: the smoothing test has mass `‖v‖`.
  have hG1 : ‖G‖ ^ 2 ≤ lollipopRowGronwallFactor S B b ^ 2 * (256 * C₁) * ‖v‖ ^ 2 := by
    refine norm_sq_lagBandClosure_le_of_lintegral hGWin (by positivity) ?_
    have h := hL1 S hI.1.2.1 hH hq hbT hb2 hρ hχ hSupp ε hN (torusHeatSmoothingTest hr x₀ v)
    rwa [integral_norm_torusHeatSmoothingTest] at h
  -- `L²` branch: the smoothing test has squared mass `≲ r⁻¹ ‖v‖²`.
  have hG2 : ‖G‖ ^ 2 ≤
      lollipopRowGronwallFactor S B b ^ 2 * (16 * C₂) * (N ^ 2 * r)⁻¹ * ‖v‖ ^ 2 := by
    refine norm_sq_lagBandClosure_le_of_lintegral hGWin (by positivity) ?_
    refine (lintegral_enorm_sq_testedLagBandRow_curv_bracket_le_L2 S hI.1.2.1 hH hq hbT hρ hχ
      hSupp ε hN (torusHeatSmoothingTest hr x₀ v)).trans (ENNReal.ofReal_le_ofReal ?_)
    calc lollipopRowGronwallFactor S B b ^ 2 * (16 * (N ^ 2)⁻¹) *
          ∫ x, ‖torusHeatSmoothingTest hr x₀ v x‖ ^ 2
        ≤ lollipopRowGronwallFactor S B b ^ 2 * (16 * (N ^ 2)⁻¹) * ((C₂ / r) * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hL2test hr hr₁ x₀ v) (by positivity)
      _ = lollipopRowGronwallFactor S B b ^ 2 * (16 * C₂) * (N ^ 2 * r)⁻¹ * ‖v‖ ^ 2 := by
          rw [mul_inv]
          ring
  -- Combine the two branches into `min(1, (N√r)⁻¹)`.
  have hs : 0 < N * Real.sqrt r := mul_pos hN (Real.sqrt_pos.2 hr)
  have hs2 : (N * Real.sqrt r) ^ 2 = N ^ 2 * r := by rw [mul_pow, Real.sq_sqrt hr.le]
  have hK : Real.sqrt (256 * C₁ + 16 * C₂) ^ 2 = 256 * C₁ + 16 * C₂ :=
    Real.sq_sqrt (by positivity)
  have hm0 : 0 ≤ min 1 (N * Real.sqrt r)⁻¹ := le_min zero_le_one (inv_nonneg.2 hs.le)
  have hA : 0 ≤ lollipopRowGronwallFactor S B b ^ 2 * ‖v‖ ^ 2 := by positivity
  have hsq : ‖G‖ ^ 2 ≤ (256 * C₁ + 16 * C₂) *
      (lollipopRowGronwallFactor S B b ^ 2 * min 1 (N * Real.sqrt r)⁻¹ ^ 2 * ‖v‖ ^ 2) := by
    rcases min_choice (1 : ℝ) (N * Real.sqrt r)⁻¹ with h1 | h1
    · rw [h1, one_pow, mul_one]
      nlinarith [hG1, mul_nonneg hC₂.le hA]
    · have hm2 : (N * Real.sqrt r)⁻¹ ^ 2 = (N ^ 2 * r)⁻¹ := by rw [inv_pow, hs2]
      rw [h1, hm2]
      have hB0 : 0 ≤ lollipopRowGronwallFactor S B b ^ 2 * (N ^ 2 * r)⁻¹ * ‖v‖ ^ 2 := by
        positivity
      nlinarith [hG2, mul_nonneg hC₁.le hB0]
  have hBd : 0 ≤ Real.sqrt (256 * C₁ + 16 * C₂) * lollipopRowGronwallFactor S B b *
      min 1 (N * Real.sqrt r)⁻¹ * ‖v‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hM0) hm0) (norm_nonneg _)
  have hEq : (Real.sqrt (256 * C₁ + 16 * C₂) * lollipopRowGronwallFactor S B b *
      min 1 (N * Real.sqrt r)⁻¹ * ‖v‖) ^ 2 = (256 * C₁ + 16 * C₂) *
      (lollipopRowGronwallFactor S B b ^ 2 * min 1 (N * Real.sqrt r)⁻¹ ^ 2 * ‖v‖ ^ 2) := by
    linear_combination (lollipopRowGronwallFactor S B b ^ 2 *
      min 1 (N * Real.sqrt r)⁻¹ ^ 2 * ‖v‖ ^ 2) * hK
  have hGle : ‖G‖ ≤ Real.sqrt (256 * C₁ + 16 * C₂) * lollipopRowGronwallFactor S B b *
      min 1 (N * Real.sqrt r)⁻¹ * ‖v‖ :=
    calc ‖G‖ = Real.sqrt (‖G‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((Real.sqrt (256 * C₁ + 16 * C₂) * lollipopRowGronwallFactor S B b *
          min 1 (N * Real.sqrt r)⁻¹ * ‖v‖) ^ 2) := Real.sqrt_le_sqrt (hsq.trans_eq hEq.symm)
      _ = _ := Real.sqrt_sq hBd
  exact ⟨F, G, X, hX, hVersion, hFRep, hTest, hGle, fun p hp => (hMom p hp).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hGle (Real.sqrt_nonneg _)))⟩

/-- Combine the two squared moment estimates on a common smoothing scale. -/
private theorem sqrt_min_flatTestMoments_le {C C₁ C₂ L₁ L₂ d N R v : ℝ}
    (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hd : 0 ≤ d) (hd₁ : d ≤ 1)
    (hN : 0 < N) (hR : 0 < R) (hv : 0 ≤ v) (hL₁ : 0 ≤ L₁)
    (h₁ : L₁ ≤ C₁ * d * v) (h₂ : L₂ ≤ C₂ * (d / R) * v ^ 2) :
    Real.sqrt (min (C * L₁ ^ 2) (16 * (N ^ 2)⁻¹ * L₂)) ≤
      Real.sqrt (C * C₁ ^ 2 + 16 * C₂) * Real.sqrt d * min 1 (N * Real.sqrt R)⁻¹ * v := by
  let K := C * C₁ ^ 2 + 16 * C₂
  let a := (N * Real.sqrt R)⁻¹
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hK₁ : C * C₁ ^ 2 ≤ K := le_add_of_nonneg_right (by positivity)
  have hK₂ : 16 * C₂ ≤ K := le_add_of_nonneg_left (by positivity)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha₂ : a ^ 2 = (N ^ 2)⁻¹ * R⁻¹ := by
    simp only [a, inv_pow, mul_pow, Real.sq_sqrt hR.le, mul_inv]
  have hD : d ^ 2 ≤ d := by nlinarith only [mul_nonneg hd (sub_nonneg.mpr hd₁)]
  have hA : L₁ ^ 2 ≤ C₁ ^ 2 * d * v ^ 2 := (pow_le_pow_left₀ hL₁ h₁ 2).trans (by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (sq_nonneg _)) (sq_nonneg _))
  have hSq : min (C * L₁ ^ 2) (16 * (N ^ 2)⁻¹ * L₂) ≤
      (Real.sqrt K * Real.sqrt d * min 1 a * v) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hK, Real.sq_sqrt hd]
    rcases min_choice (1 : ℝ) a with hm | hm
    · rw [hm, one_pow, mul_one]
      calc
        _ ≤ C * L₁ ^ 2 := min_le_left _ _
        _ ≤ C * (C₁ ^ 2 * d * v ^ 2) := mul_le_mul_of_nonneg_left hA hC
        _ = (C * C₁ ^ 2) * d * v ^ 2 := by ring
        _ ≤ _ := by gcongr
    · rw [hm, ha₂]
      calc
        _ ≤ 16 * (N ^ 2)⁻¹ * L₂ := min_le_right _ _
        _ ≤ 16 * (N ^ 2)⁻¹ * (C₂ * (d / R) * v ^ 2) :=
          mul_le_mul_of_nonneg_left h₂ (by positivity)
        _ = (16 * C₂) * d * ((N ^ 2)⁻¹ * R⁻¹) * v ^ 2 := by ring
        _ ≤ _ := by gcongr
  exact (Real.sqrt_le_sqrt hSq).trans_eq (Real.sqrt_sq
    (mul_nonneg (mul_nonneg (by positivity) (le_min zero_le_one ha)) hv))

/-- Internal fixed-terminal flat heat test moments (TeX L11564–11659). One measurable version
of the actual curvature lag band on the original Wiener space supports both estimates.
Here the tests use the flat heat kernel. -/
theorem exists_const_tested_lagBandCurvature_flatSmoothing_moments_le
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)] :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
      {B : ℝ → Torus2 → OneFormVal 𝔤} (_hI : IsInitialClassFlow S κ T A₀ B) (_hκ : κ < 1)
      (_hT : T ≤ 1) {b : ℝ≥0} (_hbT : (b : ℝ) ≤ T)
      {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      (_hq : IsCovHeatKernelCurv S S.bracket T B q) {ρ χ : ℝ → ℝ} (_hρ : ρ ∈ mollifierClass)
      (_hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ) (_hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
      (_hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
      (ε : ℝ) {N : ℝ} (_hN : 0 < N) (hW : IsCylindricalWiener 𝓕 P W),
      ∃ (F : Torus2 → Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
          cylindricalIntervalClosure (OneFormVal 𝔤)) (X : Torus2 × Ω → OneFormVal 𝔤),
        Measurable X ∧
        (∀ x, (fun ω => X (x, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F x)) ∧
        (∀ x j, (F x j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (lagLocalizedCovariantHeatKernel q ρ χ ε N b x) j 0 b) ∧
        (∀ {r : ℝ} (hr : 0 < r), r ≤ 1 → ∀ (x₀ : Torus2) (v : OneFormVal 𝔤) (p : ℝ), 2 ≤ p →
          eLpNorm (fun ω => ∫ x, inner ℝ (torusHeatSmoothingTest hr x₀ v x) (X (x, ω)))
            (ENNReal.ofReal p) P ≤ ENNReal.ofReal (Real.sqrt (p + 2) *
              (lollipopRowGronwallFactor S B b * (C * min 1 (N * Real.sqrt r)⁻¹ * ‖v‖)))) ∧
        ∀ {R r r' : ℝ} (hR : 0 < R), 2 * R ≤ 1 → ∀ (hRr : R ≤ r), r ≤ 2 * R →
          ∀ (hRr' : R ≤ r'), r' ≤ 2 * R → ∀ (x₀ : Torus2) (v : OneFormVal 𝔤),
          let φ₁ := torusHeatSmoothingTest (hR.trans_le hRr) x₀ v
          let φ₂ := torusHeatSmoothingTest (hR.trans_le hRr') x₀ v
          let ΔX := fun ω => (∫ x, inner ℝ (φ₂ x) (X (x, ω))) - ∫ x, inner ℝ (φ₁ x) (X (x, ω))
          ∃ G : cylindricalIntervalClosure (OneFormVal 𝔤),
            ΔX =ᵐ[P] (hW.cylindricalIntegration G : Ω → ℝ) ∧
            ∀ p : ℝ, 2 ≤ p → eLpNorm ΔX (ENNReal.ofReal p) P ≤
              ENNReal.ofReal (Real.sqrt (p + 2) * (lollipopRowGronwallFactor S B b *
                (C * Real.sqrt (|r - r'| / R) * min 1 (N * Real.sqrt R)⁻¹ * ‖v‖))) := by
  obtain ⟨C, hC, hTests⟩ := exists_const_tested_lagBandCurvature_increment_moment_le
    (n := n) (𝔤 := 𝔤) (V := V) (P := P) (W := W)
  obtain ⟨C₁, hC₁, hL₁⟩ := exists_integral_norm_torusHeatKernel_smul_sub_le (E := OneFormVal 𝔤)
  obtain ⟨C₂, hC₂, hL₂⟩ := exists_integral_norm_sq_torusHeatKernel_smul_sub_le (E := OneFormVal 𝔤)
  obtain ⟨C₃, -, hLsingle⟩ := exists_integral_norm_sq_torusHeatSmoothingTest_le (E := OneFormVal 𝔤)
  let A := max 1 C₁
  let D := max C₂ C₃
  have hA : 0 ≤ A := zero_le_one.trans (le_max_left _ _)
  have hD : 0 ≤ D := hC₂.le.trans (le_max_left _ _)
  refine ⟨Real.sqrt (C * A ^ 2 + 16 * D), Real.sqrt_pos.2 (by positivity), ?_⟩
  intro S κ T A₀ B hI hκ hT b hbT q hq ρ χ hρ hχsmooth hχ hSupp ε N hN hW
  obtain ⟨F, X, hX, hVersion, hFRep, hm⟩ := hTests hI hκ hT hbT hq hρ hχsmooth hχ hSupp ε hN hW
  have hGron : 0 ≤ lollipopRowGronwallFactor S B b := Real.exp_nonneg _
  refine ⟨F, X, hX, hVersion, hFRep, ?_, ?_⟩
  · intro r hr hr₁ x₀ v p hp
    let φ := torusHeatSmoothingTest hr x₀ v
    obtain ⟨_, _, _, hφ⟩ := hm 0 φ
    have h₁ : (∫ x, ‖φ x‖) ≤ A * 1 * ‖v‖ := by
      simp only [φ, integral_norm_torusHeatSmoothingTest, mul_one]
      exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
    have h₂ : (∫ x, ‖φ x‖ ^ 2) ≤ D * (1 / r) * ‖v‖ ^ 2 := by
      refine (hLsingle hr hr₁ x₀ v).trans ?_
      rw [div_eq_mul_inv C₃, one_div]
      gcongr
      exact le_max_right _ _
    have h := sqrt_min_flatTestMoments_le hC.le hA hD zero_le_one le_rfl hN hr
      (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _) h₁ h₂
    simp only [sub_zero, ContinuousMap.zero_apply, inner_zero_left, integral_zero] at hφ
    exact (hφ p hp).trans (ENNReal.ofReal_le_ofReal (by rw [Real.sqrt_one, mul_one] at h; gcongr))
  · intro R r r' hR h2R hRr hr₂ hRr' hr'₂ x₀ v
    let φ₁ := torusHeatSmoothingTest (hR.trans_le hRr) x₀ v
    let φ₂ := torusHeatSmoothingTest (hR.trans_le hRr') x₀ v
    obtain ⟨G, hΔ, -, hφ⟩ := hm φ₁ φ₂
    refine ⟨G, hΔ, fun p hp => (hφ p hp).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    let d := |r - r'| / R
    have hd : 0 ≤ d := div_nonneg (abs_nonneg _) hR.le
    have hd₁ : d ≤ 1 := by
      simp only [d, div_le_one hR, abs_le]
      constructor <;> linarith only [hRr, hr₂, hRr', hr'₂]
    have h₁ : (∫ x, ‖(φ₂ - φ₁) x‖) ≤ A * d * ‖v‖ := by
      refine le_trans ?_ (show C₁ * d * ‖v‖ ≤ _ by gcongr; exact le_max_right _ _)
      simpa only [d, φ₁, φ₂, ContinuousMap.sub_apply, torusHeatSmoothingTest_apply, abs_sub_comm r' r]
        using hL₁ hR hRr' hr'₂ hRr hr₂ x₀ v
    have h₂ : (∫ x, ‖(φ₂ - φ₁) x‖ ^ 2) ≤ D * (d / R) * ‖v‖ ^ 2 := by
      refine le_trans ?_ (show C₂ * (d / R) * ‖v‖ ^ 2 ≤ _ by gcongr; exact le_max_left _ _)
      simpa only [d, φ₁, φ₂, ContinuousMap.sub_apply, torusHeatSmoothingTest_apply, div_div,
        ← pow_two R, abs_sub_comm r' r] using hL₂ hR h2R hRr' hr'₂ hRr hr₂ x₀ v
    have h := sqrt_min_flatTestMoments_le hC.le hA hD hd hd₁ hN hR
      (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _) h₁ h₂
    gcongr

end TestedLagBand

end YangMillsGlobal

end
