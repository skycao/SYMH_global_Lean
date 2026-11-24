module

public import YangMillsGlobal.Stochastic.TestedFieldIdentification
public import YangMillsGlobal.Stochastic.CylindricalKernelLollipopRows
public import YangMillsGlobal.Heat.CurvaturePropagationKernelPairing

import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Stochastic.CylindricalPathIntegral
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel

/-!
# Propagation of the lollipop distribution from its initial time

At a fixed terminal point, pairing the random initial distribution with the
propagation kernel recovers the cylindrical response on the original noise window.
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

section LagZeroPairing

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P]

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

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

end YangMillsGlobal

end
