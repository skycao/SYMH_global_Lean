module

public import YangMillsGlobal.Stochastic.CylindricalKernelCovariance

import YangMillsGlobal.Stochastic.CylindricalTimeIntegralVersion
import YangMillsGlobal.Stochastic.DerivativeDuhamelClosedRows

/-! # Spatial testing of continuous families of cylindrical kernel rows -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

private theorem testedKernel_window_measure_ne_top (b : ℝ) :
    (volume : Measure (ℝ × Torus2)) (Prod.fst ⁻¹' Ioc (0 : ℝ) b) ≠ ∞ := by
  have he : (Prod.fst ⁻¹' Ioc (0 : ℝ) b : Set (ℝ × Torus2)) =
      Ioc (0 : ℝ) b ×ˢ (univ : Set Torus2) := by
    ext z
    simp
  rw [he, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

variable {Y Ω : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  {W : Ω → ℝ → TestDual Y}

/-- Testing a measurable vector integral with continuous closed kernel rows
commutes with the same cylindrical Wiener integral. The resulting scalar row
is the spatial integral of the adjoint applied to the test function. -/
theorem IsCylindricalWiener.exists_test_row_of_continuous_closedKernelRows
    (hW : IsCylindricalWiener 𝓕 P W) {b : ℝ≥0}
    (J : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    (hJCont : ContinuousOn (fun p : Torus2 × (ℝ × Torus2) => J p.1 p.2.1 p.2.2)
      (Prod.snd ⁻¹' (Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ))))
    (M : ℝ≥0) (hM : ∀ s ∈ Ioc (0 : ℝ) (b : ℝ), ∀ x y, ‖J x s y‖ ≤ (M : ℝ))
    (F : Torus2 → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (hF : ∀ j, Continuous (fun x => F x j))
    (hFRep : ∀ x j, (F x j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (J x) j 0 b)
    {X : Torus2 × Ω → Y} (hX : Measurable X)
    (hVersion : ∀ x, (fun ω => X (x, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F x))
    (φ : C(Torus2, Y)) :
    ∃ G : cylindricalIntervalClosure Y,
      Integrable (fun p : Torus2 × Ω => inner ℝ (φ p.1) (X p)) (volume.prod P) ∧
      (fun ω => ∫ x, inner ℝ (φ x) (X (x, ω))) =ᵐ[P] (hW.cylindricalIntegration G : Ω → ℝ) ∧
      (G : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalTimeWindow b (fun z => ∫ x : Torus2, (J x z.1 z.2).adjoint (φ x)) ∧
      ∀ p : ℝ, 2 ≤ p →
        eLpNorm (fun ω => ∫ x, inner ℝ (φ x) (X (x, ω))) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (Real.sqrt (p + 2) * ‖G‖) := by
  classical
  let μ : Measure (ℝ × Torus2) := volume
  let ν : Measure Torus2 := volume
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ)
  let : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  let : CompleteSpace (cylindricalIntervalClosure Y) :=
    (cylindricalIntervalSteps Y).isClosed_topologicalClosure.completeSpace_coe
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
  have hRcont : ContinuousOn (fun p : Torus2 × (ℝ × Torus2) =>
      (J p.1 p.2.1 p.2.2).adjoint (φ p.1)) (Prod.snd ⁻¹' D) :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp_continuousOn hJCont).clm_apply
      (φ.continuous.comp continuous_fst).continuousOn
  have hRmeas : Measurable R :=
    hRcont.measurable_piecewise continuousOn_const (hD.preimage measurable_snd)
  have hFin : (ν.prod μ) (univ ×ˢ D) ≠ ∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (testedKernel_window_measure_ne_top b)
  have hR0 (p : Torus2 × (ℝ × Torus2)) (hp : p.2 ∉ D) : R p = 0 := indicator_of_notMem hp _
  have hRBound (p : Torus2 × (ℝ × Torus2)) : ‖R p‖ ≤ (M : ℝ) * ‖φ‖ := by
    by_cases hp : p.2 ∈ D
    · have hr : p.2.1 ∈ Ioc (0 : ℝ) (b : ℝ) := hp
      rw [show R p = (J p.1 p.2.1 p.2.2).adjoint (φ p.1) from indicator_of_mem hp _]
      refine ((J p.1 p.2.1 p.2.2).adjoint.le_opNorm _).trans ?_
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul (hM p.2.1 hr p.1 p.2.2) (φ.norm_coe_le_norm p.1)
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
      (J x z.1 z.2).adjoint (φ x)) := by
    refine (ae_integral_cylindricalIntervalClosure hEInt hRInt
      (Eventually.of_forall hERep)).trans (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ D
    · change (∫ x, R (x, z) ∂ν) = (D.indicator _) z
      rw [indicator_of_mem hz]
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      simp only [R, indicator_of_mem hz]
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

end YangMillsGlobal
