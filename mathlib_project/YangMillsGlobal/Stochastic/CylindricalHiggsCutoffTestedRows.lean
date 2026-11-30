/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalCutoffResponse
public import YangMillsGlobal.Stochastic.CylindricalHiggsTestedRows

import YangMillsGlobal.Heat.CovariantLpContraction
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Stochastic.CylindricalDyadicReconstruction
import YangMillsGlobal.Stochastic.CylindricalHiggsLagBandClosedSlab
import YangMillsGlobal.Stochastic.CylindricalSlabClosure

/-! # The cutoff and uncut spatially tested Higgs rows -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {w : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}

/-- The tested cutoff and uncut Higgs rows belong to the original
cylindrical domain, and removing the cutoff has squared Wiener error of
order `ε²`, uniformly over spatial tests in the supremum norm. -/
theorem IsInitialClassFlow.exists_testedCutoffHiggsResponse_uniform_tendsto
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    {b : ℝ≥0} (hbT : (b : ℝ) ≤ T)
    {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hK : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hW : IsCylindricalWiener 𝓕 P w)
    (φ : C(Torus2, V)) :
    let R := covariantSpatialTestedRow K b ⇑φ
    ∃ (G : ℝ → cylindricalIntervalClosure V) (J : cylindricalIntervalClosure V),
      (∀ ε, 0 < ε → (G ε : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalTimeWindow b (fun z => rhoEps ρ ε ((b : ℝ) - z.1) •
          ∫ x : Torus2, (K z.1 z.2 b x).adjoint (φ x))) ∧
      (J : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume] R ∧
      (∀ ε, 0 < ε →
        ‖hW.noiseHiggs.cylindricalIntegration (G ε) - hW.noiseHiggs.cylindricalIntegration J‖ ^ 2 ≤
          ‖φ‖ ^ 2 * (2 * ε ^ 2 * (volume : Measure Torus2).real univ)) ∧
      Tendsto (fun ε => hW.noiseHiggs.cylindricalIntegration (G ε))
        (𝓝[>] (0 : ℝ)) (𝓝 (hW.noiseHiggs.cylindricalIntegration J)) := by
  classical
  intro R
  let μ : Measure (ℝ × Torus2) := volume
  let A : Set (ℝ × Torus2) := Ioo (0 : ℝ) (b : ℝ) ×ˢ (univ : Set Torus2)
  have hB (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) T) : ContDiff ℝ 1 (B r ∘ torusProj) := by
    have hf : ContDiff ℝ 1 (fun x : Fin 2 → ℝ => (r, x)) := contDiff_const.prodMk contDiff_id
    exact contDiffOn_univ.mp ((hI.1.2.1.1.of_le (by simp)).comp hf.contDiffOn
      (fun _ _ => ⟨hr, mem_univ _⟩))
  have hTest (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) (b : ℝ)) (y : Torus2) :
      ‖∫ x : Torus2, (K r y b x).adjoint (φ x)‖ ≤ ‖φ‖ := by
    have hh := norm_integral_adjoint_covariantHeatKernel_apply_le (sub_pos.2 hr.2)
      (G := 1) zero_le_one y (fun x => K r y b x) φ (fun x => by
        rw [one_mul]
        exact Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew _ S.inner_rhoStar_left
          hK hr.1 hr.2 hbT (fun s hs => hB s ⟨hr.1.trans hs.1, hs.2.le.trans hbT⟩) y x)
    simpa only [one_mul] using hh
  have hR : MemLp R 2 μ := memLp_two_covariantSpatialTestedRow hbT hK.1 φ.continuous hTest
  have hRzero (z : ℝ × Torus2) (hz : z ∉ A) : R z = 0 := indicator_of_notMem hz _
  have hRbound (z : ℝ × Torus2) : ‖R z‖ ≤ ‖φ‖ := by
    by_cases hz : z ∈ A
    · rw [show R z = _ from indicator_of_mem hz _]
      exact hTest z.1 hz.1 z.2
    · rw [hRzero z hz, norm_zero]
      exact norm_nonneg _
  let cut (ε : ℝ) := cylindricalTimeWindow b (fun z => rhoEps ρ ε ((b : ℝ) - z.1) •
    ∫ x : Torus2, (K z.1 z.2 b x).adjoint (φ x))
  have hcutEq (ε : ℝ) (hε : 0 < ε) (z : ℝ × Torus2) :
      cut ε z = rhoEps ρ ε ((b : ℝ) - z.1) • R z := by
    have he := congrFun (cutoffTestedRow_sub_covariantSpatialTestedRow hρ hε b K ⇑φ) z
    change cut ε z - R z = cylindricalTimeWindow b
      (fun p => (rhoEps ρ ε ((b : ℝ) - p.1) - 1) • R p) z at he
    by_cases hz : z.1 ∈ Ioc (0 : ℝ) (b : ℝ)
    · have hz' : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ) := hz
      rw [show cylindricalTimeWindow b _ z = _ from indicator_of_mem hz' _,
        sub_smul, one_smul] at he
      simpa only [sub_add_cancel] using congrArg (fun v => v + R z) he
    · have hRz := hRzero z (fun h => hz ⟨h.1.1, h.1.2.le⟩)
      rw [hRz, smul_zero]
      exact indicator_of_notMem
        (show z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ) from hz) _
  have hExist (ε : ℝ) (hε : 0 < ε) : ∃ g : cylindricalIntervalClosure V,
      (g : Lp V 2 μ) =ᵐ[μ] cut ε := by
    have hWeight : Continuous (fun z : ℝ × Torus2 => rhoEps ρ ε ((b : ℝ) - z.1)) :=
      hρ.1.continuous.comp (continuous_const.mul (continuous_const.sub continuous_fst))
    have hMeas : AEStronglyMeasurable (cut ε) μ :=
      (hWeight.aestronglyMeasurable.smul hR.aestronglyMeasurable).congr
        (ae_of_all _ fun z => (hcutEq ε hε z).symm)
    have hcut : MemLp (cut ε) 2 μ := hR.norm.mono' hMeas (ae_of_all _ fun z => by
      by_cases hz : z ∈ A
      · rw [hcutEq ε hε z, norm_smul, Real.norm_eq_abs]
        have hρz := rhoEps_mem_Icc_of_nonneg_lag hρ (ε := ε) (sub_nonneg.mpr hz.1.2.le)
        rw [abs_of_nonneg hρz.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hρz.2
      · rw [hcutEq ε hε z, hRzero z hz, smul_zero, norm_zero])
    let g : cylindricalIntervalClosure V :=
      ⟨hcut.toLp _, mem_cylindricalIntervalClosure_of_memLp_slab (b : ℝ) hcut
        (fun z hz => indicator_of_notMem
          (show z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ) from hz) _)⟩
    exact ⟨g, hcut.coeFn_toLp⟩
  choose! G hG using hExist
  let C := ‖φ‖ ^ 2 * (2 * (volume : Measure Torus2).real univ)
  have hest (ε : ℝ) (hε : 0 < ε) : (∫ z, ‖cut ε z - R z‖ ^ 2) ≤ C * ε ^ 2 := by
    have hh := integral_sq_norm_testedLinearCutoff_sub_one_le hρ hε (norm_nonneg φ) b R
      (fun z _ => hRbound z)
    rw [← cutoffTestedRow_sub_covariantSpatialTestedRow hρ hε b K ⇑φ] at hh
    exact hh.trans_eq (by dsimp only [C]; ring)
  obtain ⟨J, hJ, hRate, hLim⟩ :=
    hW.noiseHiggs.exists_closure_input_tendsto_of_sq_error hR G C hG hest
  refine ⟨G, J, hG, ?_, fun ε hε => (hRate ε hε).trans_eq (by dsimp only [C]; ring), ?_⟩
  · rw [hJ]
    exact hR.coeFn_toLp
  · apply tendsto_iff_norm_sub_tendsto_zero.2
    have hh := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hLim
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hh


variable [MeasurableSpace V] [BorelSpace V]

/-- A test of any actual dyadic Higgs cutoff is the Wiener integral of
its exact tested adjoint row. The proof sums the physical lag bands
on the original noise and identifies the tested finite reconstruction. -/
theorem IsInitialClassFlow.exists_test_row_of_dyadicCutoffHiggs_version
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B) (hT : T ≤ 1)
    {b : ℝ≥0} (hb : 0 < b) (hbT : (b : ℝ) ≤ T)
    {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hK : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ01 : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (hPart : ∀ u ∈ Ioc (0 : ℝ) 1, (∑' j : ℕ, χ (((2 : ℝ) ^ j) ^ 2 * u)) = 1)
    (k : ℕ) (hW : IsCylindricalWiener 𝓕 P w) {U : Torus2 × Ω → V} (hU : Measurable U)
    (hLim : ∀ x : Torus2, ∀ᵐ ω ∂P, Tendsto
      (fun s => noisePathIntegral (fun r => noiseHiggs (w ω r))
        (fun s y => rhoEps ρ ((1 / 2 : ℝ) ^ k) ((b : ℝ) - s) • K s y b x) s b)
      (𝓝[>] (0 : ℝ)) (𝓝 (U (x, ω)))) (φ : C(Torus2, V)) :
    ∃ G : cylindricalIntervalClosure V,
      (fun ω => ∫ x, inner ℝ (φ x) (U (x, ω))) =ᵐ[P]
        (hW.noiseHiggs.cylindricalIntegration G : Ω → ℝ) ∧
      (G : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalTimeWindow b (fun z => rhoEps ρ ((1 / 2 : ℝ) ^ k) ((b : ℝ) - z.1) •
          ∫ x : Torus2, (K z.1 z.2 b x).adjoint (φ x)) := by
  classical
  let ε := (1 / 2 : ℝ) ^ k
  let I := Finset.range (k + 2)
  let JL (j : ℕ) := lagLocalizedCovariantHeatKernel K ρ χ ε ((2 : ℝ) ^ j) b
  have hb₀ : 0 < (b : ℝ) := NNReal.coe_pos.mpr hb
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hBand (j : ℕ) : ∃ Y : Torus2 × Ω → V,
      Measurable Y ∧ ∀ x : Torus2, ∀ᵐ ω ∂P,
        Tendsto (fun s => noisePathIntegral (fun r => noiseHiggs (w ω r)) (JL j x) s b)
          (𝓝[>] (0 : ℝ)) (𝓝 (Y (x, ω))) := by
    obtain ⟨Y, hY, _, hYL⟩ := hI.exists_sampleContinuous_slab_lagLocalizedHiggs
      hT hb₀ le_rfl hbT hK hρ hχ hχ01 hSupp hε (show 0 < (2 : ℝ) ^ j by positivity) hW
    let t : Icc (b : ℝ) (b : ℝ) := ⟨b, le_rfl, le_rfl⟩
    exact ⟨fun p => Y ((t, p.1), p.2),
      hY.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd),
      fun x => hYL (t, x)⟩
  choose Y hYm hYL using hBand
  let Z (p : Torus2 × Ω) := ∑ j ∈ I, Y j p
  have hZ : Measurable Z := I.measurable_sum (fun j _ => hYm j)
  have hSame (x : Torus2) : ∀ᵐ ω ∂P, U (x, ω) = Z (x, ω) := by
    have hh := hW.noiseHiggs.ae_tendsto_noisePathIntegral_dyadic_reconstruction hT
      (show IsFundamentalSolOn _ T K from hK) hρ hχ hSupp hPart k ⟨hb₀, hbT⟩ x
      (fun j ω => Y j (x, ω)) (fun j _ => hYL j x)
    filter_upwards [hLim x, hh] with ω hUω hZω
    exact tendsto_nhds_unique hUω hZω
  have hSpatial : ∀ᵐ ω ∂P, ∀ᵐ x ∂(volume : Measure Torus2), U (x, ω) = Z (x, ω) :=
    (Measure.ae_ae_comm (p := fun x ω => U (x, ω) = Z (x, ω))
      (measurableSet_eq_fun hU hZ)).1 (ae_of_all _ hSame)
  have hTest (j : ℕ) := hI.exists_test_row_of_lagLocalizedHiggs_version
    hT hb hbT hK hρ hχ hχ01 hSupp (show 0 < (2 : ℝ) ^ j by positivity) hW (hYm j) (hYL j) φ
  choose g hInt hEq hRow _hMom using hTest
  let G : cylindricalIntervalClosure V := ∑ j ∈ I, g j
  let μ : Measure (ℝ × Torus2) := volume
  let R (j : ℕ) := cylindricalTimeWindow b (fun z => ∫ x : Torus2, (JL j x z.1 z.2).adjoint (φ x))
  have hWiener : (fun ω => ∫ x, inner ℝ (φ x) (U (x, ω))) =ᵐ[P]
      (hW.noiseHiggs.cylindricalIntegration G : Ω → ℝ) := by
    have hSumLp : (hW.noiseHiggs.cylindricalIntegration G : Ω → ℝ) =ᵐ[P]
        fun ω => ∑ j ∈ I, hW.noiseHiggs.cylindricalIntegration (g j) ω := by
      dsimp only [G]
      rw [map_sum]
      exact Lp.coeFn_fun_finsetSum I _
    filter_upwards [hSpatial, ae_all_iff.2 fun j => (hInt j).prod_left_ae,
      ae_all_iff.2 hEq, hSumLp] with ω hSp hIntω hEqω hSumω
    calc
      (∫ x, inner ℝ (φ x) (U (x, ω))) = ∫ x, inner ℝ (φ x) (Z (x, ω)) :=
        integral_congr_ae (hSp.mono fun x hx => congrArg (inner ℝ (φ x)) hx)
      _ = ∫ x : Torus2, ∑ j ∈ I, inner ℝ (φ x) (Y j (x, ω)) := by
        simp only [Z, inner_sum]
      _ = ∑ j ∈ I, ∫ x, inner ℝ (φ x) (Y j (x, ω)) :=
        integral_finsetSum _ (fun j _ => hIntω j)
      _ = _ := (Finset.sum_congr rfl (fun j _ => hEqω j)).trans hSumω.symm
  refine ⟨G, hWiener, ?_⟩
  have hRowG : ((G : Lp V 2 μ) : ℝ × Torus2 → V) =ᵐ[μ] fun z => ∑ j ∈ I, R j z := by
    have hCoe : (G : Lp V 2 μ) = ∑ j ∈ I, (g j : Lp V 2 μ) :=
      map_sum (cylindricalIntervalClosure V).subtype ..
    rw [hCoe]
    filter_upwards [Lp.coeFn_fun_finsetSum I (fun j => (g j : Lp V 2 μ)),
      ae_all_iff.2 hRow] with z hSum hR
    exact hSum.trans (Finset.sum_congr rfl (fun j _ => hR j))
  refine hRowG.trans (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ)
  · have hs : z.1 ∈ Ioc (0 : ℝ) (b : ℝ) := hz
    have hlag : (b : ℝ) - z.1 ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.2 hs.2, (sub_le_self _ hs.1.le).trans (hbT.trans hT)⟩
    simp only [R, cylindricalTimeWindow, indicator_of_mem hz]
    rcases hs.2.lt_or_eq with hlt | heq
    · have hKc : Continuous (fun x : Torus2 => K z.1 z.2 b x) :=
        (Proofs.continuous_fundamentalSol_spatial_pair_lp
          (show IsFundamentalSolOn _ T K from hK) hs.1 hlt hbT).comp
          (continuous_const.prodMk continuous_id)
      have hJLc (j : ℕ) : Continuous (fun x : Torus2 => JL j x z.1 z.2) := by
        simp only [JL, lagLocalizedCovariantHeatKernel]
        exact (continuous_const (y :=
          rhoEps ρ ε ((b : ℝ) - z.1) * χ (((2 : ℝ) ^ j) ^ 2 * ((b : ℝ) - z.1)))).smul hKc
      have hIntJ (j : ℕ) : Integrable (fun x : Torus2 => (JL j x z.1 z.2).adjoint (φ x)) :=
        (((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp (hJLc j)).clm_apply
          φ.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
      rw [← integral_finsetSum _ (fun j _ => hIntJ j), ← integral_smul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change (∑ j ∈ I, (JL j x z.1 z.2).adjoint (φ x)) =
        rhoEps ρ ε ((b : ℝ) - z.1) • (K z.1 z.2 b x).adjoint (φ x)
      rw [← sum_apply, ← map_sum]
      have hSum := sum_dyadic_lagLocalizedCovariantHeatKernel K hρ hSupp hPart k hlag x z.2
      change (∑ j ∈ I, JL j x z.1 z.2).adjoint (φ x) = _
      rw [hSum]
      simp only [ε, map_smulₛₗ, starRingEnd_apply, star_trivial, smul_apply]
    · have h0 : (b : ℝ) - z.1 = 0 := sub_eq_zero.mpr heq.symm
      have hρ0 : rhoEps ρ ε 0 = 0 :=
        rhoEps_eq_zero_of_mem_Icc_lag hρ hε ⟨le_rfl, sq_nonneg _⟩
      have hρ0' : rhoEps ρ ((1 / 2 : ℝ) ^ k) 0 = 0 := hρ0
      simp only [JL, lagLocalizedCovariantHeatKernel, h0, hρ0, hρ0', zero_mul, zero_smul,
        map_zero, zero_apply, integral_zero, Finset.sum_const_zero]
  · simp only [R, cylindricalTimeWindow, indicator_of_notMem hz, Finset.sum_const_zero]

end YangMillsGlobal

end
