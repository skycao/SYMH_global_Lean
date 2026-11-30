/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.DerivativeDuhamelBandMoments

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Stochastic.CylindricalKernelMeasurability
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

/-!
# Closed cylindrical rows for a differentiated Duhamel band

The inner cylindrical tests are integrated in their closed step space.
This keeps the stochastic integral on the same Wiener process.
-/

public section

open ENNReal Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace YangMillsGlobal

section Integral

variable {Y A Z : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [MeasurableSpace A] [MeasurableSpace Z] {η : Measure A} {μ : Measure Z}
  [SFinite η] [SigmaFinite μ]

private theorem ae_integral_eq_integral_Lp_two
    {F : A → Lp Y 2 μ} (hF : Integrable F η)
    {K : A × Z → Y} (hK : Integrable K (η.prod μ))
    (hrep : ∀ᵐ a ∂η, (fun z => K (a, z)) =ᵐ[μ] F a) :
    (fun z => ∫ a, K (a, z) ∂η) =ᵐ[μ] ((∫ a, F a ∂η : Lp Y 2 μ) : Z → Y) := by
  let G : Lp Y 2 μ := ∫ a, F a ∂η
  have hInt := hK.integral_prod_right
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => hInt.integrableOn)
    (fun _ _ hs => integrableOn_Lp_of_measure_ne_top G (by norm_num) hs.ne)
  intro s hs hsFin
  let ν := μ.restrict s
  have hK' : Integrable K (η.prod ν) :=
    hK.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  rw [← integral_integral_swap (f := fun a z => K (a, z)) hK']
  apply ext_inner_left ℝ
  intro v
  let c : Lp Y 2 μ := indicatorConstLp 2 hs hsFin.ne v
  rw [← integral_inner hK'.integral_prod_left v]
  calc
    _ = ∫ a, inner ℝ c (F a) ∂η := by
      apply integral_congr_ae
      filter_upwards [hrep] with a ha
      rw [integral_congr_ae (ha.filter_mono ae_restrict_le),
        L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ hs hsFin.ne]
    _ = inner ℝ c G := integral_inner hF c
    _ = _ := L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ hs hsFin.ne v G

end Integral

section ClosedRows

variable {Y A : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace A] {η : Measure A} [SFinite η]

/-- A Bochner integral of closed cylindrical tests represents the integral
of their time-space representatives. -/
theorem ae_integral_cylindricalIntervalClosure
    {F : A → cylindricalIntervalClosure Y} (hF : Integrable F η)
    {K : A × (ℝ × Torus2) → Y} (hK : Integrable K (η.prod volume))
    (hrep : ∀ᵐ a ∂η, (fun z => K (a, z)) =ᵐ[volume]
      (F a : Lp Y 2 (volume : Measure (ℝ × Torus2)))) :
    ((∫ a, F a ∂η : cylindricalIntervalClosure Y) :
      Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      (fun z => ∫ a, K (a, z) ∂η) := by
  let C := cylindricalIntervalClosure Y
  have : CompleteSpace C :=
    (cylindricalIntervalSteps Y).isClosed_topologicalClosure.completeSpace_coe
  change C.subtypeL (∫ a, F a ∂η) =ᵐ[volume] _
  rw [← C.subtypeL.integral_comp_comm hF]
  exact (ae_integral_eq_integral_Lp_two (C.subtypeL.integrable_comp hF) hK hrep).symm

end ClosedRows

section ProductIntegrability

variable {A Z Y : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
  [CompactSpace A] [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
  [SecondCountableTopology Z]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]
  {η : Measure A} [IsFiniteMeasure η] {μ : Measure Z} [SFinite μ]

private theorem integrable_indicator_operatorAdjoint_apply
    {D : Set Z} (hD : MeasurableSet D) (hFin : μ D ≠ ∞)
    {K : A × Z → Y →L[ℝ] Y} (hK : ContinuousOn K (Prod.snd ⁻¹' D))
    {v : A → Y} (hv : Continuous v)
    {C : ℝ} (hC : 0 ≤ C) (hNorm : ∀ a : A × Z, a.2 ∈ D → ‖K a‖ ≤ C) :
    Integrable (fun a : A × Z => D.indicator (fun z => (K (a.1, z)).adjoint (v a.1)) a.2)
      (η.prod μ) := by
  classical
  let R (a : A × Z) := D.indicator (fun z => (K (a.1, z)).adjoint (v a.1)) a.2
  have hRcont : ContinuousOn (fun a : A × Z => (K a).adjoint (v a.1)) (Prod.snd ⁻¹' D) :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp_continuousOn hK).clm_apply
      (hv.comp continuous_fst).continuousOn
  have hRmeas : Measurable R :=
    hRcont.measurable_piecewise continuousOn_const (hD.preimage measurable_snd)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  have hR₀ (a : A × Z) (ha : a.2 ∉ D) : R a = 0 := indicator_of_notMem ha _
  have hfin : (η.prod μ) (univ ×ˢ D) ≠ ∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) hFin
  have hnorm (a : A × Z) : ‖R a‖ ≤ C * max B 0 := by
    by_cases ha : a.2 ∈ D
    · rw [show R a = (K a).adjoint (v a.1) from indicator_of_mem ha _]
      refine ((K a).adjoint.le_opNorm _).trans ?_
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul (hNorm a ha) ((hB _ (mem_univ _)).trans (le_max_left _ _))
        (norm_nonneg _) hC
    · rw [hR₀ a ha, norm_zero]
      exact mul_nonneg hC (le_max_right _ _)
  have hi := (integrableOn_const (C := C * max B 0) hfin).mono'
    (hRmeas.aestronglyMeasurable (μ := (η.prod μ).restrict (univ ×ˢ D))) (ae_of_all _ hnorm)
  exact IntegrableOn.integrable_of_forall_notMem_eq_zero hi
    (fun a ha => hR₀ a (fun hz => ha ⟨mem_univ _, hz⟩))

end ProductIntegrability

section Continuity

variable {Y A Z : Type*} [NormedAddCommGroup Y] [TopologicalSpace A] [FirstCountableTopology A]
  [MeasurableSpace Z] {μ : Measure Z}

private theorem continuous_Lp_two_of_bounded_representatives
    (F : A → Lp Y 2 μ) (R : A → Z → Y)
    (hrep : ∀ a, ⇑(F a) =ᵐ[μ] R a)
    (hcont : ∀ z, Continuous (fun a => R a z))
    {D : Set Z} (hD : MeasurableSet D) (hFin : μ D ≠ ∞)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ a z, ‖R a z‖ ≤ C)
    (hzero : ∀ a z, z ∉ D → R a z = 0) : Continuous F := by
  apply continuous_iff_continuousAt.2
  intro a
  change Tendsto F (𝓝 a) (𝓝 (F a))
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm' F (F a)]
  let G (b : A) (z : Z) := ‖R b z - R a z‖ₑ ^ (2 : ℕ)
  let bound := D.indicator (fun _ => ENNReal.ofReal ((2 * C) ^ 2))
  have hMem (b : A) : AEStronglyMeasurable (R b - R a) μ :=
    ((Lp.aestronglyMeasurable (F b)).congr (hrep b)).sub
      ((Lp.aestronglyMeasurable (F a)).congr (hrep a))
  have h₀ : (∫⁻ z, bound z ∂μ) ≠ ∞ := by
    rw [lintegral_indicator_const hD]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFin
  have hpow (x : ℝ≥0∞) : x ^ (2 : ℝ) = x ^ (2 : ℕ) := by
    exact_mod_cast ENNReal.rpow_natCast x 2
  have hlim : Tendsto (fun b => ∫⁻ z, G b z ∂μ) (𝓝 a) (𝓝 0) := by
    rw [← lintegral_zero (α := Z) (μ := μ)]
    apply tendsto_lintegral_filter_of_dominated_convergence' bound ?_ ?_ h₀ ?_
    · exact Eventually.of_forall fun b =>
        (show AEMeasurable (fun z => ‖(R b - R a) z‖ₑ) μ from (hMem b).enorm).pow_const _
    · refine Eventually.of_forall fun b => ae_of_all _ fun z => ?_
      by_cases hz : z ∈ D
      · change ‖R b z - R a z‖ₑ ^ (2 : ℕ) ≤ D.indicator
          (fun _ => ENNReal.ofReal ((2 * C) ^ 2)) z
        rw [indicator_of_mem hz, ENNReal.ofReal_pow (by positivity)]
        refine pow_le_pow_left' (b := ENNReal.ofReal (2 * C)) ?_ 2
        rw [← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        exact (norm_sub_le _ _).trans (by linarith only [hbound b z, hbound a z])
      · simp only [G, hzero b z hz, hzero a z hz, sub_zero, enorm_zero,
          zero_pow (by decide : (2 : ℕ) ≠ 0), zero_le]
    · refine ae_of_all _ fun z => ?_
      have hc : Continuous (fun b : A => ‖R b z - R a z‖ₑ ^ (2 : ℝ)) :=
        (ENNReal.continuous_rpow_const (y := (2 : ℝ))).comp
          ((hcont z).sub (continuous_const (y := R a z))).enorm
      simpa only [G, sub_self, enorm_zero, hpow,
        zero_pow (by decide : (2 : ℕ) ≠ 0)] using hc.tendsto a
  have hnorm (b : A) :
      eLpNorm (⇑(F b) - ⇑(F a)) 2 μ = (∫⁻ z, G b z ∂μ) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_congr_ae ((hrep b).sub (hrep a)),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) (hMem b),
      ENNReal.toReal_ofNat]
    simp only [G, Pi.sub_apply, hpow]
  simp_rw [hnorm]
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
    (((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hlim)

end Continuity

section InnerKernel

open Proofs

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

private theorem continuousOn_fundamentalSol_timeSpace
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T : ℝ}
    {q : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hq : IsFundamentalSolOn L T q) :
    ContinuousOn (fun z : (ℝ × Torus2) × (ℝ × Torus2) => q z.1.1 z.1.2 z.2.1 z.2.2)
      {z | 0 < z.1.1 ∧ z.1.1 < z.2.1 ∧ z.2.1 ≤ T} := by
  let P : ℝ × (Fin 2 → ℝ) → ℝ × Torus2 := Prod.map id torusProj
  have hP : IsOpenQuotientMap P := IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
  let D : Set ((ℝ × Torus2) × (ℝ × Torus2)) :=
    {z | 0 < z.1.1 ∧ z.1.1 < z.2.1 ∧ z.2.1 ≤ T}
  rw [continuousOn_iff_continuous_domRestrict]
  apply ((hP.prodMap hP).restrictPreimage D).continuous_comp_iff.mp
  let R (z : (ℝ × (Fin 2 → ℝ)) × (ℝ × (Fin 2 → ℝ))) :
    ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) := (z.1.1, z.1.2, z.2.1, z.2.2)
  have hR : Continuous R := (continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  exact hq.1.continuousOn.comp_continuous (hR.comp continuous_subtype_val)
    (fun z => z.property)

private theorem continuousOn_lagLocalizedKernel_source_pos
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T : ℝ}
    {q : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hq : IsFundamentalSolOn L T q)
    {ρ χ : ℝ → ℝ} (hρ : Continuous ρ) (hχ : Continuous χ)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {N : ℝ} (hN : 0 < N) :
    ContinuousOn (fun z : (Icc (0 : ℝ) T × Torus2) × (ℝ × Torus2) =>
      lagLocalizedCovariantHeatKernel q ρ χ ε N z.1.1 z.1.2 z.2.1 z.2.2)
      {z | 0 < z.2.1} := by
  let X := (Icc (0 : ℝ) T × Torus2) × (ℝ × Torus2)
  let lag (z : X) := (z.1.1 : ℝ) - z.2.1
  let δ := (N ^ 2)⁻¹ / 32
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ' : N ^ 2 * δ = 1 / 32 := by
    dsimp only [δ]
    rw [← mul_div_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hN.ne')]
  let U : Set X := {z | 0 < z.2.1} ∩ lag ⁻¹' Ioi 0
  let V : Set X := lag ⁻¹' Iio δ
  have hl : Continuous lag :=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).sub
      (continuous_fst.comp continuous_snd)
  have hU : IsOpen U := (isOpen_lt continuous_const
    (continuous_fst.comp continuous_snd)).inter (isOpen_Ioi.preimage hl)
  have hV : IsOpen V := isOpen_Iio.preimage hl
  let G (z : X) := lagLocalizedCovariantHeatKernel q ρ χ ε N z.1.1 z.1.2 z.2.1 z.2.2
  have hq' : ContinuousOn (fun z : X => q z.2.1 z.2.2 z.1.1 z.1.2) U := by
    let R (z : X) : (ℝ × Torus2) × (ℝ × Torus2) := (z.2, z.1.1, z.1.2)
    have hR : Continuous R := continuous_snd.prodMk
      ((continuous_subtype_val.prodMap continuous_id).comp continuous_fst)
    exact (continuousOn_fundamentalSol_timeSpace hq).comp hR.continuousOn
      (fun z hz => ⟨hz.1, sub_pos.1 hz.2, z.1.1.2.2⟩)
  have hCoeff : Continuous (fun z : X => rhoEps ρ ε (lag z) * χ (N ^ 2 * lag z)) :=
    ((hρ.comp (continuous_const.mul continuous_id)).comp hl).mul
      (hχ.comp (continuous_const.mul hl))
  have h₁ : ContinuousOn G U := hCoeff.continuousOn.smul hq'
  have h₂ : ContinuousOn G V := by
    refine (continuousOn_const (c := (0 : Y →L[ℝ] Y))).congr ?_
    intro z hz
    exact lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem q hSupp ρ ε N
      z.1.1 z.1.2 z.2.1 z.2.2 (fun h => by
        have hineq := mul_lt_mul_of_pos_left (show lag z < δ from hz) (pow_pos hN 2)
        rw [hδ'] at hineq
        exact (not_le_of_gt (hineq.trans (by norm_num))) h.1)
  exact (h₁.union_of_isOpen h₂ hU hV).mono (fun z hz => by
    by_cases h : 0 < lag z
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ((le_of_not_gt h).trans_lt hδ))

end InnerKernel

section CurvatureRows

open Proofs

variable {n : ℕ} {𝔤 V : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

private theorem exists_uniform_norm_lagLocalizedCurvatureKernel
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {N : ℝ} (hN : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Icc (0 : ℝ) T × Torus2) (z : ℝ × Torus2), 0 < z.1 →
      ‖lagLocalizedCovariantHeatKernel q ρ χ ε N a.1 a.2 z.1 z.2‖ ≤ C := by
  obtain ⟨_, hInt, _⟩ := hI.exists_integral_curvatureSup_le hκ
  obtain ⟨C, hC, hHeat⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  let L := 2 * ‖S.bracket.toContinuousBilinearMap‖
  let G := Real.exp (L * ∫ r in 0..T, ⨆ y : Torus2, ‖curvature S (B r) y 0 1‖)
  refine ⟨G * (C * (16 * N ^ 2)), mul_nonneg (Real.exp_pos _).le (by positivity), ?_⟩
  intro a z hz
  let d := (a.1 : ℝ) - z.1
  by_cases hband : N ^ 2 * d ∈ Icc (1 / 16 : ℝ) 16
  · have hd : 0 < d := by
      by_contra! hd
      exact (not_le_of_gt (show (0 : ℝ) < 1 / 16 by norm_num))
        (hband.1.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hd))
    have hs := sub_pos.1 hd
    have hGrowth :
        Real.exp (L * ∫ r in z.1..a.1, ⨆ y : Torus2, ‖curvature S (B r) y 0 1‖) ≤ G :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_interval hz.le hs.le a.1.2.2
          (ae_of_all _ fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) hInt)
        (by dsimp only [L]; positivity))
    have hd₁ : d ≤ 1 := (sub_le_self _ hz.le).trans (a.1.2.2.trans hT)
    have hInv : 1 / d ≤ 16 * N ^ 2 := (div_le_iff₀ hd).2 (by nlinarith only [hband.1])
    have hFlat : torusHeatKernel d (a.2 - z.2) ≤ C * (16 * N ^ 2) := calc
      _ ≤ C * Real.exp (-‖a.2 - z.2‖ ^ 2 / (8 * d)) / d := hHeat hd hd₁ _
      _ ≤ C / d := div_le_div_of_nonneg_right
        (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.2
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))) hd.le
      _ = C * (1 / d) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hInv hC.le
    have hr : rhoEps ρ ε d ∈ Icc (0 : ℝ) 1 :=
      hρ.2.1 _ (by rw [zpow_neg, zpow_ofNat]; exact mul_nonneg (inv_nonneg.2 (sq_nonneg ε)) hd.le)
    have hc := hχ (N ^ 2 * d) (mul_nonneg (sq_nonneg _) hd.le)
    have hfactor : rhoEps ρ ε d * χ (N ^ 2 * d) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hr.2 hc.1).trans (by simpa only [one_mul] using hc.2)
    calc
      _ ≤ ‖q z.1 z.2 a.1 a.2‖ := by
        rw [lagLocalizedCovariantHeatKernel, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hr.1 hc.1)]
        exact mul_le_of_le_one_left (norm_nonneg _) hfactor
      _ ≤ _ := (norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel S hI.1.2.1 hq
        hz hs a.1.2.2 z.2 a.2).trans
          (mul_le_mul hGrowth hFlat (torusHeatKernel_pos hd _).le (Real.exp_pos _).le)
  · rw [lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem q hSupp ρ ε N
      a.1 a.2 z.1 z.2 hband, norm_zero]
    exact mul_nonneg (Real.exp_pos _).le (by positivity)

private theorem measurableSet_cylindricalPositiveTimeSlab (T : ℝ) :
    MeasurableSet (Prod.fst ⁻¹' Ioc (0 : ℝ) T : Set (ℝ × Torus2)) :=
  measurableSet_Ioc.preimage measurable_fst

private theorem measure_cylindricalPositiveTimeSlab_ne_top (T : ℝ) :
    (volume : Measure (ℝ × Torus2)) (Prod.fst ⁻¹' Ioc (0 : ℝ) T) ≠ ∞ := by
  have he : (Prod.fst ⁻¹' Ioc (0 : ℝ) T : Set (ℝ × Torus2)) =
      Ioc (0 : ℝ) T ×ˢ (univ : Set Torus2) := by ext z; simp
  rw [he, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

/-- The checked time-slice inputs of the actual curvature band can be
chosen jointly continuously in the terminal time and torus position. -/
theorem IsInitialClassFlow.exists_continuous_lagLocalizedCurvature_timeSpace_inputs
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {N : ℝ} (hN : 0 < N) :
    ∃ F : (Icc (0 : ℝ) T × Torus2) → Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
        cylindricalIntervalClosure (OneFormVal 𝔤),
      (∀ j, Continuous (fun a => F a j)) ∧
      ∀ a j, (F a j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (lagLocalizedCovariantHeatKernel q ρ χ ε N a.1 a.2) j 0 a.1 := by
  let Y := OneFormVal 𝔤
  let X := Icc (0 : ℝ) T × Torus2
  let K (a : X) := lagLocalizedCovariantHeatKernel q ρ χ ε N a.1 a.2
  choose F _ hF using (fun y =>
    hI.exists_continuous_lagLocalizedCurvature_inputs hκ hT hq hρ hχsmooth hχ hSupp ε hN y)
  refine ⟨fun a => F a.2 a.1, fun j => ?_, fun a j => hF a.2 a.1 j⟩
  obtain ⟨C, hC, hNorm⟩ := exists_uniform_norm_lagLocalizedCurvatureKernel hI hκ hT hq
    hρ hχ hSupp ε hN
  have hCont := continuousOn_lagLocalizedKernel_source_pos hq hρ.1.continuous
    hχsmooth.continuous hSupp ε hN
  let R (a : X) := cylindricalKernelRowOn (K a) j 0 a.1
  have hR (a : X) (z : ℝ × Torus2) (hz : 0 < z.1) :
      R a z = (K a z.1 z.2).adjoint (stdOrthonormalBasis ℝ Y j) := by
    by_cases h : z.1 ≤ (a.1 : ℝ)
    · exact (indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) a.1 from ⟨hz, h⟩)
        _).trans (cylindricalKernelRow_eq_adjoint _ _ _)
    · have he := lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem q hSupp ρ ε N
        a.1 a.2 z.1 z.2 (fun hb => (not_le_of_gt (by norm_num : (0 : ℝ) < 1 / 16))
          (hb.1.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
            (sub_nonpos.2 (le_of_not_ge h)))))
      have hn : z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) a.1 := fun hz => h hz.2
      rw [show R a z = 0 from indicator_of_notMem hn _, show K a z.1 z.2 = 0 from he]
      simp only [map_zero, zero_apply]
  have hR₀ (a : X) (z : ℝ × Torus2) (hz : z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) T) :
      R a z = 0 :=
    indicator_of_notMem (show z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) a.1 from
      fun h => hz ⟨h.1, h.2.trans a.1.2.2⟩) _
  apply continuous_induced_rng.2
  refine continuous_Lp_two_of_bounded_representatives (fun a : X => (F a.2 a.1 j : Lp Y 2 _))
    R (fun a => hF a.2 a.1 j) (fun z => ?_)
    (measurableSet_cylindricalPositiveTimeSlab T) (measure_cylindricalPositiveTimeSlab_ne_top T)
    hC (fun a z => ?_) hR₀
  · by_cases hz : 0 < z.1
    · have hc : Continuous (fun a : X => K a z.1 z.2) :=
        hCont.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => hz)
      refine (((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp hc).clm_apply
        (continuous_const (y := stdOrthonormalBasis ℝ Y j))).congr ?_
      exact fun a => (hR a z hz).symm
    · exact (continuous_const (y := (0 : Y))).congr
        (fun a => (hR₀ a z (fun h => hz h.1)).symm)
  · by_cases hz : 0 < z.1
    · rw [hR a z hz]
      calc
        _ ≤ ‖(K a z.1 z.2).adjoint‖ * ‖stdOrthonormalBasis ℝ Y j‖ :=
          (K a z.1 z.2).adjoint.le_opNorm _
        _ = ‖K a z.1 z.2‖ := by
          rw [ContinuousLinearMap.adjoint.norm_map, (stdOrthonormalBasis ℝ Y).norm_eq_one, mul_one]
        _ ≤ C := hNorm a z hz
    · rw [hR₀ a z (fun h => hz h.1), norm_zero]
      exact hC

end CurvatureRows

section OuterKernel

open Proofs

variable {n : ℕ} {𝔤 V : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- A fixed compact interval contains the intermediate times of the
two lag bands for every positive source time. -/
@[expose] noncomputable def duhamelIntermediateInterval (M N t : ℝ) : Set ℝ :=
  Icc ((N ^ 2)⁻¹ / 16) (t - (M ^ 2)⁻¹ / 16)

private theorem duhamelLagWindow_subset_intermediate
    {M N r t : ℝ} (hM : 0 < M) (hN : 0 < N) (hr : 0 ≤ r) :
    duhamelLagWindow M N r t ⊆ duhamelIntermediateInterval M N t := by
  intro s hs
  have h₁ : (N ^ 2)⁻¹ / 16 ≤ s - r := by
    rw [show (N ^ 2)⁻¹ / 16 = (1 / 16) / N ^ 2 by ring,
      div_le_iff₀ (pow_pos hN 2), mul_comm]
    exact hs.2.1
  have h₂ : (M ^ 2)⁻¹ / 16 ≤ t - s := by
    rw [show (M ^ 2)⁻¹ / 16 = (1 / 16) / M ^ 2 by ring,
      div_le_iff₀ (pow_pos hM 2), mul_comm]
    exact hs.1.1
  exact ⟨by linarith only [h₁, hr], by linarith only [h₂]⟩

private theorem duhamelIntermediateInterval_subset {M N t : ℝ} (hM : 0 < M) (hN : 0 < N) :
    duhamelIntermediateInterval M N t ⊆ Ioo 0 t := by
  intro s hs
  exact ⟨lt_of_lt_of_le (by positivity : 0 < (N ^ 2)⁻¹ / 16) hs.1,
    hs.2.trans_lt (sub_lt_self _ (by positivity : 0 < (M ^ 2)⁻¹ / 16))⟩

/-- The differentiated scalar heat kernel acts diagonally on the
one-form output of the inner curvature band. -/
@[expose] noncomputable def lagLocalizedDuhamelTerminalKernel (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤)
    (p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤)
    (k : Fin 2) (χ : ℝ → ℝ) (M t : ℝ) (x : Torus2) (s : ℝ) (y : Torus2) :
    OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤 :=
  χ (M ^ 2 * (t - s)) • oneFormDiagonalKernel
    (covDTerminalKernel (kernelConnection S.bracket (B t) k) k (p s y t) x)

omit [FiniteDimensional ℝ 𝔤] in
private theorem continuous_oneFormDiagonalKernel :
    Continuous (oneFormDiagonalKernel (E := 𝔤)) := by
  have hLip : LipschitzWith 1 (oneFormDiagonalKernel (E := 𝔤)) := by
    apply LipschitzWith.of_dist_le_mul
    intro A B
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    have hEq : oneFormDiagonalKernel A - oneFormDiagonalKernel B =
        oneFormDiagonalKernel (A - B) := by
      apply ContinuousLinearMap.ext
      intro u
      apply PiLp.ext
      intro i
      change oneFormDiagonalKernel A u i - oneFormDiagonalKernel B u i =
        oneFormDiagonalKernel (A - B) u i
      simp only [oneFormDiagonalKernel_apply, sub_apply]
    rw [hEq]
    exact norm_oneFormDiagonalKernel_le _
  exact hLip.continuous

private theorem continuous_lagLocalizedDuhamelTerminalKernel
    (S : YMHSetting n 𝔤 V) {B : ℝ → Torus2 → OneFormVal 𝔤} {T t : ℝ} (ht : t ≤ T)
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤} (hp : IsCovHeatKernel S.bracket T B p)
    (k : Fin 2) {χ : ℝ → ℝ} (hχ : Continuous χ) (M : ℝ) (x : Torus2)
    {I : Set ℝ} (hI : I ⊆ Ioo 0 t) :
    Continuous (fun a : I × Torus2 =>
      lagLocalizedDuhamelTerminalKernel S B p k χ M t x a.1 a.2) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let E := Fin 2 → ℝ
  let U : Set (ℝ × E × E) := Ioo 0 t ×ˢ univ
  let P (z : ℝ × E × E) := p z.1 (torusProj z.2.1) t (torusProj z.2.2)
  let lift (z : ℝ × E × E) : ℝ × E × ℝ × E := (z.1, z.2.1, t, z.2.2)
  have hlift : ContDiff ℝ (⊤ : ℕ∞) lift :=
    contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd)))
  have hP : ContDiffOn ℝ (⊤ : ℕ∞) P U :=
    hp.1.comp hlift.contDiffOn (fun z hz => ⟨hz.1.1, hz.1.2, ht⟩)
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
  let b : ℝ × E × E := (0, 0, Pi.single k 1)
  let L (z : ℝ × E) : ℝ × E × E := (z.1, z.2, ξ)
  have hL : Continuous L := continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  have hPartial : ContinuousOn
      (fun z : ℝ × E => torusPartial k (p z.1 (torusProj z.2) t) (torusProj ξ))
      (I ×ˢ univ) := by
    have hF := (hP.continuousOn_fderiv_of_isOpen hU (by simp)).comp hL.continuousOn
      (s := I ×ˢ univ) (fun z hz => ⟨hI hz.1, mem_univ _⟩)
    refine (hF.clm_apply (continuousOn_const (c := b))).congr ?_
    intro z hz
    let R (v : E) : ℝ × E × E := (z.1, z.2, v)
    let A : E →L[ℝ] ℝ × E × E :=
      (0 : E →L[ℝ] ℝ).prod ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E))
    have hA : HasFDerivAt R A ξ :=
      (hasFDerivAt_const z.1 ξ).prodMk ((hasFDerivAt_const z.2 ξ).prodMk (hasFDerivAt_id ξ))
    have hzU : R ξ ∈ U := ⟨hI hz.1, mem_univ _⟩
    have hD := ((hP.differentiableOn (by simp) _ hzU).differentiableAt
      (hU.mem_nhds hzU)).hasFDerivAt.comp ξ hA
    change HasFDerivAt (p z.1 (torusProj z.2) t ∘ torusProj) _ ξ at hD
    change torusPartial k (p z.1 (torusProj z.2) t) (torusProj ξ) = fderiv ℝ P (L z) b
    rw [torusPartial_torusProj hD.differentiableAt, hD.fderiv]
    rfl
  have hQ : ContinuousOn (fun z : ℝ × E => p z.1 (torusProj z.2) t (torusProj ξ))
      (I ×ˢ univ) :=
    hP.continuousOn.comp hL.continuousOn (fun z hz => ⟨hI hz.1, mem_univ _⟩)
  have hGrad : Continuous (fun a : I × Torus2 =>
      covDTerminalKernel (kernelConnection S.bracket (B t) k) k (p a.1 a.2 t) (torusProj ξ)) := by
    apply continuous_torusLift_slab (f := fun s y =>
      covDTerminalKernel (kernelConnection S.bracket (B t) k) k (p s y t) (torusProj ξ))
    exact hPartial.add
      ((continuousOn_const (c := kernelConnection S.bracket (B t) k (torusProj ξ))).clm_comp hQ)
  have hc : Continuous (fun a : I × Torus2 => χ (M ^ 2 * (t - (a.1 : ℝ)))) :=
    hχ.comp (continuous_const.mul
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))
  exact hc.smul (continuous_oneFormDiagonalKernel.comp hGrad)

end OuterKernel

section DuhamelRows

open Proofs

variable {n : ℕ} {𝔤 V : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

private theorem isFiniteMeasure_duhamelIntermediateInterval (M N t : ℝ) :
    IsFiniteMeasure ((volume : Measure ℝ).comap
      (Subtype.val : duhamelIntermediateInterval M N t → ℝ)) := by
  constructor
  have hs : MeasurableSet (duhamelIntermediateInterval M N t) := measurableSet_Icc
  rw [comap_subtype_coe_apply hs, image_univ, Subtype.range_coe]
  exact isCompact_Icc.measure_lt_top

/-- Ordinary time-space volume on the compact intermediate window. -/
@[expose] noncomputable def duhamelIntermediateMeasure (M N t : ℝ) :
    Measure (duhamelIntermediateInterval M N t × Torus2) :=
  ((volume : Measure ℝ).comap Subtype.val).prod volume

private theorem continuous_cylindricalVectorTest
    {Y A : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [TopologicalSpace A] {F : A → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y}
    (hF : ∀ j, Continuous (fun a => F a j)) {u : A → Y} (hu : Continuous u) :
    Continuous (fun a => cylindricalVectorTest (F a) (innerSL ℝ (u a))) := by
  unfold cylindricalVectorTest
  apply continuous_finsetSum _ fun j _ => ?_
  have h : Continuous (fun a => inner ℝ (u a) (stdOrthonormalBasis ℝ Y j)) :=
    hu.inner continuous_const
  exact h.smul (hF j)

private theorem derivativeDuhamelCurvatureKernel_eq_integral_intermediate
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤)
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (k : Fin 2) (ρ : ℝ → ℝ) {χ : ℝ → ℝ}
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16) (ε : ℝ)
    {M N : ℝ} (hM : 0 < M) (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r)
    (y : Torus2) (t : ℝ) (x : Torus2) :
    derivativeDuhamelCurvatureKernel S B p q k ρ χ ε M N r y t x =
      ∫ s in duhamelIntermediateInterval M N t, ∫ z : Torus2,
        (lagLocalizedDuhamelTerminalKernel S B p k χ M t x s z).comp
          (lagLocalizedCovariantHeatKernel q ρ χ ε N s z r y) := by
  classical
  rw [derivativeDuhamelCurvatureKernel_eq_setIntegral S B p q k ρ hSupp ε hM hN r y t x,
    ← integral_indicator (measurableSet_duhamelLagWindow M N r t),
    ← integral_indicator (show MeasurableSet (duhamelIntermediateInterval M N t) from
      measurableSet_Icc)]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs : s ∈ duhamelLagWindow M N r t
  · rw [indicator_of_mem hs,
      indicator_of_mem (duhamelLagWindow_subset_intermediate hM hN hr hs)]
    rfl
  · rw [indicator_of_notMem hs]
    by_cases hi : s ∈ duhamelIntermediateInterval M N t
    · rw [indicator_of_mem hi]
      symm
      apply integral_eq_zero_of_ae
      filter_upwards with z
      by_cases h₀ : M ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16
      · rw [lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem q hSupp ρ ε N
          s z r y (fun h₁ => hs ⟨h₀, h₁⟩), ContinuousLinearMap.comp_zero]
        rfl
      · have hχ₀ : χ (M ^ 2 * (t - s)) = 0 := by
          by_contra h
          exact h₀ (hSupp h)
        rw [lagLocalizedDuhamelTerminalKernel, hχ₀, zero_smul, ContinuousLinearMap.zero_comp]
        rfl
    · rw [indicator_of_notMem hi]

private theorem indicator_adjoint_eq_of_terminal_le
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (K : ℝ → Torus2 → Y →L[ℝ] Y) (u : Y) {s t : ℝ} (hst : s ≤ t)
    (hzero : ∀ r, s < r → ∀ y, K r y = 0) (z : ℝ × Torus2) :
    (Prod.fst ⁻¹' Ioc (0 : ℝ) s).indicator (fun w => (K w.1 w.2).adjoint u) z =
      (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun w => (K w.1 w.2).adjoint u) z := by
  by_cases hs : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) s
  · have ht : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) t := ⟨hs.1, hs.2.trans hst⟩
    rw [indicator_of_mem hs, indicator_of_mem ht]
  · rw [indicator_of_notMem hs]
    by_cases ht : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) t
    · rw [indicator_of_mem ht,
        hzero z.1 (lt_of_not_ge fun h => hs ⟨ht.1, h⟩) z.2, map_zero, zero_apply]
    · rw [indicator_of_notMem ht]

private theorem lagLocalizedCovariantHeatKernel_eq_zero_of_terminal_lt_source
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (q : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {χ : ℝ → ℝ} (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ρ : ℝ → ℝ) (ε N s : ℝ) (x : Torus2) {r : ℝ} (hr : s < r) (y : Torus2) :
    lagLocalizedCovariantHeatKernel q ρ χ ε N s x r y = 0 :=
  lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem q hSupp ρ ε N s x r y
    (fun hb => (not_le_of_gt (by norm_num : (0 : ℝ) < 1 / 16))
      (hb.1.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.2 hr.le))))

private theorem integral_adjoint_comp_eq
    {Y A : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace A] {η : Measure A}
    {O Q : A → Y →L[ℝ] Y} (hG : Integrable (fun a => (O a).comp (Q a)) η) (u : Y) :
    (∫ a, (Q a).adjoint ((O a).adjoint u) ∂η) =
      (∫ a, (O a).comp (Q a) ∂η).adjoint u := by
  let L : (Y →L[ℝ] Y) →L[ℝ] Y := (ContinuousLinearMap.apply ℝ Y u).comp
    (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toLinearIsometry.toContinuousLinearMap
  change _ = L (∫ a, (O a).comp (Q a) ∂η)
  rw [← L.integral_comp_comm hG]
  apply integral_congr_ae
  filter_upwards with a
  change _ = ((O a).comp (Q a)).adjoint u
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]

private theorem ae_integral_cylindricalVectorTest_of_kernel
    {Y A : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    {η : Measure A} [IsFiniteMeasure η]
    {t : ℝ} (s : A → ℝ) (hst : ∀ a, s a ≤ t)
    (K : A → ℝ → Torus2 → Y →L[ℝ] Y)
    (hK : ContinuousOn (fun z : A × (ℝ × Torus2) => K z.1 z.2.1 z.2.2)
      {z | 0 < z.2.1})
    (hK₀ : ∀ a r, s a < r → ∀ y, K a r y = 0)
    {C : ℝ} (hC : 0 ≤ C) (hNorm : ∀ a r, 0 < r → ∀ y, ‖K a r y‖ ≤ C)
    (O : A → Y →L[ℝ] Y) (hO : Continuous O) (u : Y)
    (F : A → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (hF : ∀ j, Continuous (fun a => F a j))
    (hRows : ∀ a j, (F a j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (K a) j 0 (s a)) :
    let J (a : A) := cylindricalVectorTest (F a) (innerSL ℝ ((O a).adjoint u))
    Continuous J ∧
      ((∫ a, J a ∂η : cylindricalIntervalClosure Y) :
        Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun z =>
        (∫ a, (O a).comp (K a z.1 z.2) ∂η).adjoint u) := by
  intro J
  let Z := ℝ × Torus2
  let μ : Measure Z := volume
  let D : Set Z := Prod.fst ⁻¹' Ioc (0 : ℝ) t
  let v (a : A) := (O a).adjoint u
  have hv : Continuous v :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp hO).clm_apply continuous_const
  have hJ : Continuous J := continuous_cylindricalVectorTest hF hv
  have hJint : Integrable J η := hJ.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨hJ, ?_⟩
  let R (a : A × Z) := D.indicator (fun z => (K a.1 z.1 z.2).adjoint (v a.1)) a.2
  have hRI : Integrable R (η.prod μ) :=
    integrable_indicator_operatorAdjoint_apply (measurableSet_cylindricalPositiveTimeSlab t)
      (measure_cylindricalPositiveTimeSlab_ne_top t) (hK.mono fun _ h => h.1) hv hC
      (fun a ha => hNorm a.1 a.2.1 ha.1 a.2.2)
  have hRrep (a : A) : (fun z => R (a, z)) =ᵐ[μ] (J a : Lp Y 2 μ) := by
    refine EventuallyEq.symm ((ae_cylindricalVectorTest_eq_adjoint
      (K a) 0 (s a) (F a) (v a) (hRows a)).trans (ae_of_all _ fun z => ?_))
    exact indicator_adjoint_eq_of_terminal_le (K a) (v a) (hst a) (hK₀ a) z
  refine (ae_integral_cylindricalIntervalClosure hJint hRI (ae_of_all _ hRrep)).trans
    (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ D
  · rw [indicator_of_mem hz]
    have hQa : Continuous (fun a : A => K a z.1 z.2) :=
      hK.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => hz.1)
    have hG : Integrable (fun a => (O a).comp (K a z.1 z.2)) η :=
      (hO.clm_comp hQa).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [← integral_adjoint_comp_eq hG u]
    exact integral_congr_ae (ae_of_all _ fun a => indicator_of_mem hz _)
  · rw [indicator_of_notMem hz]
    exact integral_eq_zero_of_ae (ae_of_all _ fun a => indicator_of_notMem hz _)

private abbrev DuhamelIntermediatePoint (M N t : ℝ) :=
  duhamelIntermediateInterval M N t × Torus2

private def duhamelIntermediatePointToTerminal
    {M N t T : ℝ} (hM : 0 < M) (hN : 0 < N) (ht : t ≤ T)
    (a : DuhamelIntermediatePoint M N t) : Icc (0 : ℝ) T × Torus2 :=
  (⟨a.1, (duhamelIntermediateInterval_subset hM hN a.1.2).1.le,
    (duhamelIntermediateInterval_subset hM hN a.1.2).2.le.trans ht⟩, a.2)

private theorem continuous_duhamelIntermediatePointToTerminal
    {M N t T : ℝ} (hM : 0 < M) (hN : 0 < N) (ht : t ≤ T) :
    Continuous (duhamelIntermediatePointToTerminal hM hN ht) :=
  ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd

private theorem integral_intermediate_eq_derivativeDuhamel
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤)
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (k : Fin 2) (ρ : ℝ → ℝ) {χ : ℝ → ℝ}
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16) (ε : ℝ)
    {M N t : ℝ} (hM : 0 < M) (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) (x y : Torus2)
    (hG : Integrable (fun a : DuhamelIntermediatePoint M N t =>
      (lagLocalizedDuhamelTerminalKernel S B p k χ M t x a.1 a.2).comp
        (lagLocalizedCovariantHeatKernel q ρ χ ε N a.1 a.2 r y))
      (duhamelIntermediateMeasure M N t)) :
    (∫ a : DuhamelIntermediatePoint M N t,
      (lagLocalizedDuhamelTerminalKernel S B p k χ M t x a.1 a.2).comp
        (lagLocalizedCovariantHeatKernel q ρ χ ε N a.1 a.2 r y)
      ∂duhamelIntermediateMeasure M N t) =
        derivativeDuhamelCurvatureKernel S B p q k ρ χ ε M N r y t x := by
  have : IsFiniteMeasure ((volume : Measure ℝ).comap
      (Subtype.val : duhamelIntermediateInterval M N t → ℝ)) :=
    isFiniteMeasure_duhamelIntermediateInterval M N t
  change (∫ a, _ ∂((volume : Measure ℝ).comap
    (Subtype.val : duhamelIntermediateInterval M N t → ℝ)).prod volume) = _
  rw [derivativeDuhamelCurvatureKernel_eq_integral_intermediate S B p q k ρ hSupp ε hM hN hr
    y t x, integral_prod _ hG]
  exact integral_subtype_comap (μ := (volume : Measure ℝ))
    (show MeasurableSet (duhamelIntermediateInterval M N t) from measurableSet_Icc)
    (fun s => ∫ z : Torus2, (lagLocalizedDuhamelTerminalKernel S B p k χ M t x s z).comp
      (lagLocalizedCovariantHeatKernel q ρ χ ε N s z r y))

private theorem continuous_innerDuhamelKernel
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T : ℝ}
    {q : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hq : IsFundamentalSolOn L T q)
    {ρ χ : ℝ → ℝ} (hρ : Continuous ρ) (hχ : Continuous χ)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {M N t : ℝ} (hM : 0 < M) (hN : 0 < N) (ht : t ≤ T) :
    ContinuousOn (fun a : DuhamelIntermediatePoint M N t × (ℝ × Torus2) =>
      lagLocalizedCovariantHeatKernel q ρ χ ε N a.1.1 a.1.2 a.2.1 a.2.2) {a | 0 < a.2.1} := by
  let Z := ℝ × Torus2
  let A := DuhamelIntermediatePoint M N t
  let D := Icc (0 : ℝ) T × Torus2
  let g : A × Z → D × Z := Prod.map (duhamelIntermediatePointToTerminal hM hN ht) id
  have hg : Continuous g :=
    (continuous_duhamelIntermediatePointToTerminal (M := M) (N := N) hM hN ht).prodMap
      (continuous_id : Continuous (id : Z → Z))
  have hBase : ContinuousOn (fun a : D × Z =>
      lagLocalizedCovariantHeatKernel q ρ χ ε N a.1.1 a.1.2 a.2.1 a.2.2) {a | 0 < a.2.1} :=
    continuousOn_lagLocalizedKernel_source_pos hq hρ hχ hSupp ε hN
  have hmap : MapsTo g {a | 0 < a.2.1} {a | 0 < a.2.1} := fun _ ha => ha
  have h := hBase.comp hg.continuousOn hmap
  exact h

private theorem ae_integral_derivativeDuhamel_test
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤} (hp : IsCovHeatKernel S.bracket T B p)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχc : Continuous χ)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (k : Fin 2) (ε : ℝ) {M N : ℝ} (hM : 0 < M) (hN : 0 < N)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : Torus2) (u : OneFormVal 𝔤)
    (F : (Icc (0 : ℝ) T × Torus2) → Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
      cylindricalIntervalClosure (OneFormVal 𝔤))
    (hF : ∀ j, Continuous (fun a => F a j))
    (hRows : ∀ a j, (F a j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (lagLocalizedCovariantHeatKernel q ρ χ ε N a.1 a.2) j 0 a.1) :
    let J (a : DuhamelIntermediatePoint M N t) :=
      cylindricalVectorTest (F (duhamelIntermediatePointToTerminal hM hN ht.2 a))
      (innerSL ℝ ((lagLocalizedDuhamelTerminalKernel S B p k χ M t x a.1 a.2).adjoint u))
    Continuous J ∧
      ((∫ a, J a ∂duhamelIntermediateMeasure M N t : cylindricalIntervalClosure (OneFormVal 𝔤)) :
        Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun z =>
        (derivativeDuhamelCurvatureKernel S B p q k ρ χ ε M N z.1 z.2 t x).adjoint u) := by
  classical
  intro J
  let I := duhamelIntermediateInterval M N t
  let A := DuhamelIntermediatePoint M N t
  let Y := OneFormVal 𝔤
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let Z := ℝ × Torus2
  let μ : Measure Z := volume
  have : IsFiniteMeasure ((volume : Measure ℝ).comap (Subtype.val : I → ℝ)) :=
    isFiniteMeasure_duhamelIntermediateInterval M N t
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let η : Measure A := duhamelIntermediateMeasure M N t
  have : IsFiniteMeasure η := by
    change IsFiniteMeasure (((volume : Measure ℝ).comap (Subtype.val : I → ℝ)).prod volume)
    infer_instance
  let O (a : A) := lagLocalizedDuhamelTerminalKernel S B p k χ M t x a.1 a.2
  let Q (a : A) := lagLocalizedCovariantHeatKernel q ρ χ ε N a.1 a.2
  let inc := duhamelIntermediatePointToTerminal hM hN ht.2
  have hInc : Continuous inc := continuous_duhamelIntermediatePointToTerminal hM hN ht.2
  have hO : Continuous O :=
    continuous_lagLocalizedDuhamelTerminalKernel S ht.2 hp k hχc M x
      (duhamelIntermediateInterval_subset hM hN)
  have hQ : ContinuousOn (fun a : A × Z => Q a.1 a.2.1 a.2.2) {a | 0 < a.2.1} :=
    continuous_innerDuhamelKernel (show IsFundamentalSolOn
      (fun r => covLapCurv S S.bracket (B r)) T q from hq) hρ.1.continuous hχc hSupp ε hM hN ht.2
  obtain ⟨C, hC, hCq⟩ := exists_uniform_norm_lagLocalizedCurvatureKernel hI hκ hT hq
    hρ hχ hSupp ε hN
  have hEnd (a : A) : (a.1 : ℝ) ≤ t :=
    (duhamelIntermediateInterval_subset hM hN a.1.2).2.le
  have hNorm (a : A) (r : ℝ) (hr : 0 < r) (y : Torus2) : ‖Q a r y‖ ≤ C :=
    hCq (inc a) (r, y) hr
  have hh := ae_integral_cylindricalVectorTest_of_kernel (η := η)
    (fun a : A => (a.1 : ℝ)) hEnd Q hQ
    (fun a _ hr => lagLocalizedCovariantHeatKernel_eq_zero_of_terminal_lt_source
      q hSupp ρ ε N a.1 a.2 hr) hC hNorm O hO u (fun a => F (inc a))
    (fun j => (hF j).comp hInc) (fun a j => hRows (inc a) j)
  refine ⟨hh.1, hh.2.trans (ae_of_all μ fun z => ?_)⟩
  by_cases hz : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) t
  · rw [indicator_of_mem hz, indicator_of_mem hz]
    let G (a : A) := (O a).comp (Q a z.1 z.2)
    have hQa : Continuous (fun a : A => Q a z.1 z.2) :=
      hQ.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => hz.1)
    have hG : Integrable G η :=
      (hO.clm_comp hQa).integrable_of_hasCompactSupport (.of_compactSpace _)
    exact congrArg (fun A : Y →L[ℝ] Y => A.adjoint u)
      (integral_intermediate_eq_derivativeDuhamel S B p q k ρ hSupp ε hM hN hz.1.le x z.2 hG)
  · rw [indicator_of_notMem hz, indicator_of_notMem hz]

/-- The genuine differentiated Duhamel adjoint row is in the closed
step domain of the original cylindrical Wiener integral. -/
theorem IsInitialClassFlow.exists_closed_derivativeDuhamel_test
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤} (hp : IsCovHeatKernel S.bracket T B p)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (k : Fin 2) (ε : ℝ) {M N : ℝ} (hM : 0 < M) (hN : 0 < N)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : Torus2) (u : OneFormVal 𝔤) :
    ∃ J : cylindricalIntervalClosure (OneFormVal 𝔤),
      (J : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun z =>
          (derivativeDuhamelCurvatureKernel S B p q k ρ χ ε M N z.1 z.2 t x).adjoint u) := by
  obtain ⟨F, hF, hRows⟩ := hI.exists_continuous_lagLocalizedCurvature_timeSpace_inputs
    hκ hT hq hρ hχsmooth hχ hSupp ε hN
  exact ⟨_, (ae_integral_derivativeDuhamel_test hI hκ hT hp hq hρ hχsmooth.continuous
    hχ hSupp k ε hM hN ht x u F hF hRows).2⟩

end DuhamelRows

section Samplewise

variable {Y A Ω : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
  [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {w : Ω → ℝ → TestDual Y} {η : Measure A} [SFinite η]

private theorem ae_integral_test_of_cylindricalVectorIntegral
    (hW : IsCylindricalWiener 𝓕 P w)
    (F : A → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (O : A → Y →L[ℝ] Y) (hO : Continuous O) (u : Y)
    {X : A × Ω → Y} (hX : Measurable X)
    (hXfixed : ∀ a, (fun ω => X (a, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F a))
    (hInt : Integrable (fun a => cylindricalVectorTest (F a) (innerSL ℝ ((O a).adjoint u))) η) :
    ∀ᵐ ω ∂P, Integrable (fun a => inner ℝ u (O a (X (a, ω)))) η ∧
      (∫ a, inner ℝ u (O a (X (a, ω))) ∂η) =
        hW.cylindricalIntegration
          (∫ a, cylindricalVectorTest (F a) (innerSL ℝ ((O a).adjoint u)) ∂η) ω := by
  let H (z : A × Ω) : ℝ := inner ℝ u (O z.1 (X z))
  let G (a : A) := cylindricalVectorTest (F a) (innerSL ℝ ((O a).adjoint u))
  have hEval : Continuous (fun z : A × Y => inner ℝ u (O z.1 z.2)) :=
    (continuous_const (y := u)).inner ((hO.comp continuous_fst).clm_apply continuous_snd)
  have hH : Measurable H := hEval.measurable.comp (measurable_fst.prodMk hX)
  have hRep (a : A) : (fun ω => H (a, ω)) =ᵐ[P] hW.cylindricalIntegration (G a) := by
    filter_upwards [hXfixed a,
      hW.ae_apply_cylindricalVectorIntegral (F a) (innerSL ℝ ((O a).adjoint u))]
      with ω hx hv
    change inner ℝ u (O a (X (a, ω))) = _
    rw [hx, ← (O a).adjoint_inner_left]
    exact hv
  let L := hW.cylindricalIntegration.toContinuousLinearMap
  have hI : Integrable (fun a => hW.cylindricalIntegration (G a)) η := L.integrable_comp hInt
  obtain ⟨hProd, hEq⟩ :=
    integrable_and_ae_integral_eq_integral_Lp_two_of_joint hI hH (ae_of_all _ hRep)
  have : CompleteSpace (cylindricalIntervalClosure Y) :=
    (cylindricalIntervalSteps Y).isClosed_topologicalClosure.completeSpace_coe
  have hComm : (∫ a, hW.cylindricalIntegration (G a) ∂η) =
      hW.cylindricalIntegration (∫ a, G a ∂η) := L.integral_comp_comm hInt
  rw [hComm] at hEq
  exact hProd.prod_left_ae.and hEq

end Samplewise

section DuhamelIntegral

variable {n : ℕ} {𝔤 V : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
  [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
  {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {w : Ω → ℝ → TestDual (OneFormVal 𝔤)}

/-- At each fixed intermediate time and position the measurable inner
field is the pathwise initial-face limit of the localized noise. Its
tested differentiated Duhamel integral agrees almost surely with the
same Wiener integral of the genuine adjoint row. -/
theorem IsInitialClassFlow.exists_ae_derivativeDuhamel_test_eq_cylindricalIntegration
    (hW : IsCylindricalWiener 𝓕 P w)
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤} (hp : IsCovHeatKernel S.bracket T B p)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (k : Fin 2) (ε : ℝ) {M N : ℝ} (hM : 0 < M) (hN : 0 < N)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : Torus2) (u : OneFormVal 𝔤) :
    let I := duhamelIntermediateInterval M N t
    ∃ (X : (I × Torus2) × Ω → OneFormVal 𝔤) (J : cylindricalIntervalClosure (OneFormVal 𝔤)),
      Measurable X ∧
      (J : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun z =>
          (derivativeDuhamelCurvatureKernel S B p q k ρ χ ε M N z.1 z.2 t x).adjoint u) ∧
      (∀ a : I × Torus2, ∀ᵐ ω ∂P, Tendsto (fun r =>
        noisePathIntegral (w ω) (lagLocalizedCovariantHeatKernel q ρ χ ε N a.1 a.2) r a.1)
          (𝓝[>] (0 : ℝ)) (𝓝 (X (a, ω)))) ∧
      ∀ᵐ ω ∂P, Integrable (fun a : I × Torus2 =>
        inner ℝ u (lagLocalizedDuhamelTerminalKernel S B p k χ M t x a.1 a.2 (X (a, ω))))
          (duhamelIntermediateMeasure M N t) ∧
        (∫ s : I, (∫ y : Torus2,
          inner ℝ u (lagLocalizedDuhamelTerminalKernel S B p k χ M t x s y
            (X ((s, y), ω)))) ∂(volume : Measure ℝ).comap Subtype.val) =
              hW.cylindricalIntegration J ω := by
  intro I
  let Y := OneFormVal 𝔤
  let A := I × Torus2
  have : IsFiniteMeasure ((volume : Measure ℝ).comap (Subtype.val : I → ℝ)) :=
    isFiniteMeasure_duhamelIntermediateInterval M N t
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let η : Measure A := duhamelIntermediateMeasure M N t
  have : IsFiniteMeasure η := by
    change IsFiniteMeasure (((volume : Measure ℝ).comap (Subtype.val : I → ℝ)).prod volume)
    infer_instance
  let inc := duhamelIntermediatePointToTerminal hM hN ht.2
  have hInc : Continuous inc := continuous_duhamelIntermediatePointToTerminal hM hN ht.2
  obtain ⟨F, hF, hRows⟩ := hI.exists_continuous_lagLocalizedCurvature_timeSpace_inputs
    hκ hT hq hρ hχsmooth hχ hSupp ε hN
  obtain ⟨X, hX, hXfixed⟩ := hW.exists_measurable_cylindricalVectorIntegral_family_of_continuous
    (fun a : A => F (inc a)) (fun j => (hF j).comp hInc)
  let O (a : A) := lagLocalizedDuhamelTerminalKernel S B p k χ M t x a.1 a.2
  let v (a : A) := (O a).adjoint u
  let Ftest (a : A) := cylindricalVectorTest (F (inc a)) (innerSL ℝ (v a))
  let J : cylindricalIntervalClosure Y := ∫ a, Ftest a ∂η
  have hRows' := ae_integral_derivativeDuhamel_test hI hκ hT hp hq hρ hχsmooth.continuous
    hχ hSupp k ε hM hN ht x u F hF hRows
  have hCont : Continuous Ftest := hRows'.1
  have hFint : Integrable Ftest η := hCont.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨X, J, hX, hRows'.2, ?_, ?_⟩
  · intro a
    obtain ⟨_, _, hmoment⟩ := hI.exists_eLpNorm_lagLocalizedCurvature_le hW hκ hT hq
    obtain ⟨G, hG, hlimit, _⟩ :=
      hmoment hρ hχsmooth hχ hSupp ε N hN a.1 (inc a).1.2 a.2
    have heq : G = F (inc a) := by
      funext j
      apply Subtype.ext
      exact Lp.ext ((hG j).trans (hRows (inc a) j).symm)
    rw [heq] at hlimit
    filter_upwards [hlimit (duhamelIntermediateInterval_subset hM hN a.1.2).1, hXfixed a]
      with ω hlim hval
    rw [hval]
    exact hlim
  · let H (a : A × Ω) := inner ℝ u (O a.1 (X a))
    have hO : Continuous O :=
      continuous_lagLocalizedDuhamelTerminalKernel S ht.2 hp k hχsmooth.continuous M x
        (duhamelIntermediateInterval_subset hM hN)
    have h := ae_integral_test_of_cylindricalVectorIntegral hW
      (fun a => F (inc a)) O hO u hX hXfixed hFint
    filter_upwards [h] with ω ⟨hω, he⟩
    refine ⟨hω, ?_⟩
    change (∫ a, H (a, ω) ∂((volume : Measure ℝ).comap (Subtype.val : I → ℝ)).prod volume) =
      _ at he
    rw [integral_prod _ hω] at he
    exact he

end DuhamelIntegral

end YangMillsGlobal
