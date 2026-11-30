/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryForecastMajorant
public import YangMillsGlobal.Global.OrdinaryForecastMajorantFour

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CovariantLpContraction
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeKernelRepresentation
import YangMillsGlobal.Heat.RoughStartScalarRestart
import YangMillsGlobal.Heat.ScalarClosedSourceKernel
import YangMillsGlobal.Stochastic.CutoffLinearEquations
import YangMillsGlobal.Stochastic.CutoffLinearLimit
import YangMillsGlobal.Stochastic.CylindricalHiggsCutoffLimitIdentification
import YangMillsGlobal.Stochastic.CylindricalHiggsLollipopRows
import YangMillsGlobal.Stochastic.CylindricalLollipopPairingContinuity
import YangMillsGlobal.Stochastic.HiggsJumpKernel
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.Stochastic.WindowFieldChaos
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Higgs moment and the ordinary forecast majorant -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

open Proofs

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

/-- Internal (#100; C7). The endpoint of each represented Higgs cutoff limit has the
uncut tested response on the original noise window. -/
private theorem forecast_higgs_cutoff_endpoint_internal (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}
    (hW : IsCylindricalWiener 𝓕 P W)
    {ϰ T : ℝ} (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hT : T ∈ Ioc 0 (1 / 128))
    {A₀ : TestDual Conn} {B : ℝ → Torus2 → Conn} (hB : IsInitialClassFlow S (kappaOf ϰ) T A₀ B)
    {q : Kernel Conn} {p : Kernel V}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (hp : IsCovHeatKernel (higgsAct S) T B p)
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (Z : Ω → TestDual V)
    (hZ : ∀ᵐ sample ∂P, ∃ (F : ℝ → TestDual Conn) (H : ℝ → TestDual V),
      IsLinearLimit ϰ T χ ρ q p (W sample) F H ∧ Z sample = H T) :
    ∀ (φ : testFunctions) (v : V), ∃ J : cylindricalIntervalClosure V,
      (J : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        covariantSpatialTestedRow p T ⇑(testComponentEmbedding v φ) ∧
      (fun sample => inner ℝ v (Z sample φ)) =ᵐ[P]
        (hW.noiseHiggs.cylindricalIntegration J : Ω → ℝ) := by
  classical
  borelize V
  let I := Icc (0 : ℝ) T
  let Tn := Real.toNNReal T
  have hTn : (Tn : ℝ) = T := Real.coe_toNNReal _ hT.1.le
  let b : I := ⟨T, hT.1.le, le_rfl⟩
  have ht : T ∈ Ioc 0 T := ⟨hT.1, le_rfl⟩
  have hT₁ : T ≤ 1 := hT.2.trans (by norm_num)
  obtain ⟨X, _, u, hXc, _, _, hXPath, _, hULim, hTest⟩ :=
    hB.exists_continuousHiggsCutoffLimit_with_uncutTestedResponse hκ hκ₁ hT.1 hT₁ hp hρ hχ hW
  have hResp := Proofs.ae_cutoffLinearSum_eq_pathwiseResponse S hW hκ₁ hT.1 hT.2
    hB hq hp hχ hρ
  have hClassical := Proofs.ae_cutoffLinearSum_classical_internal S hW hκ hκ₁ hB hq hp hχ hρ
    hT.1 hT.2
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense Torus2
  have hDense (m : ℕ) := (ae_ball_iff hDc).2 fun x (_ : x ∈ D) =>
    hXPath m (b, x) hT.1
  have hEq : ∀ᵐ sample ∂P, Z sample = u sample T := by
    filter_upwards [hZ, hULim, ae_all_iff.2 hDense, hResp, hClassical] with
      sample hZs hULims hDenses hResps hClasss
    obtain ⟨F, H, hLim, hZs⟩ := hZs
    obtain ⟨_, _, _, _, _, _, hRep, _, hH⟩ := hLim
    let cutoff (m : ℕ) (x : Torus2) := (cutoffLinearSum T χ ρ q p (W sample) m T x).snd
    have hField (m : ℕ) : (fun x => X m ((b, x), sample)) = cutoff m := by
      have hX : Continuous (fun x => X m ((b, x), sample)) :=
        (hXc m sample).comp (continuous_const.prodMk continuous_id)
      obtain ⟨_, _, _, _, _, hHC, _, _⟩ := hClasss m
      have hS := contDiff_torusLift_slice
        (f := fun t x => (cutoffLinearSum T χ ρ q p (W sample) m t x).snd) hHC.1 ht
      have hF : Continuous (cutoff m) := continuous_of_continuous_comp_torusProj hS.continuous
      apply Continuous.ext_on hDd hX hF
      intro x hx
      have he : ((2 : ℝ) ^ m)⁻¹ = (1 / 2 : ℝ) ^ m := by rw [one_div, inv_pow]
      have hPath := (hResps m T ht x).2
      change X m ((b, x), sample) = (cutoffLinearSum T χ ρ q p (W sample) m T x).snd
      rw [hPath, he]
      simpa only [pathwiseResponse, ite_eq_left hT.1] using
        (hDenses m x hx).limUnder_eq.symm
    rw [hZs]
    apply LinearMap.ext
    intro φ
    have hTmem : T ∈ Icc (0 : ℝ) T := b.2
    have hf := tendsto_apply_of_negHolderUniformLimit hκ (by linarith) hTmem hH φ
    have hg := tendsto_apply_of_negHolderUniformLimit hκ (by linarith) hTmem hULims.2.2.2.2 φ
    exact tendsto_nhds_unique hf (hg.congr fun m => by
      have h := ((hRep m).2.2.2.2 T ht).2
      let Xc : C(Torus2, V) :=
        ⟨fun x => X m ((b, x), sample), (hXc m sample).comp (continuous_const.prodMk continuous_id)⟩
      have hXRep : IsRepresentedBy (torusContinuousTestDual Xc) (cutoff m) := by
        rw [← hField m]
        exact isRepresentedBy_torusContinuousTestDual Xc
      have he := congrArg (fun f : TestDual V => f φ) (hXRep.testDual_eq h)
      simpa only [Xc, dite_eq_left hTmem] using he)
  intro φ v
  obtain ⟨J, hJ, hPair⟩ := hTest Tn (NNReal.coe_pos.1 (hTn ▸ hT.1)) hTn.le φ v
  rw [hTn] at hJ hPair
  refine ⟨J, hJ, ?_⟩
  filter_upwards [hEq, hPair] with sample hs h
  simpa only [hs] using h

/-- Internal (#100; C7). Recover the scalar closed-source pairing from the
positive-time integrals and the negative Hölder trace. -/
private theorem forecast_scalar_pair_internal (S : YMHSetting n 𝔤 V)
    {κ T τ r : ℝ} (hκ : 0 < κ) (hκ' : κ < 1) (hr : 0 < r) (hrτ : r < τ)
    (hτ : τ ≤ T) {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : Kernel V} (hp : IsCovHeatKernel (higgsAct S) T B p)
    {u : TestDual V} {v : ℝ → Torus2 → V}
    (hv : IsCovHeatPropagation (higgsAct S) κ T B u v) (x : Torus2)
    {J : ℝ → Torus2 → V →L[ℝ] V}
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => J p.1 (torusProj p.2))
      (Icc 0 r ×ˢ univ)) (hEq : ∀ a ∈ Ioc 0 r, ∀ y, J a y = p a y τ x) :
    v τ x = pairKernel u (J 0) := by
  obtain ⟨W, hW, hW₀, hRep⟩ := hv.2.1
  let e (a : ℝ) := (r / 2) * (1 - a)
  have hec : Continuous e := continuous_const.mul (continuous_const.sub continuous_id)
  have he : MapsTo e (Icc 0 1) (Icc 0 T) := by
    intro a ha
    refine ⟨mul_nonneg (half_pos hr).le (sub_nonneg.mpr ha.2), ?_⟩
    exact (mul_le_of_le_one_right (half_pos hr).le (by linarith [ha.1])).trans
      ((half_lt_self hr).le.trans (hrτ.le.trans hτ))
  have hW' : IsContNegHolderOn (-κ) (Icc 0 1) (W ∘ e) :=
    ⟨fun a ha => hW.1 _ (he ha), fun a ha =>
      (hW.2 _ (he ha)).comp (hec.continuousWithinAt.tendsto_nhdsWithin he)⟩
  let J' : Kernel V := fun _ y b _ => J ((r / 2) * (2 - b)) y
  have hJ' : Proofs.IsPositiveGapSmooth J' (1 + 1) := by
    let L (z : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ)) := ((r / 2) * (2 - z.2.2.1), z.2.1)
    have hL : ContDiff ℝ (⊤ : ℕ∞) L := by fun_prop
    refine hJ.comp hL.contDiffOn ?_
    intro z hz
    change (r / 2 * (2 - z.2.2.1), z.2.1) ∈ Icc 0 r ×ˢ univ
    refine ⟨⟨mul_nonneg (half_pos hr).le (by linarith [hz.2.2]), ?_⟩, mem_univ _⟩
    have hb : 0 ≤ z.2.2.1 := (hz.1.trans hz.2.1).le
    nlinarith [mul_nonneg hr.le hb]
  let F (a : ℝ) := pairKernel (W (e a)) (J (e a))
  have hhalf : 0 < (1 / 2 : ℝ) := by norm_num
  have hBox := continuous_pairKernel_lollipopOutgoing_of_smooth (T := 1) (H := 1)
    hκ hκ' hhalf (by norm_num) hhalf (by norm_num) hJ' hW'
  have hc : ContinuousOn F (Icc (1 / 2) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let f (a : Icc (1 / 2 : ℝ) 1) :
        (Icc (1 / 2 : ℝ) 1 × Icc (1 / 2 : ℝ) (2 * (1 / 2))) × Torus2 :=
      ((a, ⟨1, by norm_num, by norm_num⟩), x)
    have hf : Continuous f := (continuous_id.prodMk continuous_const).prodMk continuous_const
    refine (hBox.comp hf).congr ?_
    intro a
    change pairKernel (W (e a)) (J ((r / 2) * (2 - ((a : ℝ) + 1)))) = F a
    rw [show (2 : ℝ) - ((a : ℝ) + 1) = 1 - a by ring]
  have hI : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc (1 / 2) 1] 1 := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  have hlim : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 (pairKernel u (J 0))) := by
    have h := (hc 1 (by norm_num : (1 : ℝ) ∈ Icc (1 / 2) 1)).mono_left hI
    simpa only [F, e, sub_self, mul_zero, hW₀] using h
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with a ha
  have hae : e a ∈ Ioc 0 r :=
    ⟨mul_pos (half_pos hr) (sub_pos.mpr ha.2),
      ((mul_le_of_le_one_right (half_pos hr).le (by linarith [ha.1]))).trans (half_lt_self hr).le⟩
  have hat : e a ∈ Ioc 0 T := Ioc_subset_Ioc_right (hrτ.le.trans hτ) hae
  have hvc : Continuous (v (e a)) :=
    continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice hv.1.1 hat).continuous
  have hSmooth : ContDiff ℝ (⊤ : ℕ∞) (J (e a) ∘ torusProj) :=
    contDiff_torusLift_slice hJ (Ioc_subset_Icc_self hae)
  change v τ x = pairKernel (W (e a)) (J (e a))
  rw [pairKernel_eq_integral_of_isRepresentedBy (hRep _ hat) hvc hSmooth]
  simpa only [hEq (e a) hae] using
    (integral_isCovHeatKernel_apply_isCovHeatPropagation_eq S hB hv hp hae.1
      (hae.2.trans_lt hrτ) hτ x).symm

/-- Internal (#100; C7). Pointwise agreement with a measurable version gives
product-measure agreement for an almost surely continuous field. -/
private theorem forecast_higgs_joint_ae_eq_internal {Ω E : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [SecondCountableTopology E]
    {F : Ω → Torus2 → E} {G : Torus2 × Ω → E} (hG : StronglyMeasurable G)
    (hF : ∀ᵐ sample ∂P, Continuous (F sample))
    (h : ∀ x, ∀ᵐ sample ∂P, G (x, sample) = F sample x) :
    G =ᵐ[(volume : Measure Torus2).prod P] fun p => F p.2 p.1 := by
  borelize E
  let R (j : ℕ) := (stronglyMeasurable_id (α := Torus2)).approx j
  let Z (j : ℕ) (p : Torus2 × Ω) := G (R j p.1, p.2)
  have hm (j : ℕ) : StronglyMeasurable (Z j) :=
    (hG.measurable.comp (((R j).measurable.comp measurable_fst).prodMk
      measurable_snd)).stronglyMeasurable
  have hEval : ∀ᵐ sample ∂P, ∀ j (x : (R j).range), G (x, sample) = F sample x :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun x => h x
  have hLim : ∀ᵐ sample ∂P, ∀ x, Tendsto (fun j => Z j (x, sample)) atTop (𝓝 (F sample x)) := by
    filter_upwards [hF, hEval] with sample hsample he x
    exact ((hsample.tendsto x).comp
      ((stronglyMeasurable_id (α := Torus2)).tendsto_approx x)).congr fun j =>
        (he j ⟨R j x, SimpleFunc.mem_range_self _ _⟩).symm
  let U (p : Torus2 × Ω) := F p.2 p.1
  have hU : AEStronglyMeasurable U ((volume : Measure Torus2).prod P) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hm j).aestronglyMeasurable)
      ((Measure.quasiMeasurePreserving_snd.ae hLim).mono fun p hp => hp p.1)
  have hEq : G =ᵐ[(volume : Measure Torus2).prod P] hU.mk U := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun hG.measurable hU.stronglyMeasurable_mk.measurable)).2
    filter_upwards [Measure.ae_ae_of_ae_prod hU.ae_eq_mk] with x hx
    filter_upwards [h x, hx] with sample h₁ h₂
    exact h₁.trans h₂
  exact hEq.trans hU.ae_eq_mk.symm

/-- Internal (#100; C7). The outgoing pairing identifies the window rows of the glued
scalar kernel. -/
private theorem forecast_higgs_pair_window_internal
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual V} (hW : IsCylindricalWiener 𝓕 P W)
    {T : ℝ} (hT : 0 < T)
    {L : ℝ → (Torus2 → V) → Torus2 → V} {p : Kernel V} (hp : IsFundamentalSolOn L T p)
    {Z : Ω → TestDual V}
    (hZ : ∀ (φ : testFunctions) (v : V), ∃ J : cylindricalIntervalClosure V,
      (J : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        covariantSpatialTestedRow p T ⇑(testComponentEmbedding v φ) ∧
      (fun sample => inner ℝ v (Z sample φ)) =ᵐ[P] (hW.cylindricalIntegration J : Ω → ℝ))
    {H : Torus2 → V →L[ℝ] V} (hH : ContDiff ℝ ∞ (H ∘ torusProj))
    {K : ℝ → Torus2 → V →L[ℝ] V}
    (hK : ∀ r ∈ Ioo 0 T, ∀ y, K r y = ∫ z, (H z).comp (p r y T z))
    (hSmooth : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => K z.1 (torusProj z.2))
      (Ioo 0 T ×ˢ univ))
    {C : ℝ} (hBound : ∀ r ∈ Ioo 0 T, ∀ y, ‖K r y‖ ≤ C) :
    Tendsto (fun w : ℝ × ℝ => eLpNorm (fun sample =>
      noisePathIntegral (W sample) K w.1 w.2 - pairKernel (Z sample) H) 2 P)
      ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[<] T)) (𝓝 0) := by
  obtain ⟨F, hF, hLim⟩ := hW.exists_tendsto_eLpNorm_noisePathIntegral_window
    (le_rfl (a := (0 : ℝ))) hT hSmooth hBound
  obtain ⟨J, hJ, hPair⟩ :=
    hW.exists_pairKernel_eq_cylindricalVectorIntegral_of_uncutTests le_rfl hp hH hZ
  have hEq : F = J := by
    funext j
    apply Subtype.ext
    apply Lp.ext
    refine (hF j).trans (Filter.EventuallyEq.trans ?_ (hJ j).symm)
    have hNull : ∀ᵐ z : ℝ × Torus2 ∂volume, z.1 ≠ T := by
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume T)
    filter_upwards [hNull] with z hz
    have hSame : z.1 ∈ Ioc 0 T ↔ z.1 ∈ Ioo 0 T :=
      ⟨fun h => ⟨h.1, lt_of_le_of_ne h.2 hz⟩, fun h => Ioo_subset_Ioc_self h⟩
    by_cases h : z.1 ∈ Ioo 0 T
    · have hIn : z ∈ Prod.fst ⁻¹' Ioc 0 T := hSame.mpr h
      rw [covariantSpatialTestedRow, cylindricalKernelRowOn, indicator_of_mem hIn,
        indicator_of_mem (show z ∈ Ioo 0 T ×ˢ (univ : Set Torus2) from ⟨h, mem_univ _⟩),
        cylindricalKernelRow_eq_adjoint, hK z.1 h z.2]
      let e := stdOrthonormalBasis ℝ V
      let A : (V →L[ℝ] V) →L[ℝ] V := (ContinuousLinearMap.apply ℝ V (e j)).comp
        (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toLinearIsometry.toContinuousLinearMap
      change A (∫ y, (H y).comp (p z.1 z.2 T y)) = _
      have hpc : Continuous (fun y : Torus2 => p z.1 z.2 T y) :=
        (continuous_fundamentalSol_spatial_pair_lp hp h.1 h.2 le_rfl).comp
          (continuous_const.prodMk continuous_id)
      have hHc : Continuous H := continuous_of_continuous_comp_torusProj hH.continuous
      rw [← A.integral_comp_comm (𝕜 := ℝ) (Fₗ := V)
        ((hHc.clm_comp hpc).integrable_of_hasCompactSupport (.of_compactSpace _))]
      apply integral_congr_ae
      filter_upwards with y
      change ((H y).comp (p z.1 z.2 T y)).adjoint (e j) = _
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]
    · have hIn : z ∉ Prod.fst ⁻¹' Ioc 0 T := fun hz => h (hSame.mp hz)
      have hOut : z ∉ Ioo 0 T ×ˢ (univ : Set Torus2) := fun hz => h hz.1
      simp only [covariantSpatialTestedRow, cylindricalKernelRowOn, indicator_of_notMem hIn,
        indicator_of_notMem hOut]
  rw [hEq] at hLim
  exact hLim.congr fun w => eLpNorm_congr_ae (EventuallyEq.rfl.sub hPair.symm)

/-- Internal (#100; C7). A fixed-history Higgs pairing has its Wiener window moment and
the smooth regular transfer obeys the spatial norm bounds of the input. -/
private theorem forecast_higgs_window_moments_internal (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise} (hW : IsCylindricalWiener 𝓕 P W)
    {ϰ T t : ℝ} (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hT : T ∈ Ioc 0 (1 / 128)) (ht : 0 < t)
    {z : Split 𝔤 V} {d : Prepared S} (hd : IsPrepared S ϰ (Real.toNNReal T) z d)
    {A : Torus2 → Conn} {Bstar : ℝ → Torus2 → Conn}
    (hBstar : IsSmoothYMFlowFrom S A Bstar)
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    {f : Torus2 → V} (hf : Continuous f) {M : ℝ} (_hM : 0 ≤ M) (hPoint : ∀ x, ‖f x‖ ≤ M)
    (v : Ω → TransferRows 𝔤 V)
    (hv : ∀ᵐ sample ∂P, ∃ (U : ℝ → TestDual Conn) (Z : ℝ → TestDual V) (Hplus : TestDual V),
      IsLinearLimit ϰ T χ ρ d.q d.p (W sample) U Z ∧ IsRepresentedBy Hplus f ∧
      IsTransfer S (kappaOf ϰ) t Bstar Hplus (U T) (Z T) (v sample)) :
    let X sample := ∫ x, ‖(v sample).hplus t x‖ ^ 2 *
      inner ℝ ((v sample).hplus t x) ((v sample).hminus t x)
    MemLp X 2 P ∧ eLpNorm X 2 P ≤
      ENNReal.ofReal (2 * Real.sqrt T * M) * eLpNorm f 4 volume ^ (2 : ℕ) := by
  classical
  intro X
  unfold IsPrepared at hd
  rw [Real.coe_toNNReal _ hT.1.le] at hd
  obtain ⟨_, _, _, _, _, _, _, _, hInit, _, _, _, _, _, _, hq, _, hp⟩ := hd
  have hFlow : IsYMFlowOn S (Icc 0 t) Bstar := IsYMFlowOn.mono hBstar.1 Icc_subset_Ici_self
  have hFlow' : IsYMFlowOn S (Ioc 0 t) Bstar := hFlow.mono Ioc_subset_Icc_self
  obtain ⟨⟨pp, hpp⟩, _⟩ := existsUnique_isCovHeatKernel_of_liftedEvolution S ht hFlow'
  obtain ⟨K, hK, hKId, hKbound⟩ := exists_covHeatKernel_closed_source_joint
    (higgsAct S) S.inner_rhoStar_left (half_pos ht) (half_lt_self ht) le_rfl hFlow.1 hpp
  have hKzero : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => K 0 (torusProj p.1) (torusProj p.2)) :=
    hK.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun _ => ⟨⟨le_rfl, (half_pos ht).le⟩, mem_univ _⟩)
  have hKcont : Continuous (Function.uncurry (K 0)) :=
    (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
      hKzero.continuous
  have hKbd : ∀ y x, ‖K 0 y x‖ ≤ torusHeatKernel t (x - y) := by
    simpa only [sub_zero] using hKbound 0 ⟨le_rfl, (half_pos ht).le⟩
  let Φ (x : Torus2) := ∫ y, K 0 y x (f y)
  have hΦ : Continuous Φ := by
    simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
      (μ := (volume : Measure Torus2)) (f := fun x y => K 0 y x (f y))
      ((hKcont.comp (continuous_snd.prodMk continuous_fst)).clm_apply (hf.comp continuous_snd))
      isCompact_univ
  have hΦ₄ : eLpNorm Φ 4 volume ≤ eLpNorm f 4 volume :=
    eLpNorm_integral_le_of_norm_le_torusHeatKernel ht hKcont hKbd
      (⟨f, hf⟩ : C(Torus2, V)) (by norm_num)
  have hΦbd (x : Torus2) : ‖Φ x‖ ≤ M := by
    have hk : Continuous (fun y => torusHeatKernel t (x - y)) :=
      (continuous_torusHeatKernel ht).comp (continuous_const.sub continuous_id)
    change ‖∫ y, K 0 y x (f y)‖ ≤ M
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ y, M * torusHeatKernel t (x - y) := by
        have hc := ((hKcont.comp (continuous_id.prodMk
          (continuous_const : Continuous fun _ : Torus2 => x))).clm_apply hf).norm
        apply integral_mono (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
          ((continuous_const.mul hk).integrable_of_hasCompactSupport (.of_compactSpace _))
        intro y
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          ((mul_le_mul (hKbd y x) (hPoint y) (norm_nonneg _) (torusHeatKernel_pos ht _).le).trans_eq
            (mul_comm _ _))
      _ = M := by
        have hEven : (fun y => torusHeatKernel t (x - y)) = fun y => torusHeatKernel t (y - x) := by
          funext y
          rw [← neg_sub y x, torusHeatKernel_neg ht]
        rw [integral_const_mul, hEven, integral_sub_right_eq_self (torusHeatKernel t) x,
          integral_torusHeatKernel ht, mul_one]
  have hPlus : ∀ᵐ sample ∂P, (v sample).hplus t = Φ := by
    filter_upwards [hv] with sample ⟨_, _, _, _, hRep, hProp⟩
    funext x
    exact (hProp.2.1).apply_eq_integral_sourceSlice S.inner_rhoStar_left hFlow'.1 hκ
      (hκ₁.le.trans (by norm_num)) hRep hf hpp (half_pos ht) (half_lt_self ht) le_rfl x hK hKId
  let Pg : Kernel V := fun r y _ x => ∫ w, (K 0 w x).comp (d.p r y T w)
  have hpm : IsCovHeatKernel (higgsAct S) (T - 0) (fun r => d.B (0 + r)) d.p := by
    simpa only [sub_zero, zero_add] using hp
  have hGlue : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y x,
      Pg s y (T + t) x = ∫ w, (K 0 w x).comp (d.p (s - 0) y (T - 0) w) := by
    simp only [Pg, sub_zero, implies_true]
  have hTt : T < T + t := lt_add_of_pos_right _ ht
  have hSmooth := contDiffOn_higgsJumpKernel_source S hpm hKzero hGlue
  have hJoint := continuous_higgsJumpKernel_target S hpm hKcont hGlue
  have hCont (s : ℝ) (hs : s ∈ Ioo 0 T) (y : Torus2) : Continuous (fun x => Pg s y (T + t) x) :=
    (hJoint s hs).comp (continuous_const.prodMk continuous_id)
  have hBound := norm_higgsJumpKernel_le S hTt hInit.1.2.1 hpm
    (by simpa only [add_sub_cancel_left] using hKbd) hGlue
  obtain ⟨C, hC⟩ := exists_norm_higgsJumpKernel_le_uniform hTt hBound
  let R (sample : Ω) := ∃ (U : ℝ → TestDual Conn) (Z : ℝ → TestDual V),
    IsLinearLimit ϰ T χ ρ d.q d.p (W sample) U Z ∧
    IsCovHeatPropagation (higgsAct S) (kappaOf ϰ) t Bstar (Z T) (v sample).hminus
  let Z (sample : Ω) : TestDual V :=
    if h : R sample then h.choose_spec.choose T else 0
  have hR : ∀ᵐ sample ∂P, R sample :=
    hv.mono fun _ ⟨U, Z, _, hLim, _, hProp⟩ => ⟨U, Z, hLim, hProp.2.2⟩
  have hZ : ∀ᵐ sample ∂P, ∃ U F,
      IsLinearLimit ϰ T χ ρ d.q d.p (W sample) U F ∧ Z sample = F T := by
    filter_upwards [hR] with sample hs
    exact ⟨hs.choose, hs.choose_spec.choose, hs.choose_spec.choose_spec.1,
      by simp only [Z, dite_eq_left hs]⟩
  have hTests := forecast_higgs_cutoff_endpoint_internal S hW hκ hκ₁ hT hInit hq hp hχ hρ Z hZ
  obtain ⟨G, hG, hLim⟩ := hW.noiseHiggs.exists_stronglyMeasurable_windowField
    le_rfl hT.1 hSmooth hC hCont
  have hVal (x : Torus2) : (fun sample => G (x, sample)) =ᵐ[P]
      fun sample => (v sample).hminus t x := by
    have hKx : ContDiff ℝ (⊤ : ℕ∞) ((fun y => K 0 y x) ∘ torusProj) := by
      obtain ⟨ξ, rfl⟩ := torusProj_surjective x
      exact hKzero.comp (contDiff_id.prodMk contDiff_const)
    have hWindow := forecast_higgs_pair_window_internal hW.noiseHiggs hT.1 hp hTests hKx
      (fun s hs y => by simpa only [sub_zero] using hGlue s hs y x) (hSmooth x) (hC x)
    refine (tendstoInMeasure_ae_unique
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hLim x))
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hWindow)).trans ?_
    filter_upwards [hR] with sample hs
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    let i (q : ℝ × (Fin 2 → ℝ)) : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) := (q.1, q.2, ξ)
    have hi : ContDiff ℝ (⊤ : ℕ∞) i :=
      contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
    have hm : MapsTo i (Icc 0 (t / 2) ×ˢ univ) (Icc 0 (t / 2) ×ˢ univ) :=
      fun _ hq => ⟨hq.1, mem_univ _⟩
    have hKslice : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ℝ × (Fin 2 → ℝ) => K q.1 (torusProj q.2) (torusProj ξ))
        (Icc 0 (t / 2) ×ˢ univ) := hK.comp hi.contDiffOn hm
    have hvp := hs.choose_spec.choose_spec.2
    simpa only [Z, dite_eq_left hs] using (forecast_scalar_pair_internal S hκ hκ₁
      (half_pos ht) (half_lt_self ht) le_rfl hFlow' hpp hvp (torusProj ξ) hKslice
      (fun s hs y => hKId s hs y (torusProj ξ))).symm
  have hMinus : ∀ᵐ sample ∂P, Continuous ((v sample).hminus t) := by
    filter_upwards [hR] with sample hs
    exact continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice
      hs.choose_spec.choose_spec.2.1.1 (show t ∈ Ioc 0 t from ⟨ht, le_rfl⟩)).continuous
  have hJointEq := forecast_higgs_joint_ae_eq_internal hG hMinus hVal
  have hswap := Measure.measurePreserving_swap (μ := P) (ν := (volume : Measure Torus2))
  let Ψ (x : Torus2) := ‖Φ x‖ ^ 2 • Φ x
  have hΨ : MemLp Ψ 2 :=
    ((hΦ.norm.pow 2).smul hΦ).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hIntEq : (fun sample => ∫ x, inner ℝ (Ψ x) (G (x, sample))) =ᵐ[P] X := by
    filter_upwards [Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae hJointEq), hPlus]
      with sample hs hP
    apply integral_congr_ae
    filter_upwards [hs] with x hx
    change G (x, sample) = (v sample).hminus t x at hx
    simp only [Ψ, hP, hx, real_inner_smul_left]
  let e := stdOrthonormalBasis ℝ V
  have hChaos := hW.noiseHiggs.eLpNorm_integral_inner_windowField_le le_rfl hT.1 hSmooth
    hC hCont hG.aestronglyMeasurable hLim hΨ e (le_rfl : (2 : ℝ) ≤ 2)
  have hVar := (setIntegral_sum_sq_integral_inner_norm_sq_smul_higgsJumpKernel_le
    hT.1 hTt hSmooth hJoint hBound hΦ e).2
  have hFour : Real.sqrt ((2 : ℝ) + 2) = 2 := by
    rw [show (2 : ℝ) + 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [ENNReal.ofReal_ofNat, hFour] at hChaos
  refine ⟨hChaos.1.ae_eq hIntEq, ?_⟩
  rw [← eLpNorm_congr_ae hIntEq]
  refine hChaos.2.trans ?_
  calc
    _ ≤ ENNReal.ofReal (2 * Real.sqrt (T * ∫ x, ‖Φ x‖ ^ 6)) := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by simpa only [sub_zero] using hVar))
        (by norm_num)
    _ = ENNReal.ofReal (2 * Real.sqrt T) * eLpNorm Φ 6 volume ^ (3 : ℕ) := by
      rw [Real.sqrt_mul hT.1.le, ← mul_assoc, ENNReal.ofReal_mul (by positivity),
        ofReal_sqrt_integral_norm_pow_six_eq_eLpNorm_cube hΦ]
    _ ≤ ENNReal.ofReal (2 * Real.sqrt T) *
        (ENNReal.ofReal M * eLpNorm f 4 volume ^ (2 : ℕ)) :=
      mul_le_mul_right ((forecastHiggs_six_norm_le_internal hΦ hΦbd).trans
        (mul_le_mul_right (pow_le_pow_left' hΦ₄ 2) _)) _
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

/-- Internal (#100; C7). The transferred Higgs row has a cap-independent inverse-cap
first-moment bound on each fixed ordinary history. -/
theorem ordinaryForecastHiggsControls_internal_thm (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, ∀ᶠ γ₁ : ℝ in 𝓝[>] 4,
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ ε₀ > (0 : ℝ), ∀ K > (0 : ℝ), ∃ Chiggs > (0 : ℝ),
      ∀ ε ∈ Ioc 0 ε₀, ∀ δ > (0 : ℝ), ∀ χ ∈ dyadicCutoffClass, ∀ ρ ∈ mollifierClass,
      ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Noise),
        IsCylindricalWiener 𝓕 P W →
        ∀ (b : RestartState S ϰ a ε δ γ₀) (d : Prepared S)
          (Bext Bstar : ℝ → Torus2 → Conn) (v : Ω → TransferRows 𝔤 V),
          let T := stateCap S ϰ a ε δ γ₀ b
          let z := b.val.1
          let zstar := plannedSplit d T
          let t := forecastCap S ϰ ε δ γ₀ γ₁ zstar.Aplus zstar.Hplus
          0 < T → 0 < t →
          IsCapPreparation S C₀ ϰ T z d Bext →
          PreparedSlabBounds S C₀ ϰ a γ₀ T z d →
          IsSmoothYMFlowFrom S zstar.Aplus Bstar →
          (∀ᵐ sample ∂P, ∃ (U : ℝ → TestDual Conn) (Z : ℝ → TestDual V) (Hplus : TestDual V),
            IsLinearLimit ϰ T χ ρ d.q d.p (W sample) U Z ∧ IsRepresentedBy Hplus zstar.Hplus ∧
            IsTransfer S (kappaOf ϰ) t Bstar Hplus (U T) (Z T) (v sample)) →
          let h sample := K * (eLpNorm zstar.Hplus 4 volume).toReal ^ (γ₁ - 4) *
            |∫ x, ‖(v sample).hplus t x‖ ^ 2 *
              inner ℝ ((v sample).hplus t x) ((v sample).hminus t x)|
          Integrable h P ∧ (∫ sample, h sample ∂P) ≤ Chiggs * (t : ℝ)⁻¹ := by
  filter_upwards [ordinaryForecastEndpoint_internal_thm S] with C₀ hEnd
  filter_upwards [hEnd] with γ₀ hEnd
  filter_upwards [hEnd] with γ₁ hEnd
  filter_upwards [hEnd] with a hEnd
  filter_upwards [hEnd, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ϰ hEnd hϰ
  obtain ⟨_, _, _, hr, hp, hγ₁, hγ, e, he, M, hM, hEnd⟩ := hEnd
  let r := rOf ϰ
  let p := γ₀⁻¹ + r⁻¹ + deltaLossOf ϰ
  let v₀ : ℝ≥0∞ := (volume : Measure Torus2) univ
  let F := max 1 v₀.toReal
  have hF : 0 < F := zero_lt_one.trans_le (le_max_left _ _)
  have hγ₀ : 0 < γ₀ := by linarith [hγ₁.1]
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκ₁ : kappaOf ϰ < 1 := pow_lt_one₀ hϰ.1.le hϰ.2 (by decide)
  refine ⟨min e (1 / 128), lt_min he (by norm_num), ?_⟩
  intro K hK
  refine ⟨2 * K * M * max 1 (F ^ γ₀), by positivity, ?_⟩
  intro ε hε δ hδ χ hχ ρ hρ Ω mΩ P pP 𝓕 W hW b d Bext Bstar v T z zstar t
    hT ht hPrep hSlab hBstar hv h
  have hT₀ : (0 : ℝ) < T := NNReal.coe_pos.mpr hT
  have ht₀ : (0 : ℝ) < t := NNReal.coe_pos.mpr ht
  have hTmin : (T : ℝ) ≤ min ε δ := forecast_cap_le_min_internal S hε.1.le hδ.le _ _ _
  have htMin : (t : ℝ) ≤ min ε δ := forecast_cap_le_min_internal S hε.1.le hδ.le _ _ _
  have hTsmall : (T : ℝ) ∈ Ioc 0 (1 / 128) :=
    ⟨hT₀, hTmin.trans ((min_le_left _ _).trans (hε.2.trans (min_le_right _ _)))⟩
  have hε₁ : ε ≤ 1 := (hε.2.trans (min_le_right _ _)).trans (by norm_num)
  have ht₁ : (t : ℝ) ≤ 1 := htMin.trans ((min_le_left _ _).trans hε₁)
  have hL : (1 : ℝ) ≤ b.val.2 := by exact_mod_cast b.property.1
  have hT₁ : (T : ℝ) ≤ 1 :=
    (forecast_stateCap_le_inv_index_internal S b).trans (inv_le_one_of_one_le₀ hL)
  obtain ⟨_, hSmooth, _, hPoint⟩ := hEnd hT
    (hTmin.trans ((min_le_left _ _).trans (hε.2.trans (min_le_left _ _)))) hPrep.1 hSlab
  have hf : Continuous zstar.Hplus := continuous_of_continuous_comp_torusProj hSmooth.continuous
  have hPrep' : IsPrepared S ϰ (Real.toNNReal (T : ℝ)) z d := by
    simpa only [Real.toNNReal_coe] using hPrep.1
  let X (sample : Ω) := ∫ x, ‖(v sample).hplus t x‖ ^ 2 *
    inner ℝ ((v sample).hplus t x) ((v sample).hminus t x)
  let Q := (eLpNorm zstar.Hplus 4 volume).toReal
  let R := (eLpNorm zstar.Hplus (ENNReal.ofReal r) volume).toReal
  have hQ₀ : 0 ≤ Q := ENNReal.toReal_nonneg
  have hR₀ : 0 ≤ R := ENNReal.toReal_nonneg
  have hR : eLpNorm zstar.Hplus (ENNReal.ofReal r) volume ≤ ENNReal.ofReal ((t : ℝ) ^ (-γ₀⁻¹)) :=
    AdmissibleRestart.eLpNorm_le_of_le_timeScale1 S hγ₀ ht₀
      (forecast_cap_timeScale1_internal S zstar.Aplus zstar.Hplus
        (forecastIndex S ϰ γ₁ zstar.Aplus zstar.Hplus))
  have hfinR : eLpNorm zstar.Hplus (ENNReal.ofReal r) volume ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hR
  have hRpow : R ^ γ₀ ≤ (t : ℝ)⁻¹ := by
    have hh := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hR).trans_eq
      (ENNReal.toReal_ofReal (Real.rpow_nonneg ht₀.le _))
    change R ≤ _ at hh
    refine (Real.rpow_le_rpow hR₀ hh hγ₀.le).trans_eq ?_
    rw [← Real.rpow_mul ht₀.le, neg_mul, inv_mul_cancel₀ hγ₀.ne', Real.rpow_neg_one]
  have hQRenn : eLpNorm zstar.Hplus 4 volume ≤
      ENNReal.ofReal F * eLpNorm zstar.Hplus (ENNReal.ofReal r) volume := by
    have hq : (4 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_ofNat]
      exact ENNReal.ofReal_le_ofReal hr
    have hVol : v₀ ^ (1 / (4 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal r).toReal) ≤
        ENNReal.ofReal F := by
      have hr' : 0 < r := by linarith
      have hpre : 0 ≤ (1 / 4 : ℝ) - 1 / r := by
        have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hr
        linarith
      have hpost : (1 / 4 : ℝ) - 1 / r ≤ 1 := by linarith [one_div_nonneg.mpr hr'.le]
      rw [ENNReal.toReal_ofReal hr'.le, ENNReal.toReal_ofNat]
      refine (ENNReal.rpow_le_rpow (le_max_right 1 v₀) hpre).trans ?_
      rw [ENNReal.ofReal_max, ENNReal.ofReal_one, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      simpa only [ENNReal.rpow_one] using
        ENNReal.rpow_le_rpow_of_exponent_le (le_max_left 1 v₀) hpost
    exact (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hf.aestronglyMeasurable).trans
      ((mul_le_mul_right hVol _).trans_eq (mul_comm _ _))
  have hfinQ : eLpNorm zstar.Hplus 4 volume ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinR) hQRenn
  have hQR : Q ≤ F * R := by
    simpa only [Q, R, ENNReal.toReal_mul, ENNReal.toReal_ofReal hF.le] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinR) hQRenn
  have hQpow := forecastHiggs_budget_le_internal ⟨ht₀, ht₁⟩ hQ₀ hR₀ hF.le hQR
    (show 0 ≤ γ₁ - 2 by linarith [hγ₁.1]) hγ hRpow
  have hX := forecast_higgs_window_moments_internal S hW hκ hκ₁ hTsmall ht₀
    hPrep' hBstar hχ hρ hf (by positivity : 0 ≤ M * (T : ℝ) ^ (-p)) hPoint v hv
  have hAbsorb : 2 * Real.sqrt T * (M * (T : ℝ) ^ (-p)) ≤ 2 * M := by
    rw [show 2 * Real.sqrt T * (M * (T : ℝ) ^ (-p)) =
      (2 * M) * (Real.sqrt T * (T : ℝ) ^ (-p)) by ring,
      Real.sqrt_eq_rpow, ← Real.rpow_add hT₀]
    exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hT₀.le hT₁ (by linarith))
  have hXbd : eLpNorm X 2 P ≤ ENNReal.ofReal (2 * M * Q ^ (2 : ℕ)) := by
    refine hX.2.trans ?_
    rw [← ENNReal.ofReal_toReal hfinQ, ← ENNReal.ofReal_pow hQ₀,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hAbsorb (sq_nonneg Q))
  obtain ⟨hi, hMean⟩ := forecastMeanAbs_le_internal hX.1.aestronglyMeasurable
    (by positivity) hXbd
  refine ⟨hi.abs.const_mul _, ?_⟩
  change (∫ sample, (K * Q ^ (γ₁ - 4)) * |X sample| ∂P) ≤ _
  rw [integral_const_mul]
  calc
    _ ≤ K * Q ^ (γ₁ - 4) * (2 * M * Q ^ (2 : ℕ)) :=
      mul_le_mul_of_nonneg_left hMean (by positivity)
    _ = 2 * K * M * Q ^ (γ₁ - 2) := by
      rw [show K * Q ^ (γ₁ - 4) * (2 * M * Q ^ (2 : ℕ)) =
        2 * K * M * (Q ^ (γ₁ - 4) * Q ^ (2 : ℕ)) by ring,
        ← Real.rpow_natCast, ← Real.rpow_add' hQ₀ (by linarith [hγ₁.1]),
        show γ₁ - 4 + (↑(2 : ℕ) : ℝ) = γ₁ - 2 by push_cast; ring]
    _ ≤ _ := by
      rw [mul_assoc (2 * K * M)]
      exact mul_le_mul_of_nonneg_left hQpow (by positivity)

/-- Internal (#100; C7). All moment estimates on a fixed ordinary forecast history. -/
theorem ordinaryForecastMomentControls_internal_thm (S : YMHSetting n 𝔤 V) :
    ordinaryForecastMomentControls_internal.{uLaw, _, _} S := by
  intro χ hχ
  filter_upwards [ordinaryForecastSquareControls_internal_thm.{uLaw, _, _} S,
    ordinaryForecastCrossControls_internal_thm S,
    ordinaryForecastHiggsControls_internal_thm.{uLaw, _, _} S] with C₀ hSq hCross hHiggs
  filter_upwards [hSq, hCross, hHiggs] with γ₀ hSq hCross hHiggs
  filter_upwards [hSq, hCross, hHiggs] with γ₁ hSq hCross hHiggs
  filter_upwards [hSq, hCross, hHiggs] with a hSq hCross hHiggs
  filter_upwards [hSq, hCross, hHiggs] with ϰ hSq hCross hHiggs
  obtain ⟨es, hes, hSq⟩ := hSq
  obtain ⟨ec, hec, hCross⟩ := hCross
  obtain ⟨eh, heh, hHiggs⟩ := hHiggs
  refine ⟨min es (min ec eh), lt_min hes (lt_min hec heh), ?_⟩
  intro ε hε ρ hρ Krough K δ₀ hKrough hK _hδ₀
  obtain ⟨Csq, hCsq, hSq⟩ := hSq Krough hKrough
  obtain ⟨Ccross, hCcross, hCross⟩ := hCross ε
    ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  obtain ⟨Chiggs, hChiggs, hHiggs⟩ := hHiggs K hK
  refine ⟨Csq, hCsq, Ccross, hCcross, Chiggs, hChiggs, ?_⟩
  intro δ hδ Ω mΩ P pP 𝓕 W hW b d Bext Bstar v T z zstar t
    hT ht hPrep hSlab hWitness hBstar hv
  have hs := hSq ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ δ hδ.1
    χ hχ ρ hρ P 𝓕 W hW b d Bext Bstar (fun sample => (v sample).a)
    hT ht hPrep hSlab hWitness hBstar (hv.mono fun _ ⟨U, Z, _, hLim, _, hTransfer⟩ =>
      ⟨U, Z, hLim, hTransfer.1⟩)
  have hc := hCross δ hδ.1 b d Bext Bstar hT ht hPrep hSlab hBstar
  have hh := hHiggs ε ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
    δ hδ.1 χ hχ ρ hρ P 𝓕 W hW b d Bext Bstar v hT ht hPrep hSlab hBstar hv
  exact ⟨hs.1, hs.2.1, hs.2.2, hc, hh⟩

/-- Internal (#100; C7). The forecast rows have a majorant with a cap-independent coefficient. -/
theorem ordinaryForecastMajorant_internal_thm (S : YMHSetting n 𝔤 V) :
    ordinaryForecastMajorant_internal.{uLaw, _, _} S :=
  ordinaryForecastMajorant_of_controls_internal S
    (ordinaryForecastMomentControls_internal_thm S)

end YangMillsGlobal

end
