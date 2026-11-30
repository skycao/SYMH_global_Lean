/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffDerivativeLastContractionTwo

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.Stochastic.CutoffEnhancementRealizations
import YangMillsGlobal.Stochastic.CutoffDerivativeWickTwo
import YangMillsGlobal.Stochastic.CutoffLinearMultiplier
import YangMillsGlobal.Stochastic.CutoffParaMeanDefectRate
import YangMillsGlobal.Stochastic.CylindricalKernelCovariance
import YangMillsGlobal.Stochastic.CylindricalKernelGaussianBounds
import YangMillsGlobal.Stochastic.CylindricalSlabClosure
import YangMillsGlobal.Stochastic.CylindricalTimeIntegralVersion
import YangMillsGlobal.Stochastic.CylindricalTimeLocalization
import YangMillsGlobal.Stochastic.DerivativeDuhamelClosedRows
import YangMillsGlobal.Stochastic.WickTimeHolder

/-! # Stochastic temporal norms of the last derivative contraction -/

public section

open ENNReal Filter MeasureTheory Set
open ENNReal (ofReal)
open scoped ENNReal InnerProductSpace NNReal TensorProduct Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

universe uΩ

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ} {Ω : Type uΩ} [MeasurableSpace Ω]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y
local notation "Z" => (ℝ × Torus2)
local notation "d" => (fun i : ℕ => (2 : ℝ)^i)
local notation "ι" => Fin (Module.finrank ℝ Y)

/-- Internal. A joint representative makes the exact negative temporal norm a.e.
measurable, including the value selected by its time-section integrability guard. -/
theorem cutoffLast_timeNorm_aemeasurable_of_joint
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] {T a : ℝ} {r : ℝ≥0∞}
    (hT : 0 < T) (hT₁ : T ≤ 1) (ha : -1 < a) (ha₀ : a < 0)
    (hr : 1 ≤ r) (hrt : r ≠ ⊤)
    {G : Z × Ω → E} (hG : StronglyMeasurable G) :
    AEMeasurable (fun ω => timeRegLrENorm T a r (fun t x => G ((t, x), ω))) P := by
  classical
  let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
  let ν : Measure Torus2 := volume
  let H (p : (Ω × Torus2) × ℝ) := G ((p.2, p.1.2), p.1.1)
  have hH : StronglyMeasurable H := hG.comp_measurable
    ((measurable_snd.prodMk (measurable_snd.comp measurable_fst)).prodMk
      (measurable_fst.comp measurable_fst))
  let D : Set (Ω × Torus2) := {z | (∫⁻ t, ‖H (z, t)‖ₑ ∂μ) < ⊤}
  have hD : MeasurableSet D := measurableSet_lt hH.enorm.lintegral_prod_right' measurable_const
  have hSection (ω : Ω) (x : Torus2) :
      (ω, x) ∈ D ↔ IntegrableOn (fun t => G ((t, x), ω)) (Ioc 0 T) := by
    have hm := (hH.comp_measurable (measurable_prodMk_left (x := (ω, x)))).aestronglyMeasurable
      (μ := μ)
    exact ⟨fun h => ⟨hm, h⟩, fun h => h.2⟩
  let B : Set Ω := {ω | ν (Prod.mk ω ⁻¹' Dᶜ) = 0}
  have hB : MeasurableSet B :=
    (measurable_measure_prodMk_left (ν := ν) hD.compl) (measurableSet_singleton 0)
  have hGuard (ω : Ω) :
      ω ∈ B ↔ ∀ᵐ x ∂ν, IntegrableOn (fun t => G ((t, x), ω)) (Ioc 0 T) := by
    change ν {x | ¬ (ω, x) ∈ D} = 0 ↔ _
    rw [← ae_iff]
    exact eventually_congr (Eventually.of_forall (hSection ω))
  let D' : Set (Z × Ω) := (fun z : Z × Ω => (z.2, z.1.2)) ⁻¹' D
  let J := D'.indicator G
  have hD' : MeasurableSet D' := hD.preimage
    (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hJ : StronglyMeasurable J := hG.indicator hD'
  have hInt (x : Torus2) (ω : Ω) :
      IntervalIntegrable (fun t => J ((t, x), ω)) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    by_cases hx : (ω, x) ∈ D
    · refine ((hSection ω x).1 hx).congr (ae_of_all _ fun t => ?_)
      exact (indicator_of_mem (show ((t, x), ω) ∈ D' from hx) G).symm
    · have hZero : Integrable (fun _ : ℝ => (0 : E)) μ := by simp
      exact hZero.congr (ae_of_all _ fun t =>
        (indicator_of_notMem (show ((t, x), ω) ∉ D' from hx) G).symm)
  have hN : AEMeasurable (fun ω => timeRegLrENorm T a r (fun t x => J ((t, x), ω))) P :=
    (aestronglyMeasurable_timeRegLrENorm_of_joint hT hT₁ ha ha₀ hr hrt hJ.measurable
      (fun x => ae_of_all _ (hInt x))).aemeasurable
  obtain ⟨N, hNm, hNe⟩ := hN
  have hBMeas : Measurable (B.piecewise N (fun _ => (⊤ : ℝ≥0∞))) :=
    hNm.piecewise hB measurable_const
  refine hBMeas.aemeasurable.congr ?_
  filter_upwards [hNe] with ω he
  by_cases hω : ω ∈ B
  · rw [piecewise_eq_of_mem B _ _ hω, ← he]
    apply timeRegLrENorm_congr_slab_ae ha₀ r
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae ((hGuard ω).1 hω)] with z hz
    exact indicator_of_mem (show (z, ω) ∈ D' from (hSection ω z.2).2 hz) G
  · rw [piecewise_eq_of_notMem B _ _ hω, timeRegLrENorm, ite_eq_left ha₀,
      ite_eq_right (fun h => hω ((hGuard ω).2 h.2))]

private theorem last_joint_linear_sum (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    (k : Fin 2) (m : ℕ) :
    ∃ L : Z × Ω → Y, StronglyMeasurable L ∧
      ∀ᵐ ω ∂I.P, ∀ z : Z, z.1 ∈ Ioc 0 I.T → L (z, ω) = I.L ω m z.1 z.2 := by
  let J := cappedScales I.T (m + 1)
  choose X _D hX _hD he using
    fun j => exists_joint_cutoffDerivativeLinearBand I hχ hT₀ hκ hκ₁ hI m j k
  let L (z : Z × Ω) := ∑ j ∈ J, X j z
  have hL : StronglyMeasurable L := J.stronglyMeasurable_fun_sum fun j _ => hX j
  refine ⟨L, hL, ?_⟩
  filter_upwards [ae_all_iff.2 he] with ω hω z hz
  change ∑ j ∈ J, X j (z, ω) = _
  simp only [Inputs.L, cutoffLinearSum, linSum]
  exact Finset.sum_congr rfl fun j _ => ((hω j z hz).1).trans
    (cutoffLinear_eq_raw I hχ hI.2.2.2.1 ϰ ω m j z.1 z.2)

private theorem last_joint_apply {A B E F H : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (C : E →L[ℝ] F →L[ℝ] H) {G : A → E} {X : A × B → F}
    (hG : StronglyMeasurable G) (hX : StronglyMeasurable X) :
    StronglyMeasurable (fun z : A × B => C (G z.1) (X z)) :=
  (C.continuous.comp continuous_fst |>.clm_apply continuous_snd).comp_stronglyMeasurable
    ((hG.comp_measurable measurable_fst).prodMk hX)

private theorem last_joint_principal (I : Inputs S χ Ω) (ϰ : ℝ)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m : ℕ) {L : Z × Ω → Y}
    (hL : StronglyMeasurable L)
    (he : ∀ᵐ ω ∂I.P, ∀ z : Z, z.1 ∈ Ioc 0 I.T → L (z, ω) = I.L ω m z.1 z.2)
    (hMean : AEStronglyMeasurable (Function.uncurry (paraMeanDefect I ϰ k l m))
      ((volume.restrict (Icc 0 I.T)).prod (volume : Measure Torus2))) :
    ∃ F : Z × Ω → Y₂, StronglyMeasurable F ∧
      ∀ᵐ ω ∂I.P, (fun z : Z => F (z, ω)) =ᵐ[
        (volume.restrict (Ioc 0 I.T)).prod (volume : Measure Torus2)]
        fun z => cutoffLastPrincipal I ϰ Q k l ω m z.1 z.2 := by
  classical
  let μ := (volume.restrict (Ioc 0 I.T)).prod (volume : Measure Torus2)
  let R : Z → Y₂ := Function.uncurry (paraMeanDefect I ϰ k l m)
  let R' := hMean.mk R
  let F (z : Z × Ω) := cutoffLastCoefficient Q (R' z.1) (L z)
  refine ⟨F, last_joint_apply (cutoffLastCoefficient Q) hMean.stronglyMeasurable_mk hL, ?_⟩
  have hSlab : ∀ᵐ z : Z ∂μ, z.1 ∈ Ioc 0 I.T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hSub : μ ≤ (volume.restrict (Icc 0 I.T)).prod (volume : Measure Torus2) :=
    Measure.prod_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) le_rfl
  have hR : R =ᵐ[μ] R' := hMean.ae_eq_mk.filter_mono (ae_mono hSub)
  filter_upwards [he] with ω hω
  filter_upwards [hSlab, hR] with z hz hr
  change cutoffLastCoefficient Q (R' z) (L (z, ω)) =
    cutoffLastCoefficient Q (R z) (I.L ω m z.1 z.2)
  exact congrArg₂ (fun a b => cutoffLastCoefficient Q a b) hr.symm (hω z hz)

/-- Internal. At every cutoff the exact temporal norms of the high part and of
the subtracted contraction are a.e. measurable. -/
theorem cutoffLastHighSum_renorm23_timeNorm_aemeasurable (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    UniformBound.{uΩ} S χ (fun I ϰ _ => ∀ (k l : Fin 2) (m : ℕ),
      AEMeasurable (fun ω => timeNorm I ϰ (-thetaOf ϰ) (cutoffLastHighSum I ϰ Q k l ω m)) I.P ∧
      AEMeasurable (fun ω => timeNorm I ϰ (-thetaOf ϰ) (renorm23 I ϰ Q k l ω m)) I.P) := by
  classical
  have hMean := cutoffParaMeanDefect_rate.{_, _, uΩ} S hχ
  unfold UniformBound at hMean ⊢
  filter_upwards [hMean, eventually_renorm23_eq_cutoffLastSums S hχ Q,
    eventually_exists_joint_cutoffLastContractedBand S hχ Q] with C₀ hMean hEq hJoint
  have hsmall : ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), ϰ ∈ Ioo (0 : ℝ) (1 / 2) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with ϰ h₀ h₁
    exact ⟨h₀, h₁⟩
  filter_upwards [hMean, hEq, hJoint, hsmall] with ϰ hMean hEq hJoint hϰ
  obtain ⟨T₀, hT₀, C, hC, hMean⟩ := hMean
  refine ⟨T₀, hT₀, C, hC, ?_⟩
  intro Ω _ I hI k l m
  let : IsProbabilityMeasure I.P := hI.1
  let : MeasurableSpace Y₂ := borel Y₂
  let : BorelSpace Y₂ := ⟨rfl⟩
  let : SecondCountableTopology Y₂ :=
    (Module.finBasis ℝ Y₂).equivFunL.toHomeomorph.secondCountableTopology
  have hT := hI.2.2.1.1
  have hT₁ := hI.2.2.1.2.trans (hT₀.2.trans (by norm_num : (1 : ℝ) / 128 ≤ 1))
  have hϰ₁ : ϰ < 1 := hϰ.2.trans (by norm_num)
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκ₁ : kappaOf ϰ < 1 := pow_lt_one₀ hϰ.1.le hϰ₁ (by decide)
  have hθ : 0 < thetaOf ϰ := pow_pos hϰ.1 _
  have hθ₁ : thetaOf ϰ ≤ 1 / 2 :=
    (pow_le_of_le_one hϰ.1.le hϰ₁.le (by decide)).trans hϰ.2.le
  let r := ofReal (rOf ϰ)
  have hr : 1 ≤ r := ENNReal.one_le_ofReal.2 (one_le_rOf hϰ.1 hϰ₁.le)
  have hNorm {G : Z × Ω → Y₂} (hG : StronglyMeasurable G) :
      AEMeasurable (fun ω => timeRegLrENorm I.T (-thetaOf ϰ) r
        (fun t x => G ((t, x), ω))) I.P :=
    cutoffLast_timeNorm_aemeasurable_of_joint hT hT₁ (by linarith)
      (neg_neg_of_pos hθ) hr ofReal_ne_top hG
  choose G hG he using fun i => hJoint I hT₀.2 hκ hκ₁ hI k l m i
  let s := cutoffLastBandIndices I.T ϰ m
  let F (z : Z × Ω) := ∑ i ∈ s.filter (fun i => ¬ cutoffLastIsLow i), G i z
  let U (z : Z × Ω) := ∑ i ∈ s.filter cutoffLastIsLow, G i z
  have hF : StronglyMeasurable F := Finset.stronglyMeasurable_fun_sum _ fun i _ => hG i
  have hU : StronglyMeasurable U := Finset.stronglyMeasurable_fun_sum _ fun i _ => hG i
  have heF : ∀ᵐ ω ∂I.P, ∀ z : Z, z.1 ∈ Ioc 0 I.T →
      F (z, ω) = cutoffLastHighSum I ϰ Q k l ω m z.1 z.2 := by
    filter_upwards [ae_all_iff.2 he] with ω hω z hz
    exact Finset.sum_congr rfl fun i _ => hω i z hz
  have heU : ∀ᵐ ω ∂I.P, ∀ z : Z, z.1 ∈ Ioc 0 I.T →
      U (z, ω) = cutoffLastLowSum I ϰ Q k l ω m z.1 z.2 := by
    filter_upwards [ae_all_iff.2 he] with ω hω z hz
    exact Finset.sum_congr rfl fun i _ => hω i z hz
  refine ⟨(hNorm hF).congr (heF.mono fun ω hω =>
    timeRegLrENorm_congr_of_neg r (neg_neg_of_pos hθ) fun t ht => funext fun x => hω (t, x) ht), ?_⟩
  obtain ⟨_, hM, _, _, _⟩ := hMean I hI k l
  obtain ⟨L, hL, heL⟩ := last_joint_linear_sum I hχ hT₀.2 hκ hκ₁ hI k m
  obtain ⟨P, hP, heP⟩ := last_joint_principal I ϰ Q k l m hL heL (hM m)
  refine (hNorm ((hU.add hF).add hP)).congr ?_
  filter_upwards [heF, heU, heP, hEq I hT₀.2 hκ hκ₁ hθ₁ hI k l] with ω hF hU hP hE
  apply timeRegLrENorm_congr_slab_ae (neg_neg_of_pos hθ) r
  have hSlab : ∀ᵐ z : Z ∂((volume.restrict (Ioc 0 I.T)).prod (volume : Measure Torus2)),
      z.1 ∈ Ioc 0 I.T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hSlab, hP] with z hz hPz
  exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (hU z hz) (hF z hz)) hPz).trans
    (hE m z.1 hz z.2).symm

/-- Internal. Time integration of a measurable family of first-chaos rows
retains the Gaussian moment exponent and gains the covariance overlap length. -/
theorem cutoffLast_firstChaos_interval_moment
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {W : Ω → ℝ → TestDual E} (hW : IsCylindricalWiener 𝓕 P W)
    {a b R B : ℝ} (hab : a ≤ b) (hR : 0 ≤ R) (hB : 0 ≤ B)
    {A : ℝ → cylindricalIntervalClosure E} (hInt : IntegrableOn A (Ioc a b) volume)
    (hBound : ∀ t ∈ Ioc a b, ‖A t‖ ≤ B)
    (hLag : ∀ s ∈ Ioc a b, ∀ t ∈ Ioc a b, R < |t - s| → inner ℝ (A s) (A t) = 0)
    {X : ℝ × Ω → ℝ} (hX : Measurable X)
    (hEq : ∀ t ∈ Ioc a b, (fun ω => X (t, ω)) =ᵐ[P] hW.cylindricalIntegration (A t)) :
    (∀ᵐ ω ∂P, IntervalIntegrable (fun t => X (t, ω)) volume a b) ∧
      ∀ p : ℝ, 2 ≤ p → eLpNorm (fun ω => ∫ t in a..b, X (t, ω)) (ofReal p) P ≤
        ofReal (Real.sqrt (p + 2) * Real.sqrt ((b - a) * min (b - a) (2 * R)) * B) := by
  let μ := volume.restrict (Ioc a b)
  let A₀ : cylindricalIntervalClosure E := ∫ t, A t ∂μ
  let : CompleteSpace (cylindricalIntervalClosure E) :=
    (cylindricalIntervalSteps E).isClosed_topologicalClosure.completeSpace_coe
  let I := hW.cylindricalIntegration.toContinuousLinearMap
  have hAE : ∀ᵐ t ∂μ, (fun ω => X (t, ω)) =ᵐ[P] I (A t) :=
    (ae_restrict_mem measurableSet_Ioc).mono hEq
  obtain ⟨hProd, he⟩ :=
    integrable_and_ae_integral_eq_integral_Lp_two_of_joint (I.integrable_comp hInt) hX hAE
  have he' : (fun ω => ∫ t in a..b, X (t, ω)) =ᵐ[P] I A₀ := by
    rw [← I.integral_comp_comm hInt]
    simpa only [intervalIntegral.integral_of_le hab] using he
  have hSq : ‖A₀‖ ^ 2 ≤ (b - a) * min (b - a) (2 * R) * B ^ 2 :=
    norm_setIntegral_Ioc_sq_le_of_inner_eq_zero hab hR (sq_nonneg B) hInt
      (fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hBound t ht) 2) hLag
  have hNonneg : 0 ≤ (b - a) * min (b - a) (2 * R) :=
    mul_nonneg (sub_nonneg.mpr hab) (le_min (sub_nonneg.mpr hab) (by positivity))
  have hA₀ : ‖A₀‖ ≤ Real.sqrt ((b - a) * min (b - a) (2 * R)) * B := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hB)).mp
    rwa [mul_pow, Real.sq_sqrt hNonneg]
  refine ⟨hProd.prod_left_ae.mono (fun _ h =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 h), fun p hp => ?_⟩
  have hRep : (fun ω => hW.cylindricalIntegration A₀ ω - hW.cylindricalIntegration 0 ω) =ᵐ[P]
      fun ω => ∫ t in a..b, X (t, ω) := by
    filter_upwards [he', Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)] with ω ht h0
    simp only [map_zero, h0, Pi.zero_apply, sub_zero]
    exact ht.symm
  rw [← eLpNorm_congr_ae hRep]
  refine (hW.eLpNorm_sub_cylindricalIntegration_le_sqrt_add_two A₀ 0 hp).trans ?_
  apply ofReal_le_ofReal
  rw [sub_zero, mul_assoc]
  exact mul_le_mul_of_nonneg_left hA₀ (Real.sqrt_nonneg _)

private theorem last_lpTwo_sections {A D E : Type*} [MeasurableSpace A] [MeasurableSpace D]
    [NormedAddCommGroup E] {μ : Measure D} [SFinite μ] [SecondCountableTopology (Lp E 2 μ)]
    {F : A × D → E} (hF : StronglyMeasurable F)
    (hLp : ∀ a, MemLp (fun v => F (a, v)) 2 μ) :
    StronglyMeasurable (fun a => (hLp a).toLp (fun v => F (a, v))) := by
  let L := Lp E 2 μ
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  let X (a : A) : L := (hLp a).toLp (fun v => F (a, v))
  have hd (b : L) : Measurable (fun a => dist (X a) b) := by
    let G (v : A × D) := F v - b v.2
    have hm : StronglyMeasurable G :=
      hF.sub ((Lp.stronglyMeasurable b).comp_measurable measurable_snd)
    have he (a : A) : dist (X a) b =
        ((∫⁻ z, ‖G (a, z)‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)).toReal := by
      let hg := (hLp a).sub (Lp.memLp b)
      have h := MemLp.toLp_sub (hLp a) (Lp.memLp b)
      rw [Lp.toLp_coeFn] at h
      rw [dist_eq_norm]
      change ‖X a - b‖ = _
      rw [← h, Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)
        hg.aestronglyMeasurable, ENNReal.toReal_ofNat]
      rfl
    simp_rw [he]
    exact ((hm.enorm.pow_const (2 : ℝ)).lintegral_prod_right'.pow_const _).ennreal_toReal
  apply Measurable.stronglyMeasurable
  apply measurable_of_isOpen
  intro s hs
  let U := {v : Set L | ∃ a r, v = Metric.ball a r ∧ v ⊆ s}
  have hu : ⋃₀ U = s := by
    apply le_antisymm
    · exact sUnion_subset fun _ ⟨_, _, _, h⟩ => h
    · intro v hv
      obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hs v hv
      exact mem_sUnion.2 ⟨_, ⟨v, r, rfl, h⟩, Metric.mem_ball_self hr⟩
  obtain ⟨V, hV, hVU, hv⟩ := TopologicalSpace.isOpen_sUnion_countable U
    (fun _ ⟨_, _, h, _⟩ => h.symm ▸ Metric.isOpen_ball)
  rw [← hu, ← hv, preimage_sUnion]
  apply MeasurableSet.biUnion hV
  intro v hv
  obtain ⟨a, r, rfl, _⟩ := hVU hv
  exact measurableSet_lt (hd a) measurable_const

/-- Internal. A jointly measurable deterministic row with a past and lag support
bound yields first-chaos interval moments for its realized scalar field. -/
theorem cutoffLast_kernel_interval_moment
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {W : Ω → ℝ → TestDual E} (hW : IsCylindricalWiener 𝓕 P W)
    {a b R B : ℝ} (hab : a ≤ b) (hR : 0 ≤ R) (hB : 0 ≤ B)
    {K : ℝ × Z → E} (hK : StronglyMeasurable K)
    (hLp : ∀ t, MemLp (fun v => K (t, v)) 2 (volume : Measure Z))
    (hSupp : ∀ t v, v.1 ∉ Ioc 0 t → K (t, v) = 0)
    (hLag : ∀ t ∈ Ioc a b, ∀ v, R < t - v.1 → K (t, v) = 0)
    (hBound : ∀ t ∈ Ioc a b, eLpNorm (fun v => K (t, v)) 2 volume ≤ ofReal B)
    {X : ℝ × Ω → ℝ} (hX : Measurable X)
    (hEq : ∀ t ∈ Ioc a b,
      ∃ A : cylindricalIntervalClosure E, (A : Lp E 2 (volume : Measure Z)) =ᵐ[volume]
        (fun v => K (t, v)) ∧ (fun ω => X (t, ω)) =ᵐ[P] hW.cylindricalIntegration A) :
    (∀ᵐ ω ∂P, IntervalIntegrable (fun t => X (t, ω)) volume a b) ∧
      ∀ p : ℝ, 2 ≤ p → eLpNorm (fun ω => ∫ t in a..b, X (t, ω)) (ofReal p) P ≤
        ofReal (Real.sqrt (p + 2) * Real.sqrt ((b - a) * min (b - a) (2 * R)) * B) := by
  let L := Lp E 2 (volume : Measure Z)
  let C := cylindricalIntervalClosure E
  let : SecondCountableTopology E :=
    (Module.finBasis ℝ E).equivFunL.toHomeomorph.secondCountableTopology
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology L := Lp.SecondCountableTopology
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  let F (t : ℝ) : L := (hLp t).toLp (fun v => K (t, v))
  let A (t : ℝ) : C :=
    ⟨F t, mem_cylindricalIntervalClosure_of_memLp_slab t (hLp t) (hSupp t)⟩
  have hA : StronglyMeasurable A :=
    (last_lpTwo_sections hK hLp).measurable.subtype_mk.stronglyMeasurable
  have hNorm (t : ℝ) (ht : t ∈ Ioc a b) : ‖A t‖ ≤ B := by
    change ‖F t‖ ≤ B
    rw [Lp.norm_toLp]
    exact (ENNReal.toReal_mono ofReal_ne_top (hBound t ht)).trans_eq (toReal_ofReal hB)
  have hI : IntegrableOn A (Ioc a b) :=
    Measure.integrableOn_of_bounded (M := B) (by rw [Real.volume_Ioc]; exact ofReal_ne_top)
      hA.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono hNorm)
  have hRep (t : ℝ) (ht : t ∈ Ioc a b) :
      (fun ω => X (t, ω)) =ᵐ[P] hW.cylindricalIntegration (A t) := by
    obtain ⟨U, hU, he⟩ := hEq t ht
    have ha : U = A t := Subtype.ext (Lp.ext (hU.trans (hLp t).coeFn_toLp.symm))
    rwa [← ha]
  apply cutoffLast_firstChaos_interval_moment hW hab hR hB hI hNorm ?_ hX hRep
  intro s hs t ht hGap
  change inner ℝ (F s) (F t) = 0
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [(hLp s).coeFn_toLp, (hLp t).coeFn_toLp] with v hvs hvt
  change inner ℝ (F s v) (F t v) = 0
  change F s v = _ at hvs
  change F t v = _ at hvt
  rw [hvs, hvt]
  by_cases hSt : s ≤ t
  · rw [abs_of_nonneg (sub_nonneg.mpr hSt)] at hGap
    by_cases hvs : v.1 ≤ s
    · rw [hLag t ht v (by linarith), inner_zero_right]
    · rw [hSupp s v (fun h => hvs h.2), inner_zero_left]
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hSt))] at hGap
    by_cases hvt : v.1 ≤ t
    · rw [hLag s hs v (by linarith), inner_zero_left]
    · rw [hSupp t v (fun h => hvt h.2), inner_zero_right]

/-- Internal. Testing a noise field against a bounded measurable family of
adjoint rows commutes with integration over a finite source measure. -/
theorem cutoffLast_integrate_wiener_rows
    {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {μ : Measure A} [IsFiniteMeasure μ]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {W : Ω → ℝ → TestDual E} (hW : IsCylindricalWiener 𝓕 P W)
    {T B : ℝ} (hB : 0 ≤ B) {K : A × Z → E} (hK : StronglyMeasurable K)
    (hLp : ∀ a, MemLp (fun v => K (a, v)) 2 (volume : Measure Z))
    (hSupp : ∀ a v, v.1 ∉ Ioc 0 T → K (a, v) = 0)
    (hBound : ∀ a, eLpNorm (fun v => K (a, v)) 2 volume ≤ ofReal B)
    (hKI : Integrable K (μ.prod (volume : Measure Z)))
    {X : A × Ω → ℝ} (hX : Measurable X)
    (hEq : ∀ᵐ a ∂μ, ∃ F : cylindricalIntervalClosure E,
      (F : Lp E 2 (volume : Measure Z)) =ᵐ[volume] (fun v => K (a, v)) ∧
      (fun ω => X (a, ω)) =ᵐ[P] hW.cylindricalIntegration F) :
    Integrable X (μ.prod P) ∧ ∃ F : cylindricalIntervalClosure E,
      (F : Lp E 2 (volume : Measure Z)) =ᵐ[volume] (fun v => ∫ a, K (a, v) ∂μ) ∧
      (fun ω => ∫ a, X (a, ω) ∂μ) =ᵐ[P] hW.cylindricalIntegration F := by
  let L := Lp E 2 (volume : Measure Z)
  let C := cylindricalIntervalClosure E
  let : SecondCountableTopology E :=
    (Module.finBasis ℝ E).equivFunL.toHomeomorph.secondCountableTopology
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology L := Lp.SecondCountableTopology
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  let : CompleteSpace C :=
    (cylindricalIntervalSteps E).isClosed_topologicalClosure.completeSpace_coe
  let f (a : A) : C :=
    ⟨(hLp a).toLp (fun v => K (a, v)), mem_cylindricalIntervalClosure_of_memLp_slab T
      (hLp a) (hSupp a)⟩
  have hf : StronglyMeasurable f :=
    (last_lpTwo_sections hK hLp).measurable.subtype_mk.stronglyMeasurable
  have hi : Integrable f μ := by
    refine Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ fun a => ?_)
    change ‖(hLp a).toLp (fun v => K (a, v))‖ ≤ B
    rw [Lp.norm_toLp]
    exact (toReal_mono ofReal_ne_top (hBound a)).trans_eq (toReal_ofReal hB)
  let I := hW.cylindricalIntegration.toContinuousLinearMap
  have he : ∀ᵐ a ∂μ, (fun ω => X (a, ω)) =ᵐ[P] I (f a) := by
    filter_upwards [hEq] with a ha
    obtain ⟨g, hg, hXg⟩ := ha
    have eg : g = f a := Subtype.ext (Lp.ext (hg.trans (hLp a).coeFn_toLp.symm))
    rwa [← eg]
  obtain ⟨hProd, hRep⟩ :=
    integrable_and_ae_integral_eq_integral_Lp_two_of_joint (I.integrable_comp hi) hX he
  refine ⟨hProd, ∫ a, f a ∂μ, ae_integral_cylindricalIntervalClosure hi hKI
    (ae_of_all _ fun a => (hLp a).coeFn_toLp.symm), ?_⟩
  change (fun ω => ∫ a, X (a, ω) ∂μ) =ᵐ[P] I (∫ a, f a ∂μ)
  rw [← I.integral_comp_comm hi]
  exact hRep

private theorem last_bounded_support {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    {μ : Measure A} {D : Set A} (hD : MeasurableSet D) (hfin : μ D ≠ ⊤)
    {f : A → E} (hf : StronglyMeasurable f) {B : ℝ}
    (hn : ∀ z, ‖f z‖ ≤ B) (hs : ∀ z ∉ D, f z = 0) (p : ℝ≥0∞) :
    MemLp f p μ ∧ eLpNorm f p μ ≤ ofReal B * (μ D) ^ p.toReal⁻¹ := by
  let : IsFiniteMeasure (μ.restrict D) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.2 hfin⟩
  have he : D.indicator f = f := funext fun z => by
    by_cases hz : z ∈ D
    · exact indicator_of_mem hz f
    · rw [indicator_of_notMem hz, hs z hz]
  have hm : MemLp f p (μ.restrict D) :=
    MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ hn)
  refine ⟨he ▸ (memLp_indicator_iff_restrict hD.nullMeasurableSet).2 hm, ?_⟩
  rw [← he, eLpNorm_indicator_eq_eLpNorm_restrict hD.nullMeasurableSet]
  have hh := eLpNorm_le_of_ae_enorm_bound (μ := μ.restrict D) (p := p)
    hf.aestronglyMeasurable (C := ofReal B)
    (ae_of_all _ fun z => by rw [← ofReal_norm]; exact ofReal_le_ofReal (hn z))
  change eLpNorm f p (μ.restrict D) ≤ ofReal B * (μ.restrict D) univ ^ p.toReal⁻¹ at hh
  simpa only [Measure.restrict_apply_univ] using hh

private theorem last_one_indicator_le {A : Type*} (s : Set A) (x : A) :
    s.indicator (fun _ => (1 : ℝ)) x ≤ 1 := by
  by_cases hx : x ∈ s <;> simp [hx]

private theorem last_tested_row_eq {A : Type*} [MeasurableSpace A]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {μ : Measure A} {F : Fin (Module.finrank ℝ E) → Lp E 2 μ}
    {K : A → E →L[ℝ] E} (u : E)
    (hF : ∀ i, F i =ᵐ[μ] fun z => (K z).adjoint (stdOrthonormalBasis ℝ E i)) :
    (↑(∑ i, inner ℝ u (stdOrthonormalBasis ℝ E i) • F i) : A → E) =ᵐ[μ]
      (fun z => (K z).adjoint u) := by
  let e := stdOrthonormalBasis ℝ E
  let c (i : Fin (Module.finrank ℝ E)) := inner ℝ u (e i)
  have hs (i : Fin (Module.finrank ℝ E)) := Lp.coeFn_smul (c i) (F i)
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => c i • F i),
    ae_all_iff.2 hs, ae_all_iff.2 hF] with z h hz he
  change ((∑ i, c i • F i : Lp E 2 μ) : A → E) z = (K z).adjoint u
  rw [h]
  calc
    _ = ∑ i, c i • ((K z).adjoint (e i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hz i, Pi.smul_apply, he i]
    _ = _ := by
      simp_rw [← map_smul]
      rw [← map_sum]
      exact congrArg (K z).adjoint (by simpa only [c, real_inner_comm u] using e.sum_repr' u)

/-- Internal. Testing the surviving linear leg against a deterministic bounded
source field gives a first-chaos integral with the integrated adjoint row. -/
theorem eventually_cutoffLast_tested_source_firstChaos (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop,
      ∀ {Ω : Type uΩ} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → ∀ (hI : I.Admissible C₀ ϰ T₀),
        ∀ (m j : ℕ) (t : ℝ), t ∈ Ioc 0 I.T →
          ∀ (v : Z → Y), StronglyMeasurable v → (∃ B, ∀ z, ‖v z‖ ≤ B) →
          let D := Ioo 0 t ×ˢ (univ : Set Torus2)
          let μ := (volume : Measure Z).restrict D
          let K (z u : Z) := (cutoffDerivativeSourceKernel I m j none z u).adjoint (v z)
          let X (z : Z) (ω : Ω) := inner ℝ (v z) ((I.D ϰ ω m).ansatz.linear j z.1 z.2)
          letI : IsProbabilityMeasure I.P := hI.1
          (∀ᵐ ω ∂I.P, Integrable (fun z => X z ω) μ) ∧
            ∃ F : cylindricalIntervalClosure Y,
              (F : Lp Y 2 (volume : Measure Z)) =ᵐ[volume] (fun u => ∫ z, K z u ∂μ) ∧
              (fun ω => ∫ z, X z ω ∂μ) =ᵐ[I.P] hI.2.1.cylindricalIntegration F := by
  filter_upwards [eventually_cutoffDerivativeSourceKernel_norm_le S hχ] with C₀ hOp
  obtain ⟨C, hC, hOp⟩ := hOp
  intro Ω _ I ϰ T₀ hT₀ hκ hκ₁ hI m j t ht v hv hb D μ K X
  let : IsProbabilityMeasure I.P := hI.1
  let : NormedAddCommGroup (Y →L[ℝ] Y) := inferInstance
  let ν : Measure Z := volume
  let E := Ioc 0 I.T ×ˢ (univ : Set Torus2)
  have hD : MeasurableSet D := measurableSet_Ioo.prod MeasurableSet.univ
  have hE : MeasurableSet E := measurableSet_Ioc.prod MeasurableSet.univ
  let : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ, show D = Ioo 0 t ×ˢ _ from rfl, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ofReal_lt_top (measure_lt_top _ _)⟩
  have hFin : ν E ≠ ⊤ := by
    rw [show ν E = volume (Ioc 0 I.T ×ˢ (univ : Set Torus2)) from rfl,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    exact ENNReal.mul_ne_top ofReal_ne_top (measure_ne_top _ _)
  obtain ⟨B, hB⟩ := hb
  let B₀ := C * I.T ^ (-deltaLossOf ϰ) * d j ^ 2
  have hT := hI.2.2.1.1
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hK : StronglyMeasurable (fun zu : Z × Z => K zu.1 zu.2) := by
    have hA := (ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp_stronglyMeasurable
      (stronglyMeasurable_cutoffDerivativeSourceKernel I hχ hI m j none)
    exact (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
      (hA.prodMk (hv.comp_measurable measurable_fst))
  have hSupp (z u : Z) (hu : u ∉ E) : K z u = 0 := by
    have h : ¬ (0 < u.1 ∧ u.1 < z.1 ∧ z.1 ≤ I.T) :=
      fun h => hu ⟨⟨h.1, h.2.1.le.trans h.2.2⟩, mem_univ _⟩
    simp only [K, cutoffDerivativeSourceKernel_eq_zero_of_notMem I m j none z u h,
      map_zero, zero_apply]
  have hKb (z u : Z) : ‖K z u‖ ≤ B₀ * max B 0 := by
    let A := cutoffDerivativeSourceKernel I m j none z u
    have hA : ‖A‖ ≤ B₀ := by
      refine (hOp I hT₀ hI m j none z u).trans ?_
      apply mul_le_of_le_one_right hB₀
      exact last_one_indicator_le _ _
    change ‖A.adjoint (v z)‖ ≤ _
    have hAe : ‖A.adjoint‖ = ‖A‖ := (ContinuousLinearMap.adjoint (𝕜 := ℝ)).norm_map A
    refine (A.adjoint.le_opNorm (v z)).trans ?_
    rw [hAe]
    exact mul_le_mul hA ((hB z).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
  have hK₁ (z : Z) (p : ℝ≥0∞) := last_bounded_support (μ := ν) hE hFin
    (hK.comp_measurable (measurable_prodMk_left (x := z)))
    (hKb z) (hSupp z) p
  have hKI : Integrable (fun zu : Z × Z => K zu.1 zu.2) (μ.prod ν) := by
    refine (memLp_one_iff_integrable).1 (last_bounded_support (μ := μ.prod ν)
      (MeasurableSet.univ.prod hE) (by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top (measure_ne_top _ _) hFin) hK
      (fun zu => hKb zu.1 zu.2) (fun zu h => hSupp zu.1 zu.2
        fun he => h ⟨mem_univ _, he⟩) 1).1
  let J := ofReal (B₀ * max B 0) * (ν E) ^ ((2 : ℝ≥0∞).toReal⁻¹)
  have hJ : J ≠ ⊤ := ENNReal.mul_ne_top ofReal_ne_top
    (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr toReal_nonneg) hFin).ne
  obtain ⟨U, _, hU, _, heU⟩ := exists_joint_cutoffDerivativeLinearBand I hχ hT₀ hκ hκ₁
    hI m j (0 : Fin 2)
  let X' (p : Z × Ω) := inner ℝ (v p.1) (U p)
  let : MeasurableSpace ℝ := borel ℝ
  let hXm : StronglyMeasurable X' :=
    (hv.comp_measurable measurable_fst).inner hU
  have hTest : ∀ᵐ z ∂μ, ∃ F : cylindricalIntervalClosure Y,
      (F : Lp Y 2 ν) =ᵐ[ν] (fun u => K z u) ∧
      (fun ω => X' (z, ω)) =ᵐ[I.P] hI.2.1.cylindricalIntegration F := by
    filter_upwards [ae_restrict_mem (μ := ν) hD] with z hz
    have hz' : z.1 ∈ Ioc 0 I.T := ⟨hz.1.1, hz.1.2.le.trans ht.2⟩
    obtain ⟨F, hF, heF⟩ := exists_ae_cutoffDerivative_sourceRows I hχ hT₀ hκ hκ₁ hI m j none z hz'
    let V := cylindricalVectorTest F (innerSL ℝ (v z))
    refine ⟨V, ?_, ?_⟩
    · have hV : (V : Lp Y 2 ν) = ∑ a, inner ℝ (v z) (stdOrthonormalBasis ℝ Y a) •
          (F a : Lp Y 2 ν) := by
        change (cylindricalIntervalClosure Y).subtype
          (∑ a, inner ℝ (v z) (stdOrthonormalBasis ℝ Y a) • F a) = _
        rw [map_sum]
        simp only [map_smul, Submodule.subtype_apply]
      rw [hV]
      exact last_tested_row_eq (v z) hF
    · have hX' : (fun ω => X' (z, ω)) =ᵐ[I.P]
          (fun ω => innerSL ℝ (v z) (hI.2.1.cylindricalVectorIntegral F ω)) := by
        filter_upwards [heU, heF] with ω hU hF
        exact congrArg (inner ℝ (v z)) ((hU z hz').1.trans hF)
      exact hX'.trans (hI.2.1.ae_apply_cylindricalVectorIntegral F (innerSL ℝ (v z)))
  obtain ⟨hXI, F, hF, heF⟩ :=
    cutoffLast_integrate_wiener_rows hI.2.1 (T := I.T) (B := J.toReal) toReal_nonneg hK
      (fun z => (hK₁ z 2).1) (fun z u hu => hSupp z u fun h => hu h.1)
      (fun z => by rw [ofReal_toReal hJ]; exact (hK₁ z 2).2) hKI hXm.measurable hTest
  have heX : ∀ᵐ ω ∂I.P, (fun z => X' (z, ω)) =ᵐ[μ] (fun z => X z ω) := by
    filter_upwards [heU] with ω hω
    filter_upwards [ae_restrict_mem (μ := ν) hD] with z hz
    exact congrArg (inner ℝ (v z)) (hω z ⟨hz.1.1, hz.1.2.le.trans ht.2⟩).1
  refine ⟨(hXI.prod_left_ae.and heX).mono fun _ h => h.1.congr h.2, F, hF, ?_⟩
  have hCon : (fun ω => ∫ z, X z ω ∂μ) =ᵐ[I.P] (fun ω => ∫ z, X' (z, ω) ∂μ) :=
    heX.mono fun _ h => (integral_congr_ae h).symm
  exact hCon.trans heF

private noncomputable def last_tested_inside (I : Inputs S χ Ω)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m i j q : ℕ)
    (t : ℝ) (x : Torus2) (ℓ : Y₂ →L[ℝ] ℝ) (z : Z) : Y →ₗ[ℝ] ℝ :=
  let e := stdOrthonormalBasis ℝ Y
  let A := cutoffDerivativeSourceKernel I (i + 3) i none (t, x) z
  let V (v : Z) := cutoffDerivativeSourceKernel I m q (some k) z v
  let W (v : Z) := cutoffDerivativeSourceKernel I m j (some l) (t, x) v
  ∑ a : ι, ∑ b : ι, (∫ v : Z, inner ℝ ((V v).adjoint (e a)) ((W v).adjoint (e b))) •
    (ℓ.toLinearMap.comp ((TensorProduct.mk ℝ Y Y).flip (e b))).comp
      (A.toLinearMap.comp (Q.flip (e a)))

private noncomputable def last_inside_test_vector_on (I : Inputs S χ Ω)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m i j q : ℕ)
    (ℓ : Y₂ →L[ℝ] ℝ) (z : Z × Z) : Y :=
  ∑ a : ι, (last_tested_inside I Q k l m i j q z.1.1 z.1.2 ℓ z.2 (stdOrthonormalBasis ℝ Y a)) •
    stdOrthonormalBasis ℝ Y a

private noncomputable abbrev last_inside_test_vector (I : Inputs S χ Ω)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m i j q : ℕ)
    (t : ℝ) (x : Torus2) (ℓ : Y₂ →L[ℝ] ℝ) : Z → Y :=
  last_inside_test_vector_on I Q k l m i j q ℓ ∘ Prod.mk (t, x)

private theorem last_test_vector_inner {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (F : E →ₗ[ℝ] ℝ) (u : E) :
    inner ℝ (∑ a, F (stdOrthonormalBasis ℝ E a) • stdOrthonormalBasis ℝ E a) u = F u := by
  rw [sum_inner]
  simp only [real_inner_smul_left, mul_comm (F _), ← smul_eq_mul, ← map_smul, ← map_sum]
  rw [(stdOrthonormalBasis ℝ E).sum_repr' u]

private theorem last_inside_test_vector_joint (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hI : I.Admissible C₀ ϰ T₀)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m i j q : ℕ)
    (ℓ : Y₂ →L[ℝ] ℝ) :
    StronglyMeasurable (last_inside_test_vector_on I Q k l m i j q ℓ) := by
  let e := stdOrthonormalBasis ℝ Y
  let A (z : Z × Z) := cutoffDerivativeSourceKernel I (i + 3) i none z.1 z.2
  let V (z : Z × Z) := cutoffDerivativeSourceKernel I m q (some k) z.1 z.2
  let W (z : Z × Z) := cutoffDerivativeSourceKernel I m j (some l) z.1 z.2
  have hA : StronglyMeasurable A := stronglyMeasurable_cutoffDerivativeSourceKernel I hχ hI
    (i + 3) i none
  have hV : StronglyMeasurable V := stronglyMeasurable_cutoffDerivativeSourceKernel I hχ hI m q
    (some k)
  have hW : StronglyMeasurable W := stronglyMeasurable_cutoffDerivativeSourceKernel I hχ hI m j
    (some l)
  have hAdj (u : Y) : Continuous (fun A : Y →L[ℝ] Y => A.adjoint u) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.clm_apply continuous_const
  have hC (a b : ι) :
      StronglyMeasurable (fun z : Z × Z => ∫ v : Z, inner ℝ ((V (z.2, v)).adjoint (e a))
        ((W (z.1, v)).adjoint (e b))) := by
    have he : StronglyMeasurable (fun p : (Z × Z) × Z =>
        inner ℝ ((V (p.1.2, p.2)).adjoint (e a)) ((W (p.1.1, p.2)).adjoint (e b))) :=
      ((hAdj (e a)).comp_stronglyMeasurable (hV.comp_measurable
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).inner
        ((hAdj (e b)).comp_stronglyMeasurable (hW.comp_measurable
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
    exact he.integral_prod_right'
  have hB (c a b : ι) :
      StronglyMeasurable (fun z => ℓ (A z (Q (e c) (e a)) ⊗ₜ[ℝ] e b)) :=
    ℓ.continuous.comp_stronglyMeasurable
      ((TensorProduct.mk ℝ Y Y).toContinuousBilinearMap.continuous₂.comp_stronglyMeasurable
        (((continuous_id.clm_apply continuous_const).comp_stronglyMeasurable hA).prodMk
          stronglyMeasurable_const))
  have hM (c : ι) :
      StronglyMeasurable (fun z : Z × Z =>
        last_tested_inside I Q k l m i j q z.1.1 z.1.2 ℓ z.2 (e c)) := by
    simp only [last_tested_inside, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, LinearMap.flip_apply, TensorProduct.mk_apply, smul_eq_mul]
    exact Finset.stronglyMeasurable_fun_sum _ fun a _ =>
      Finset.stronglyMeasurable_fun_sum _ fun b _ => (hC a b).mul (hB c a b)
  exact Finset.stronglyMeasurable_fun_sum _ fun c _ => (hM c).smul_const (e c)

private theorem last_inside_test_vector_measurable (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hI : I.Admissible C₀ ϰ T₀)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m i j q : ℕ)
    (t : ℝ) (x : Torus2) (ℓ : Y₂ →L[ℝ] ℝ) :
    StronglyMeasurable (last_inside_test_vector I Q k l m i j q t x ℓ) :=
  (last_inside_test_vector_joint I hχ hI Q k l m i j q ℓ).comp_measurable measurable_prodMk_left

private theorem last_inside_test_vector_bounded (I : Inputs S χ Ω)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m i j q : ℕ)
    (t : ℝ) (x : Torus2) (ℓ : Y₂ →L[ℝ] ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ z, ‖cutoffDerivativeSourceKernel I (i + 3) i none (t, x) z‖ ≤ C)
    (hV : ∀ z v, ‖cutoffDerivativeSourceKernel I m q (some k) z v‖ ≤ C)
    (hW : ∀ v, ‖cutoffDerivativeSourceKernel I m j (some l) (t, x) v‖ ≤ C) :
    ∃ B, ∀ z, ‖last_inside_test_vector I Q k l m i j q t x ℓ z‖ ≤ B := by
  let e := stdOrthonormalBasis ℝ Y
  let A (z : Z) := cutoffDerivativeSourceKernel I (i + 3) i none (t, x) z
  let V (z v : Z) := cutoffDerivativeSourceKernel I m q (some k) z v
  let W (v : Z) := cutoffDerivativeSourceKernel I m j (some l) (t, x) v
  let ν : Measure Z := volume
  let E := Ioc 0 I.T ×ˢ (univ : Set Torus2)
  have hE : MeasurableSet E := measurableSet_Ioc.prod MeasurableSet.univ
  have hFin : ν E ≠ ⊤ := by
    rw [show ν E = volume (Ioc 0 I.T ×ˢ (univ : Set Torus2)) from rfl,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    exact ENNReal.mul_ne_top ofReal_ne_top (measure_ne_top _ _)
  let : IsFiniteMeasure (ν.restrict E) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.2 hFin⟩
  let B (c a : ι) := ‖ℓ‖ * (C * ‖Q (e c) (e a)‖)
  let D := (ν.restrict E).real univ * (C * C)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hC' (z : Z) (a b : ι) :
      ‖∫ v : Z, inner ℝ ((V z v).adjoint (e a)) ((W v).adjoint (e b))‖ ≤ D := by
    let f (v : Z) := inner ℝ ((V z v).adjoint (e a)) ((W v).adjoint (e b))
    have he : E.indicator f = f := funext fun v => by
      by_cases hv : v ∈ E
      · exact indicator_of_mem hv f
      have h : ¬ (0 < v.1 ∧ v.1 < z.1 ∧ z.1 ≤ I.T) :=
        fun h => hv ⟨⟨h.1, h.2.1.le.trans h.2.2⟩, mem_univ _⟩
      rw [indicator_of_notMem hv]
      simp only [f, V, cutoffDerivativeSourceKernel_eq_zero_of_notMem I m q (some k) z v h,
        map_zero, zero_apply, inner_zero_left]
    change ‖∫ v, f v ∂ν‖ ≤ D
    rw [← he, integral_indicator hE]
    refine (norm_integral_le_of_norm_le_const (C := C * C)
      (μ := ν.restrict E) (ae_of_all _ fun v => ?_)).trans_eq ?_
    · have hVA : ‖(V z v).adjoint‖ ≤ C :=
        ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).norm_map (V z v)).le.trans (hV z v)
      have hWA : ‖(W v).adjoint‖ ≤ C :=
        ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).norm_map (W v)).le.trans (hW v)
      have hVa := ((V z v).adjoint.le_opNorm (e a)).trans
        (mul_le_mul_of_nonneg_right hVA (norm_nonneg _))
      have hWb := ((W v).adjoint.le_opNorm (e b)).trans
        (mul_le_mul_of_nonneg_right hWA (norm_nonneg _))
      simp only [e.norm_eq_one, mul_one] at hVa hWb
      exact (norm_inner_le_norm _ _).trans (mul_le_mul hVa hWb (norm_nonneg _) hC)
    · exact mul_comm _ _
  have hB (z : Z) (c a b : ι) : ‖ℓ (A z (Q (e c) (e a)) ⊗ₜ[ℝ] e b)‖ ≤ B c a := by
    refine (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [TensorProduct.norm_tmul, e.norm_eq_one, mul_one]
    exact ((A z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA z) (norm_nonneg _))
  refine ⟨∑ c : ι, ∑ a : ι, ∑ _b : ι, D * B c a, fun z => ?_⟩
  unfold last_inside_test_vector last_inside_test_vector_on Function.comp
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [norm_smul, (stdOrthonormalBasis ℝ Y).norm_eq_one, mul_one]
  simp only [last_tested_inside, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, LinearMap.flip_apply, TensorProduct.mk_apply, smul_eq_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_))
  rw [norm_mul]
  exact mul_le_mul (hC' z a b) (hB z c a b) (norm_nonneg _) hD

/-- Internal. The tested derivative-inside row with its source covariance
integrated before taking the surviving Wiener integral. -/
noncomputable def cutoffLastInsideTestRow (I : Inputs S χ Ω)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m i j p q : ℕ)
    (t : ℝ) (x : Torus2) (ℓ : Y₂ →L[ℝ] ℝ) (u : Z) : Y :=
  ∫ z in Ioo 0 t ×ˢ (univ : Set Torus2),
    (cutoffDerivativeSourceKernel I m p none z u).adjoint
      (last_inside_test_vector I Q k l m i j q t x ℓ z)

/-- Internal. The actual derivative-inside contraction of a band belongs to the
first chaos and has the integrated tested adjoint row. -/
theorem eventually_cutoffLastInsideBand_firstChaos (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop,
      ∀ {Ω : Type uΩ} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → thetaOf ϰ ≤ 1 / 2 →
        ∀ (hI : I.Admissible C₀ ϰ T₀) (k l : Fin 2) (m : ℕ)
          (s : ParacontrolledResonantPairs I.T (thetaOf ϰ) × ℕ × ℕ)
          (t : ℝ), t ∈ Ioc 0 I.T → ∀ (x : Torus2) (ℓ : Y₂ →L[ℝ] ℝ),
            letI : IsProbabilityMeasure I.P := hI.1
            let i := s.1.1.1
            let j := s.1.1.2
            let p := s.2.1
            let q := s.2.2
            ∃ F : cylindricalIntervalClosure Y,
              (F : Lp Y 2 (volume : Measure Z)) =ᵐ[volume]
                cutoffLastInsideTestRow I Q k l m i j p q t x ℓ ∧
              (fun ω => ℓ (∫ η, cutoffDerivativeTripleBand I ϰ Q k l m i j p q ω η η t x ∂I.P))
                =ᵐ[I.P] hI.2.1.cylindricalIntegration F := by
  filter_upwards [eventually_cutoffLastInside_expand S hχ Q,
    eventually_cutoffLastInsideSource_covariance S hχ Q,
    eventually_cutoffDerivativeSourceKernel_norm_le S hχ,
    eventually_cutoffLast_tested_source_firstChaos S hχ] with C₀ hExp hCov hRows hWiener
  obtain ⟨C, hC, hRows⟩ := hRows
  intro Ω _ I ϰ T₀ hT₀ hκ hκ₁ hθ hI k l m s t ht x ℓ i j p q
  let : IsProbabilityMeasure I.P := hI.1
  let D := Ioo 0 t ×ˢ (univ : Set Torus2)
  let μ := (volume : Measure Z).restrict D
  let e := stdOrthonormalBasis ℝ Y
  let Λ := C * I.T ^ (-deltaLossOf ϰ)
  let B := Λ * (d i ^ 2 + d j ^ 3 + d q ^ 3)
  have hT := hI.2.2.1.1
  have hΛ : 0 ≤ Λ := by dsimp only [Λ]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hAll (r v : Z) (m₀ a : ℕ) (w : Option (Fin 2)) :
      ‖cutoffDerivativeSourceKernel I m₀ a w r v‖ ≤ Λ * d a ^ (w.elim 2 fun _ => 3) := by
    refine (hRows I hT₀ hI m₀ a w r v).trans ?_
    exact mul_le_of_le_one_right (by positivity : 0 ≤ Λ * d a ^ (w.elim 2 fun _ => 3))
      (last_one_indicator_le _ _)
  have hA (z : Z) : ‖cutoffDerivativeSourceKernel I (i + 3) i none (t, x) z‖ ≤ B := by
    refine (hAll (t, x) z (i + 3) i none).trans ?_
    exact mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))) hΛ
  have hV (z v : Z) : ‖cutoffDerivativeSourceKernel I m q (some k) z v‖ ≤ B := by
    refine (hAll z v m q (some k)).trans ?_
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hΛ
  have hL (v : Z) : ‖cutoffDerivativeSourceKernel I m j (some l) (t, x) v‖ ≤ B := by
    refine (hAll (t, x) v m j (some l)).trans ?_
    exact mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))) hΛ
  let U := last_inside_test_vector I Q k l m i j q t x ℓ
  have hU := last_inside_test_vector_measurable I hχ hI Q k l m i j q t x ℓ
  have hUb := last_inside_test_vector_bounded I Q k l m i j q t x ℓ hB hA hV hL
  obtain ⟨_, F, hF, heF⟩ := hWiener I hT₀ hκ hκ₁ hI m p t ht U hU hUb
  refine ⟨F, hF, ?_⟩
  let G (ω η : Ω) := cutoffDerivativeTripleBand I ϰ Q k l m i j p q ω η η t x
  let J (ω : Ω) (z : Z) (η : Ω) := cutoffLastInsideSource I ϰ Q k l m i j p q ω t x z η
  let X (ω : Ω) (z : Z) := inner ℝ (U z) ((I.D ϰ ω m).ansatz.linear p z.1 z.2)
  have he : (fun ω => ℓ (∫ η, G ω η ∂I.P)) =ᵐ[I.P] fun ω => ∫ z, X ω z ∂μ := by
    filter_upwards [hExp I hT₀ hκ hκ₁ hθ hI k l m] with ω hω
    obtain ⟨_, hJs, hGs⟩ := (hω t ht x).2.1 s
    have hJ : Integrable (fun z => ∫ η, J ω z η ∂I.P) μ := hJs.integral_prod_left
    change ℓ (∫ η, G ω η ∂I.P) = _
    rw [hGs, ← ℓ.integral_comp_comm hJ]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume)
      (s := D) (measurableSet_Ioo.prod MeasurableSet.univ)] with z hz
    have ha : ((t, x), z) ∈ {w : Z × Z | 0 < w.2.1 ∧ w.2.1 < w.1.1 ∧ w.1.1 ≤ I.T} :=
      ⟨hz.1.1, hz.1.2, ht.2⟩
    have hOp : cutoffDerivativeSourceKernel I (i + 3) i none (t, x) z =
        dyadicKernel (yKernel I.q I.p) χ (d i) t x z.1 z.2 := by
      unfold cutoffDerivativeSourceKernel
      rw [indicator_of_mem ha]
      exact cutoffDerivativeWordKernel_empty_eq_dyadic I hχ hI.2.2.2.1 le_rfl t z.1 x z.2
    have hMean := (hCov I hT₀ hκ hκ₁ hI k l m i j p q ω t ht x z hz.1).2.1
    change ℓ (∫ η, J ω z η ∂I.P) = X ω z
    rw [hMean, show X ω z =
        last_tested_inside I Q k l m i j q t x ℓ z
          ((I.D ϰ ω m).ansatz.linear p z.1 z.2) from last_test_vector_inner _ _]
    simp only [last_tested_inside, hOp, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      TensorProduct.mk_apply, smul_eq_mul]
    rfl
  exact he.trans heF

private theorem last_covariance_tensor_expand
    (A V W : Y →L[ℝ] Y) :
    let e := stdOrthonormalBasis ℝ Y
    (∑ c : ι, A (V (e c)) ⊗ₜ[ℝ] W (e c)) =
      ∑ a : ι, ∑ b : ι, inner ℝ (V.adjoint (e a)) (W.adjoint (e b)) •
        (A (e a) ⊗ₜ[ℝ] e b) := by
  intro e
  let S₀ : Y₂ := ∑ c : ι, V (e c) ⊗ₜ[ℝ] W (e c)
  let H := TensorProduct.mapL A (ContinuousLinearMap.id ℝ Y)
  have hS : S₀ = ∑ a : ι, ∑ b : ι, inner ℝ (V.adjoint (e a)) (W.adjoint (e b)) •
      (e a ⊗ₜ[ℝ] e b) := by
    calc
      S₀ = ∑ i : ι × ι, inner ℝ (e i.1 ⊗ₜ[ℝ] e i.2) S₀ • (e i.1 ⊗ₜ[ℝ] e i.2) := by
        simpa only [OrthonormalBasis.tensorProduct_apply'] using (e.tensorProduct e).sum_repr' S₀
          |>.symm
      _ = _ := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        congr 1
        simp only [S₀, inner_sum, TensorProduct.inner_tmul, ← V.adjoint_inner_left,
          ← W.adjoint_inner_left]
        rw [← e.sum_inner_mul_inner]
        exact Finset.sum_congr rfl fun c _ => by
          rw [real_inner_comm (e c) (W.adjoint (e b))]
  have he := congrArg H hS
  simpa only [S₀, H, map_sum, map_smul, TensorProduct.mapL_tmul, ContinuousLinearMap.id_apply]
    using he

private theorem last_tested_contraction_eq {D : Type*} [MeasurableSpace D]
    (μ : Measure D) (A : Y →L[ℝ] Y) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (V W : D → Y →L[ℝ] Y) (ℓ : Y₂ →L[ℝ] ℝ) (w : Y)
    (hV : ∀ a b : ι, Integrable (fun v => inner ℝ
      ((V v).adjoint (stdOrthonormalBasis ℝ Y a))
      ((W v).adjoint (stdOrthonormalBasis ℝ Y b))) μ)
    (hB : ∀ b : ι, Integrable (fun v => ℓ
      (A (Q w (V v (stdOrthonormalBasis ℝ Y b))) ⊗ₜ[ℝ] W v (stdOrthonormalBasis ℝ Y b))) μ) :
    let e := stdOrthonormalBasis ℝ Y
    (∑ a : ι, ∑ b : ι, (∫ v, inner ℝ ((V v).adjoint (e a)) ((W v).adjoint (e b)) ∂μ) *
        ℓ (A (Q w (e a)) ⊗ₜ[ℝ] e b)) =
      ∑ c : ι, ∫ v, ℓ (A (Q w (V v (e c))) ⊗ₜ[ℝ] W v (e c)) ∂μ := by
  intro e
  let G (a b : ι) (v : D) := inner ℝ ((V v).adjoint (e a)) ((W v).adjoint (e b)) *
    ℓ (A (Q w (e a)) ⊗ₜ[ℝ] e b)
  let H (c : ι) (v : D) := ℓ (A (Q w (V v (e c))) ⊗ₜ[ℝ] W v (e c))
  have hG (a b : ι) : Integrable (G a b) μ := (hV a b).mul_const _
  have he (v : D) : ∑ a : ι, ∑ b : ι, G a b v = ∑ c : ι, H c v := by
    have hh := congrArg ℓ (last_covariance_tensor_expand
      (A.comp ((Q w).toContinuousLinearMap)) (V v) (W v))
    simp only [map_sum, map_smul, ContinuousLinearMap.comp_apply, smul_eq_mul] at hh
    exact hh.symm
  calc
    _ = ∑ a : ι, ∑ b : ι, ∫ v, G a b v ∂μ := by simp only [G, integral_mul_const]
    _ = ∫ v, ∑ a : ι, ∑ b : ι, G a b v ∂μ := by
      rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => hG a b)]
      exact Finset.sum_congr rfl fun a _ => (integral_finsetSum _ fun b _ => hG a b).symm
    _ = ∫ v, ∑ c : ι, H c v ∂μ := integral_congr_ae (ae_of_all _ he)
    _ = _ := integral_finsetSum _ fun c _ => hB c

private theorem last_noise_kernel_test_exchange
    {D Z₀ E : Type*} [MeasurableSpace D] [MeasurableSpace Z₀] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure D} {ν : Measure Z₀} [SFinite μ] [SFinite ν] {F : D × Z₀ → E}
    (hF : Integrable F (μ.prod ν)) (ℓ : E →L[ℝ] ℝ) :
    (∫ z, ∫ v, ℓ (F (z, v)) ∂ν ∂μ) = ℓ (∫ v, ∫ z, F (z, v) ∂μ ∂ν) := by
  calc
    _ = ℓ (∫ z, ∫ v, F (z, v) ∂ν ∂μ) := by
      rw [← ℓ.integral_comp_comm hF.integral_prod_left]
      exact integral_congr_ae (hF.prod_right_ae.mono fun _ h => ℓ.integral_comp_comm h)
    _ = _ := congrArg ℓ (integral_integral_swap hF)

/-- Internal. The deterministic row that realizes the first-chaos contraction
is the adjoint test of the already estimated one-noise kernel. -/
theorem eventually_cutoffLastInsideTestRow_inner_eq_noiseKernel (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop,
      ∀ {Ω : Type uΩ} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → I.Admissible C₀ ϰ T₀ →
        ∀ (k l : Fin 2) (m i j p q : ℕ) (t : ℝ), t ∈ Ioc 0 I.T →
          ∀ (x : Torus2) (ℓ : Y₂ →L[ℝ] ℝ) (u : Z) (a : Y),
            inner ℝ (cutoffLastInsideTestRow I Q k l m i j p q t x ℓ u) a =
              ℓ (cutoffLastInsideNoiseKernel I Q k l m i j p q t x a u) := by
  filter_upwards [eventually_cutoffDerivativeSourceKernel_norm_le S hχ] with C₀ hOp
  obtain ⟨C, hC, hOp⟩ := hOp
  intro Ω _ I ϰ T₀ hT₀ hI k l m i j p q t ht x ℓ u a
  let : NormedAddCommGroup (Y →L[ℝ] Y) :=
    ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
  let : NormedSpace ℝ (Y →L[ℝ] Y) :=
    ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)
  let : NormedAddCommGroup (Y →L[ℝ] Y →L[ℝ] Y) :=
    ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
  let : CompleteSpace Y₂ := FiniteDimensional.complete ℝ Y₂
  let e := stdOrthonormalBasis ℝ Y
  let D := Ioo 0 t ×ˢ (univ : Set Torus2)
  let E := Ioc 0 I.T ×ˢ (univ : Set Torus2)
  let μ := (volume : Measure Z).restrict D
  let ν : Measure Z := volume
  have hD : MeasurableSet D := measurableSet_Ioo.prod MeasurableSet.univ
  have hE : MeasurableSet E := measurableSet_Ioc.prod MeasurableSet.univ
  let : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ, show D = Ioo 0 t ×ˢ _ from rfl, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ofReal_lt_top (measure_lt_top _ _)⟩
  have hEfin : ν E ≠ ⊤ := by
    rw [show ν E = volume (Ioc 0 I.T ×ˢ (univ : Set Torus2)) from rfl,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    exact ENNReal.mul_ne_top ofReal_ne_top (measure_ne_top _ _)
  let A (z : Z) := cutoffDerivativeSourceKernel I (i + 3) i none (t, x) z
  let U (z : Z) := cutoffDerivativeSourceKernel I m p none z u
  let V (z v : Z) := cutoffDerivativeSourceKernel I m q (some k) z v
  let W (v : Z) := cutoffDerivativeSourceKernel I m j (some l) (t, x) v
  let H (b : ι) (zv : Z × Z) := A zv.1 (Q (U zv.1 a) (V zv.1 zv.2 (e b))) ⊗ₜ[ℝ] W zv.2 (e b)
  let F := last_inside_test_vector I Q k l m i j q t x ℓ
  let Λ := C * I.T ^ (-deltaLossOf ϰ)
  let C₁ := Λ * (d i ^ 2 + d p ^ 2 + d q ^ 3 + d j ^ 3)
  have hT := hI.2.2.1.1
  have hΛ : 0 ≤ Λ := by dsimp only [Λ]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hBd (b : ℕ) (w : Option (Fin 2)) (m' : ℕ) (z v : Z) :
      ‖cutoffDerivativeSourceKernel I m' b w z v‖ ≤ Λ * d b ^ (w.elim 2 fun _ => 3) :=
    (hOp I hT₀ hI m' b w z v).trans
      (mul_le_of_le_one_right (by positivity) (last_one_indicator_le _ _))
  have hAb (z : Z) : ‖A z‖ ≤ C₁ :=
    (hBd i none (i + 3) (t, x) z).trans (mul_le_mul_of_nonneg_left (by
      change d i ^ 2 ≤ d i ^ 2 + d p ^ 2 + d q ^ 3 + d j ^ 3
      exact (((le_add_of_nonneg_right (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))).trans
          (le_add_of_nonneg_right (by positivity)))) hΛ)
  have hUb (z : Z) : ‖U z‖ ≤ C₁ :=
    (hBd p none m z u).trans (mul_le_mul_of_nonneg_left (by
      change d p ^ 2 ≤ d i ^ 2 + d p ^ 2 + d q ^ 3 + d j ^ 3
      exact (((le_add_of_nonneg_left (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))).trans
          (le_add_of_nonneg_right (by positivity)))) hΛ)
  have hVb (z v : Z) : ‖V z v‖ ≤ C₁ :=
    (hBd q (some k) m z v).trans (mul_le_mul_of_nonneg_left (by
      change d q ^ 3 ≤ d i ^ 2 + d p ^ 2 + d q ^ 3 + d j ^ 3
      exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
      hΛ)
  have hWb (v : Z) : ‖W v‖ ≤ C₁ :=
    (hBd j (some l) m (t, x) v).trans (mul_le_mul_of_nonneg_left
      (show d j ^ 3 ≤ d i ^ 2 + d p ^ 2 + d q ^ 3 + d j ^ 3 from
        le_add_of_nonneg_left (by positivity)) hΛ)
  have hW0 (v : Z) (hv : v ∉ E) : W v = 0 :=
    cutoffDerivativeSourceKernel_eq_zero_of_notMem I m j (some l) (t, x) v
      fun h => hv ⟨⟨h.1, h.2.1.le.trans h.2.2⟩, mem_univ _⟩
  have hAm : StronglyMeasurable A :=
    (stronglyMeasurable_cutoffDerivativeSourceKernel I hχ hI (i + 3) i none).comp_measurable
      measurable_prodMk_left
  have hUm : StronglyMeasurable U :=
    (stronglyMeasurable_cutoffDerivativeSourceKernel I hχ hI m p none).comp_measurable
      measurable_prodMk_right
  have hVm : StronglyMeasurable (Function.uncurry V) :=
    stronglyMeasurable_cutoffDerivativeSourceKernel I hχ hI m q (some k)
  have hWm : StronglyMeasurable W :=
    (stronglyMeasurable_cutoffDerivativeSourceKernel I hχ hI m j (some l)).comp_measurable
      measurable_prodMk_left
  have hEval : Continuous (fun w : (Y →L[ℝ] Y) × Y => w.1 w.2) :=
    continuous_fst.clm_apply continuous_snd
  let P (b : ι) (zv : Z × Z) := A zv.1 (Q (U zv.1 a) (V zv.1 zv.2 (e b)))
  have hPm (b : ι) : StronglyMeasurable (P b) :=
    hEval.comp_stronglyMeasurable ((hAm.comp_measurable measurable_fst).prodMk
      (Q.toContinuousBilinearMap.continuous₂.comp_stronglyMeasurable
        (((continuous_id.clm_apply continuous_const).comp_stronglyMeasurable hUm
          |>.comp_measurable measurable_fst).prodMk
            ((continuous_id.clm_apply continuous_const).comp_stronglyMeasurable hVm))))
  have hHm (b : ι) : StronglyMeasurable (H b) :=
    (TensorProduct.mk ℝ Y Y).toContinuousBilinearMap.continuous₂.comp_stronglyMeasurable
      ((hPm b).prodMk ((continuous_id.clm_apply continuous_const).comp_stronglyMeasurable
        hWm |>.comp_measurable measurable_snd))
  let C₂ := C₁ * (‖Q.toContinuousBilinearMap‖ * (C₁ * ‖a‖) * C₁)
  have hQ₀ : 0 ≤ ‖Q.toContinuousBilinearMap‖ := norm_nonneg Q.toContinuousBilinearMap
  have hC₂ : 0 ≤ C₂ :=
    mul_nonneg hC₁ (mul_nonneg (mul_nonneg hQ₀ (mul_nonneg hC₁ (norm_nonneg a))) hC₁)
  have hPb (b : ι) (z v : Z) : ‖P b (z, v)‖ ≤ C₂ := by
    have h₁ := ((U z).le_opNorm a).trans
      (mul_le_mul_of_nonneg_right (hUb z) (norm_nonneg a))
    have h₂ := ((V z v).le_opNorm (e b)).trans
      (mul_le_mul_of_nonneg_right (hVb z v) (norm_nonneg (e b)))
    rw [e.norm_eq_one, mul_one] at h₂
    refine ((A z).le_opNorm _).trans (mul_le_mul (hAb z) ?_ (norm_nonneg _) hC₁)
    refine (Q.toContinuousBilinearMap.le_opNorm₂ _ _).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ hQ₀) h₂ (norm_nonneg _)
      (mul_nonneg hQ₀ (mul_nonneg hC₁ (norm_nonneg a)))
  have hHb (b : ι) (zv : Z × Z) : ‖H b zv‖ ≤ C₂ * C₁ := by
    change ‖P b zv ⊗ₜ[ℝ] W zv.2 (e b)‖ ≤ _
    rw [TensorProduct.norm_tmul]
    have h := (W zv.2).le_opNorm (e b)
    rw [e.norm_eq_one, mul_one] at h
    exact mul_le_mul (hPb b _ _) (h.trans (hWb _)) (norm_nonneg _) hC₂
  have hH0 (b : ι) (zv : Z × Z) (hv : zv.2 ∉ E) : H b zv = 0 := by
    simp only [H, hW0 _ hv, zero_apply, TensorProduct.tmul_zero]
  have hHi (b : ι) : Integrable (H b) (μ.prod ν) := by
    apply memLp_one_iff_integrable.1
    exact (last_bounded_support (μ := μ.prod ν) (MeasurableSet.univ.prod hE)
      (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top (measure_ne_top _ _) hEfin)
      (hHm b) (hHb b) (fun zv h => hH0 b zv fun he => h ⟨mem_univ _, he⟩) 1).1
  have hHsec (b : ι) (z : Z) : Integrable (fun v => H b (z, v)) ν :=
    memLp_one_iff_integrable.1 (last_bounded_support hE hEfin
      ((hHm b).comp_measurable measurable_prodMk_left) (fun v => hHb b (z, v))
      (fun v h => hH0 b (z, v) h) 1).1
  have hCs (z : Z) (b c : ι) : Integrable (fun v =>
      inner ℝ ((V z v).adjoint (e b)) ((W v).adjoint (e c))) ν := by
    let S₀ (v : Z) := inner ℝ ((V z v).adjoint (e b)) ((W v).adjoint (e c))
    have hAdj (w : Y) : Continuous (fun A : Y →L[ℝ] Y => A.adjoint w) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.clm_apply continuous_const
    have hSm : StronglyMeasurable S₀ :=
      ((hAdj _).comp_stronglyMeasurable (hVm.comp_measurable measurable_prodMk_left)).inner
        ((hAdj _).comp_stronglyMeasurable hWm)
    have hS0 (v : Z) (hv : v ∉ E) : S₀ v = 0 := by
      simp only [S₀, hW0 _ hv, map_zero, zero_apply, inner_zero_right]
    refine memLp_one_iff_integrable.1 (last_bounded_support hE hEfin hSm
      (B := C₁ * C₁) ?_ hS0 1).1
    intro v
    have hA (L : Y →L[ℝ] Y) (c : ι) (hL : ‖L‖ ≤ C₁) : ‖L.adjoint (e c)‖ ≤ C₁ := by
      have h := L.adjoint.le_opNorm (e c)
      rw [e.norm_eq_one, mul_one, (ContinuousLinearMap.adjoint (𝕜 := ℝ)).norm_map L] at h
      exact h.trans hL
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (hA _ _ (hVb z v)) (hA _ _ (hWb v)) (norm_nonneg _) hC₁)
  have hSource : Integrable (fun z => (U z).adjoint (F z)) μ := by
    let J (z : Z) := (U z).adjoint (F z)
    have hJ : StronglyMeasurable J := hEval.comp_stronglyMeasurable
      (((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp_stronglyMeasurable hUm).prodMk
        (last_inside_test_vector_measurable I hχ hI Q k l m i j q t x ℓ))
    obtain ⟨B, hB⟩ := last_inside_test_vector_bounded I Q k l m i j q t x ℓ hC₁ hAb hVb hWb
    refine Integrable.of_bound hJ.aestronglyMeasurable (C₁ * max B 0) (ae_of_all _ fun z => ?_)
    have h := (U z).adjoint.le_opNorm (F z)
    rw [(ContinuousLinearMap.adjoint (𝕜 := ℝ)).norm_map (U z)] at h
    exact h.trans (mul_le_mul (hUb z) ((hB z).trans (le_max_left _ _)) (norm_nonneg _) hC₁)
  have hEq (b : ι) (v : Z) : (∫ z, H b (z, v) ∂μ) =
      cutoffDerivativeTwoNoiseKernel I Q k m i p q t x a (e b) (u, v) ⊗ₜ[ℝ] W v (e b) := by
    let J := ((TensorProduct.mk ℝ Y Y).flip (W v (e b))).toContinuousLinearMap
    have hi : Integrable (fun z => P b (z, v)) μ :=
      Integrable.of_bound ((hPm b).comp_measurable measurable_prodMk_right).aestronglyMeasurable
        C₂ (ae_of_all _ fun z => hPb b z v)
    change (∫ z, J (P b (z, v)) ∂μ) = J _
    rw [J.integral_comp_comm hi]
    apply congrArg J
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := ν) hD] with z hz
    have he : ((t, x), z) ∈ {w : Z × Z | 0 < w.2.1 ∧ w.2.1 < w.1.1 ∧ w.1.1 ≤ I.T} :=
      ⟨hz.1.1, hz.1.2, ht.2⟩
    simp only [P, A, cutoffDerivativeSourceKernel, indicator_of_mem he, Option.elim_none]
    rw [cutoffDerivativeWordKernel_empty_eq_dyadic I hχ hI.2.2.2.1 le_rfl]
    rfl
  have hPoint (z : Z) :
      inner ℝ ((U z).adjoint (F z)) a = ∑ b : ι, ∫ v, ℓ (H b (z, v)) ∂ν := by
    rw [ContinuousLinearMap.adjoint_inner_left]
    change inner ℝ (F z) (U z a) = _
    rw [show inner ℝ (F z) (U z a) =
      last_tested_inside I Q k l m i j q t x ℓ z (U z a) from last_test_vector_inner _ _]
    simpa only [last_tested_inside, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.flip_apply, ContinuousLinearMap.coe_coe, TensorProduct.mk_apply, smul_eq_mul]
      using last_tested_contraction_eq ν (A z) Q (V z) W ℓ (U z a) (hCs z)
        (fun b => ℓ.integrable_comp (hHsec b z))
  change inner ℝ (∫ z, (U z).adjoint (F z) ∂μ) a = _
  rw [real_inner_comm, ← integral_inner hSource]
  calc
    _ = ∫ z, ∑ b : ι, ∫ v, ℓ (H b (z, v)) ∂ν ∂μ :=
      integral_congr_ae (ae_of_all _ fun z => (real_inner_comm _ _).trans (hPoint z))
    _ = ∑ b : ι, ∫ z, ∫ v, ℓ (H b (z, v)) ∂ν ∂μ :=
      integral_finsetSum _ fun b _ => (ℓ.integrable_comp (hHi b)).integral_prod_left
    _ = ∑ b : ι, ℓ (∫ v, ∫ z, H b (z, v) ∂μ ∂ν) :=
      Finset.sum_congr rfl fun b _ => last_noise_kernel_test_exchange (hHi b) ℓ
    _ = _ := by
      rw [cutoffLastInsideNoiseKernel, map_sum]
      exact Finset.sum_congr rfl fun b _ => congrArg ℓ (integral_congr_ae (ae_of_all _ (hEq b)))

/-- Internal. The tested inside row is jointly measurable in its terminal and noise points. -/
theorem stronglyMeasurable_cutoffLastInsideTestRow (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hI : I.Admissible C₀ ϰ T₀)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m i j p q : ℕ) (ℓ : Y₂ →L[ℝ] ℝ) :
    StronglyMeasurable (fun zu : Z × Z =>
      cutoffLastInsideTestRow I Q k l m i j p q zu.1.1 zu.1.2 ℓ zu.2) := by
  let F (s : (Z × Z) × Z) := (cutoffDerivativeSourceKernel I m p none s.2 s.1.2).adjoint
    (last_inside_test_vector I Q k l m i j q s.1.1.1 s.1.1.2 ℓ s.2)
  have hF : StronglyMeasurable F := (continuous_fst.clm_apply continuous_snd :
    Continuous (fun p : (Y →L[ℝ] Y) × Y => p.1 p.2)).comp_stronglyMeasurable
    (((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp_stronglyMeasurable
      ((stronglyMeasurable_cutoffDerivativeSourceKernel I hχ hI m p none).comp_measurable
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).prodMk
      ((last_inside_test_vector_joint I hχ hI Q k l m i j q ℓ).comp_measurable
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  let D : Set ((Z × Z) × Z) := {s | 0 < s.2.1 ∧ s.2.1 < s.1.1.1}
  have hD : MeasurableSet D :=
    (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt (measurable_fst.comp measurable_snd)
        (measurable_fst.comp (measurable_fst.comp measurable_fst)))
  have he (zu : Z × Z) :
      cutoffLastInsideTestRow I Q k l m i j p q zu.1.1 zu.1.2 ℓ zu.2 =
        ∫ z : Z, D.indicator F (zu, z) := by
    unfold cutoffLastInsideTestRow
    rw [← integral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z.1 ∈ Ioo 0 zu.1.1
    · rw [indicator_of_mem (show z ∈ Ioo 0 zu.1.1 ×ˢ (univ : Set Torus2) from
        ⟨hz, mem_univ _⟩), indicator_of_mem (show (zu, z) ∈ D from hz)]
    · rw [indicator_of_notMem (show z ∉ Ioo 0 zu.1.1 ×ˢ (univ : Set Torus2) from
        fun h => hz h.1), indicator_of_notMem (show (zu, z) ∉ D from hz)]
  simp_rw [he]
  exact (hF.indicator hD).integral_prod_right'

/-- Internal. The surviving inside noise is supported between time zero and the terminal time. -/
theorem cutoffLastInsideTestRow_eq_zero_of_notMem (I : Inputs S χ Ω)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m i j p q : ℕ)
    (t : ℝ) (x : Torus2) (ℓ : Y₂ →L[ℝ] ℝ) (u : Z) (h : u.1 ∉ Ioc 0 t) :
    cutoffLastInsideTestRow I Q k l m i j p q t x ℓ u = 0 := by
  unfold cutoffLastInsideTestRow
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (μ := volume)
    (measurableSet_Ioo.prod (MeasurableSet.univ : MeasurableSet (univ : Set Torus2)))] with z hz
  have hz' : ¬ (0 < u.1 ∧ u.1 < z.1 ∧ z.1 ≤ I.T) :=
    fun he => h ⟨he.1, he.2.1.le.trans hz.1.2.le⟩
  simp only [cutoffDerivativeSourceKernel_eq_zero_of_notMem I m p none z u hz', map_zero,
    zero_apply, Pi.zero_apply]

private theorem last_tested_row_norm {Z₀ E F : Type*} [MeasurableSpace Z₀]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure Z₀}
    (ℓ : F →L[ℝ] ℝ) {R : Z₀ → E} (K : E → Z₀ → F)
    (hK : ∀ a, StronglyMeasurable (K a)) {B : ℝ≥0∞}
    (hBound : ∀ i, eLpNorm (K (stdOrthonormalBasis ℝ E i)) 2 μ ≤ B)
    (hEq : ∀ u a, inner ℝ (R u) a = ℓ (K a u)) :
    eLpNorm R 2 μ ≤ (Module.finrank ℝ E : ℝ≥0∞) * (ofReal ‖ℓ‖ * B) := by
  let e := stdOrthonormalBasis ℝ E
  let f (i : Fin (Module.finrank ℝ E)) (u : Z₀) := ℓ (K (e i) u) • e i
  have hR : R = ∑ i, f i := by
    funext u
    rw [Finset.sum_apply]
    simpa only [f, ← hEq, real_inner_comm (R u)] using (e.sum_repr' (R u)).symm
  have h (i : Fin (Module.finrank ℝ E)) : eLpNorm (f i) 2 μ ≤ ofReal ‖ℓ‖ * B := by
    have hK' := ℓ.continuous.comp_stronglyMeasurable (hK (e i))
    have he : eLpNorm (f i) 2 μ = eLpNorm (fun u => ℓ (K (e i) u)) 2 μ := by
      apply eLpNorm_congr_norm_ae (hK'.smul_const _).aestronglyMeasurable hK'.aestronglyMeasurable
      exact ae_of_all _ fun u => by simp only [norm_smul, e.norm_eq_one, mul_one]
    rw [he]
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hK'.aestronglyMeasurable
      (ae_of_all _ fun u => ℓ.le_opNorm (K (e i) u)) _).trans ?_
    exact mul_le_mul_of_nonneg_left (hBound i) bot_le
  rw [hR]
  refine (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
  exact (Finset.sum_le_sum fun i _ => h i).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])

private theorem last_cast_weighted_norm (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) :
    (n : ℝ≥0∞) * (ofReal a * ofReal b) = ofReal ((n : ℝ) * (a * b)) := by
  rw [ofReal_mul (Nat.cast_nonneg n), ofReal_mul ha, ofReal_natCast]

/-- Internal. On the large-inner common lag support, the actual tested first-chaos
row has the summable weighted norm controlled by the estimated inside kernel. -/
theorem eventually_cutoffLastInsideTestRow_weighted_l2_le (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ C > (0 : ℝ),
      ∀ {Ω : Type uΩ} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ a g : ℝ},
        T₀ ≤ 1 / 128 → I.Admissible C₀ ϰ T₀ → 0 ≤ a → 0 ≤ g → g ≤ 1 → g * a ≤ 1 →
        ∀ (k l : Fin 2) (m i j p q : ℕ) (t : ℝ), t ∈ Ioc 0 I.T →
          ∀ (x : Torus2) (ℓ : Y₂ →L[ℝ] ℝ),
            let K := d i
            let L := d j
            let M := d p
            let N := d q
            let H := max K (max L (max M N))
            L ≤ 16 * K → L ≤ 16 * N → (min K N) ^ g ≤ M →
            ofReal ((min K M) ^ (-a)) *
                eLpNorm (cutoffLastInsideTestRow I Q k l m i j p q t x ℓ) 2 volume ≤
              ofReal (C * (I.T ^ (-deltaLossOf ϰ)) ^ 4 * ‖ℓ‖ * H ^ (-(g * a))) := by
  filter_upwards [eventually_cutoffLastInsideTestRow_inner_eq_noiseKernel S hχ Q,
    eventually_cutoffLastInsideNoiseKernel_l2_le S hχ Q,
    eventually_cutoffLastInsideNoiseKernel_weighted_l2_le S hχ Q] with C₀ he hMeas hK
  obtain ⟨_, _, hMeas⟩ := hMeas
  obtain ⟨B, hB, hK⟩ := hK
  let C := ((Module.finrank ℝ Y : ℝ) + 1) * B
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro Ω _ I ϰ T₀ a g hT₀ hI ha hg hg₁ hga k l m i j p q t ht x ℓ K L M N H hLK hLN hHigh
  let : NormedAddCommGroup (Y₂ →L[ℝ] ℝ) := inferInstance
  let w := (min K M) ^ (-a)
  let D := B * (I.T ^ (-deltaLossOf ϰ)) ^ 4 * H ^ (-(g * a))
  have hw : 0 < w := Real.rpow_pos_of_pos (by positivity) _
  have hw₀ : ofReal w ≠ 0 := (ofReal_pos.2 hw).ne'
  let F (v : Y) := cutoffLastInsideNoiseKernel I Q k l m i j p q t x v
  have hF (v : Y) : StronglyMeasurable (F v) := (hMeas I hT₀ hI k l m i j p q t ht x v).1
  have hBnd (b : ι) :
      eLpNorm (F (stdOrthonormalBasis ℝ Y b)) 2 volume ≤ ofReal D / ofReal w := by
    apply (ENNReal.le_div_iff_mul_le (.inl hw₀) (.inl ofReal_ne_top)).2
    rw [mul_comm]
    convert hK I hT₀ hI ha hg hg₁ hga k l m i j p q t ht x
      (stdOrthonormalBasis ℝ Y b) hLK hLN hHigh using 1
    rw [(stdOrthonormalBasis ℝ Y).norm_eq_one, mul_one]
  have h := last_tested_row_norm ℓ F hF hBnd (he I hT₀ hI k l m i j p q t ht x ℓ)
  calc
    _ ≤ ofReal w * ((Module.finrank ℝ Y : ℝ≥0∞) * (ofReal ‖ℓ‖ * (ofReal D / ofReal w))) :=
      mul_le_mul_of_nonneg_left h bot_le
    _ = (Module.finrank ℝ Y : ℝ≥0∞) * (ofReal ‖ℓ‖ * ofReal D) := by
      rw [show ofReal w * ((Module.finrank ℝ Y : ℝ≥0∞) * (ofReal ‖ℓ‖ * (ofReal D / ofReal w))) =
        (Module.finrank ℝ Y : ℝ≥0∞) * (ofReal ‖ℓ‖ * ((ofReal D / ofReal w) * ofReal w)) by ac_rfl,
        ENNReal.div_mul_cancel hw₀ ofReal_ne_top]
    _ ≤ _ := by
      have hT := hI.2.2.1.1
      rw [last_cast_weighted_norm _ (a := ‖ℓ‖) (norm_nonneg ℓ)]
      apply ofReal_le_ofReal
      calc
        _ ≤ ((Module.finrank ℝ Y : ℝ) + 1) * (‖ℓ‖ * D) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
            (by dsimp only [D]; positivity)
        _ = _ := by dsimp only [C, D]; ring

/-- Internal. Tested inside increments gain summable decay from the high-inner threshold
and retain the first-chaos moment exponent. -/
theorem eventually_cutoffLastInsideBand_tested_interval_moment (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ C > (0 : ℝ),
      ∀ {Ω : Type uΩ} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → thetaOf ϰ ≤ 1 / 2 →
        I.Admissible C₀ ϰ T₀ → ∀ (k l : Fin 2) (m : ℕ)
          (v : ParacontrolledResonantPairs I.T (thetaOf ϰ) × ℕ × ℕ)
          (x : Torus2) (ℓ : Y₂ →L[ℝ] ℝ) {α g a b : ℝ},
            0 ≤ α → α ≤ 1 / 2 → 0 ≤ g → g ≤ 1 → 0 ≤ a → a ≤ b → b ≤ I.T →
            let i := v.1.1.1
            let j := v.1.1.2
            let p := v.2.1
            let q := v.2.2
            let H := max (d i) (max (d j) (max (d p) (d q)))
            d j ≤ 16 * d i → d j ≤ 16 * d q → (min (d i) (d q)) ^ g ≤ d p →
            ∀ {X : ℝ × Ω → ℝ}, Measurable X →
              (∀ t ∈ Ioc a b, (fun ω => X (t, ω)) =ᵐ[I.P] fun ω =>
                ℓ (∫ η, cutoffDerivativeTripleBand I ϰ Q k l m i j p q ω η η t x ∂I.P)) →
              (∀ᵐ ω ∂I.P, IntervalIntegrable (fun t => X (t, ω)) volume a b) ∧
              ∀ r : ℝ, 2 ≤ r → eLpNorm (fun ω => ∫ t in a..b, X (t, ω)) (ofReal r) I.P ≤
                ofReal (Real.sqrt (r + 2) * (b - a) ^ (1 - α) * (64 : ℝ) ^ α *
                  (C * (I.T ^ (-deltaLossOf ϰ)) ^ 4 * ‖ℓ‖ * H ^ (-(g * (2 * α))))) := by
  filter_upwards [eventually_cutoffLastInsideTestRow_weighted_l2_le S hχ Q,
    eventually_cutoffLastInsideBand_firstChaos S hχ Q,
    eventually_cutoffLastInsideTestRow_inner_eq_noiseKernel S hχ Q,
    eventually_cutoffLastInsideNoiseKernel_lag_support S hχ Q] with C₀ hW hF he hL
  obtain ⟨C, hC, hW⟩ := hW
  refine ⟨C, hC, ?_⟩
  intro Ω _ I ϰ T₀ hT₀ hκ hκ₁ hθ hI k l m v x ℓ α g a b hα hα₁ hg hg₁ ha hab hb
    i j p q H hLK hLN hHigh X hX hXeq
  let : IsProbabilityMeasure I.P := hI.1
  let M := min (d i) (d p)
  let R := 32 / M ^ 2
  let w := M ^ (-(2 * α))
  let D := C * (I.T ^ (-deltaLossOf ϰ)) ^ 4 * ‖ℓ‖ * H ^ (-(g * (2 * α)))
  have hM : 0 < M := by dsimp only [M]; positivity
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hw : 0 < w := Real.rpow_pos_of_pos hM _
  have hT := hI.2.2.1.1
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hgα : g * (2 * α) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left (by linarith : 2 * α ≤ 1) hg).trans (by linarith)
  let F (tu : ℝ × Z) := cutoffLastInsideTestRow I Q k l m i j p q tu.1 x ℓ tu.2
  let U : Set (ℝ × Z) := Prod.fst ⁻¹' Ioc 0 I.T
  let K := U.indicator F
  have hK : StronglyMeasurable K :=
    ((stronglyMeasurable_cutoffLastInsideTestRow I hχ hI Q k l m i j p q ℓ).comp_measurable
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).indicator
        (measurable_fst measurableSet_Ioc)
  have hOn (t : ℝ) (ht : t ∈ Ioc 0 I.T) (u : Z) : K (t, u) = F (t, u) :=
    indicator_of_mem (show (t, u) ∈ U from ht) F
  have hBound (t : ℝ) (ht : t ∈ Ioc 0 I.T) :
      eLpNorm (fun u => K (t, u)) 2 volume ≤ ofReal (D / w) := by
    simp only [hOn t ht]
    rw [ENNReal.ofReal_div_of_pos hw]
    apply (ENNReal.le_div_iff_mul_le (.inl (ofReal_pos.2 hw).ne') (.inl ofReal_ne_top)).2
    rw [mul_comm]
    exact hW I hT₀ hI (by positivity : 0 ≤ 2 * α) hg hg₁ hgα k l m i j p q t ht x ℓ hLK hLN hHigh
  have hLp (t : ℝ) : MemLp (fun u => K (t, u)) 2 (volume : Measure Z) := by
    by_cases ht : t ∈ Ioc 0 I.T
    · exact memLp_iff.2 ((hBound t ht).trans_lt ofReal_lt_top)
    · have he : (fun u => K (t, u)) = (fun _ : Z => 0) :=
        funext fun u => indicator_of_notMem (show (t, u) ∉ U from ht) F
      rw [he]
      exact MemLp.zero
  have hPast (t : ℝ) (u : Z) (hu : u.1 ∉ Ioc 0 t) : K (t, u) = 0 := by
    by_cases ht : t ∈ Ioc 0 I.T
    · rw [hOn t ht u]
      exact cutoffLastInsideTestRow_eq_zero_of_notMem I Q k l m i j p q t x ℓ u hu
    · exact indicator_of_notMem (show (t, u) ∉ U from ht) F
  have hsub : Ioc a b ⊆ Ioc 0 I.T := Ioc_subset_Ioc ha hb
  have hLag (t : ℝ) (ht : t ∈ Ioc a b) (u : Z) (hu : R < t - u.1) :
      K (t, u) = 0 := by
    rw [hOn t (hsub ht) u]
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    change inner ℝ (cutoffLastInsideTestRow I Q k l m i j p q t x ℓ u)
      (cutoffLastInsideTestRow I Q k l m i j p q t x ℓ u) = 0
    rw [he I hT₀ hI k l m i j p q t (hsub ht) x ℓ u]
    rw [hL I hT₀ hI k l m i j p q t x _ u (fun h => (not_lt_of_ge h.2) hu), map_zero]
  have hRep (t : ℝ) (ht : t ∈ Ioc a b) :=
    hF I hT₀ hκ hκ₁ hθ hI k l m v t (hsub ht) x ℓ
  obtain ⟨hInt, hMom⟩ := cutoffLast_kernel_interval_moment hI.2.1 hab hR
    (div_nonneg hD hw.le) hK hLp hPast hLag (fun t ht => hBound t (hsub ht)) hX
    (fun t ht => by
      obtain ⟨A, hA, hAe⟩ := hRep t ht
      exact ⟨A, hA.trans (ae_of_all _ fun u => (hOn t (hsub ht) u).symm), (hXeq t ht).trans hAe⟩)
  refine ⟨hInt, fun r hr => (hMom r hr).trans (ofReal_le_ofReal ?_)⟩
  have hW' : (2 * R) ^ α = (64 : ℝ) ^ α * w := by
    have hWidth : 2 * R = 64 / M ^ 2 := by
      dsimp only [R]
      ring
    rw [hWidth, Real.div_rpow (by norm_num) (by positivity),
      ← Real.rpow_natCast_mul hM.le]
    push_cast
    rw [div_eq_mul_inv, ← Real.rpow_neg hM.le]
  have hOverlap := cutoffWick_interval_overlap_le (sub_nonneg.mpr hab)
    (by positivity : 0 ≤ 2 * R) hα hα₁
  calc
    _ ≤ Real.sqrt (r + 2) * ((b - a) ^ (1 - α) * (2 * R) ^ α) * (D / w) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hOverlap (Real.sqrt_nonneg _))
        (div_nonneg hD hw.le)
    _ = _ := by
      change Real.sqrt (r + 2) * ((b - a) ^ (1 - α) * (2 * R) ^ α) * (D / w) =
        Real.sqrt (r + 2) * (b - a) ^ (1 - α) * (64 : ℝ) ^ α * D
      rw [hW']
      calc
        _ = (Real.sqrt (r + 2) * (b - a) ^ (1 - α) * (64 : ℝ) ^ α) * ((D / w) * w) := by
          ring
        _ = _ := by rw [div_mul_cancel₀ _ hw.ne']

/-- Internal. Resonant high-inner inside bands have the negative temporal
norm estimate with the gain at the highest scale. -/
theorem eventually_cutoffLastInsideBand_timeNorm_le (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ C > (0 : ℝ), ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∀ {Ω : Type uΩ} [MeasurableSpace Ω] (I : Inputs S χ Ω) {T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → 0 < thetaOf ϰ → thetaOf ϰ ≤ 1 / 2 →
        1 ≤ rOf ϰ → I.Admissible C₀ ϰ T₀ → ∀ (k l : Fin 2) (m : ℕ)
          (v : ParacontrolledResonantPairs I.T (thetaOf ϰ) × ℕ × ℕ) {α g r : ℝ},
            0 ≤ α → α ≤ 1 / 2 → 0 ≤ g → g ≤ 1 → 2 ≤ r → rOf ϰ ≤ r → r⁻¹ < thetaOf ϰ - α →
            let i := v.1.1.1
            let j := v.1.1.2
            let p := v.2.1
            let q := v.2.2
            let H := max (d i) (max (d j) (max (d p) (d q)))
            d j ≤ 16 * d i → d j ≤ 16 * d q → (min (d i) (d q)) ^ g ≤ d p →
            let N (ω : Ω) := timeNorm I ϰ (-thetaOf ϰ) (fun t x =>
              ∫ η, cutoffDerivativeTripleBand I ϰ Q k l m i j p q ω η η t x ∂I.P)
            let A := (volume (univ : Set Torus2)) ^ (rOf ϰ)⁻¹ * (Module.finrank ℝ Y₂ : ℝ≥0∞)
            let B := C * Real.sqrt (r + 2) * (64 : ℝ) ^ α *
              (I.T ^ (-deltaLossOf ϰ)) ^ 4 * H ^ (-(g * (2 * α)))
            AEMeasurable N I.P ∧ eLpNorm N (ofReal r) I.P ≤
              12 * (A * ofReal B) * (1 - ((2 : ℝ≥0∞)⁻¹) ^ (thetaOf ϰ - α - r⁻¹))⁻¹ := by
  filter_upwards [eventually_cutoffLastInsideBand_tested_interval_moment S hχ Q,
    eventually_exists_joint_cutoffLastInside_and_ContractedBand S hχ Q] with C₀ hPt hJ
  obtain ⟨C, hC, hPt⟩ := hPt
  refine ⟨C, hC, ?_⟩
  filter_upwards [hJ] with ϰ hJ
  intro Ω _ I T₀ hT₀ hκ hκ₁ hθ hθ₁ hr' hI k l m v α g r hα hα₁ hg hg₁ hr hrr hgap
    i j p q H hLK hLN hHigh N A B
  obtain ⟨_, G, _, hG, heG⟩ := hJ I hT₀ hκ hκ₁ hI k l m v
  let : IsProbabilityMeasure I.P := hI.1
  let : MeasurableSpace Y₂ := borel Y₂
  let : BorelSpace Y₂ := ⟨rfl⟩
  have hT := hI.2.2.1.1
  have hOne := hI.2.2.1.2.trans (hT₀.trans (by norm_num : (1 / 128 : ℝ) ≤ 1))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hP {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ I.T) (x : Torus2) :
      (∀ᵐ ω ∂I.P, IntervalIntegrable (fun t => G ((t, x), ω)) volume a b) ∧
        eLpNorm (fun ω => ∫ t in a..b, G ((t, x), ω)) (ofReal r) I.P ≤
          (Module.finrank ℝ Y₂ : ℝ≥0∞) * ofReal (B * (b - a) ^ (1 - α)) := by
    have hGx : StronglyMeasurable (fun u : ℝ × Ω => G ((u.1, x), u.2)) :=
      hG.comp_measurable ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    refine cutoffWick_interval_moment_of_coordinates hab hGx (by linarith) fun ℓ hℓ => ?_
    obtain ⟨hI', hM⟩ := hPt I hT₀ hκ hκ₁ hθ₁ hI k l m v x ℓ hα hα₁ hg hg₁ ha hab hb
      hLK hLN hHigh (ℓ.continuous.comp_stronglyMeasurable hGx).measurable
      (fun t ht => heG.mono fun ω hω => congrArg ℓ ((hω (t, x) (Ioc_subset_Ioc ha hb ht)).2))
    refine ⟨hI', (hM r hr).trans (ofReal_le_ofReal ?_)⟩
    let D := C * Real.sqrt (r + 2) * 64 ^ α * (I.T ^ (-deltaLossOf ϰ)) ^ 4 *
      H ^ (-(g * (2 * α))) * (b - a) ^ (1 - α)
    have hD : 0 ≤ D := by dsimp only [D]; positivity
    calc
      _ = ‖ℓ‖ * D := by dsimp only [D]; ring
      _ ≤ D := mul_le_of_le_one_left hD hℓ
      _ = _ := rfl
  have hInc (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ I.T) :
      eLpNorm (fun ω => eLpNorm (fun x => ∫ t in a..b, G ((t, x), ω)) (ofReal (rOf ϰ)) volume)
        (ofReal r) I.P ≤ (A * ofReal B) * ofReal ((b - a) ^ (1 - α)) := by
    let F (s : ℝ × Ω × Torus2) := G ((s.1, s.2.2), s.2.1)
    have hFm : StronglyMeasurable F := hG.comp_measurable
      ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
        (measurable_fst.comp measurable_snd))
    have hR : StronglyMeasurable (fun v : Ω × Torus2 => ∫ t in a..b, F (t, v)) := by
      simp only [intervalIntegral.integral_of_le hab]
      exact hFm.integral_prod_left'
    refine (cutoffWick_mixed_eLpNorm_le hR.measurable (zero_lt_one.trans_le hr') hrr
      (fun x => (hP ha hab hb x).2)).trans_eq ?_
    rw [ofReal_mul hB]
    dsimp only [A]
    ac_rfl
  have h := eLpNorm_timeRegLrENorm_le_of_interval_moments hT hOne
    (γ := 1 - thetaOf ϰ) (β := 1 - α) (sub_pos.mpr (by linarith)) (sub_lt_self 1 hθ)
    (by linarith : 1 ≤ r) (by linarith) (one_le_ofReal.2 hr') ofReal_ne_top hG.measurable
    (fun x => (hP le_rfl hT.le le_rfl x).1) hInc
  have hN : (fun ω => timeRegLrENorm I.T (1 - thetaOf ϰ - 1) (ofReal (rOf ϰ))
      (fun t x => G ((t, x), ω))) =ᵐ[I.P] N := by
    filter_upwards [heG] with ω hω
    rw [show 1 - thetaOf ϰ - 1 = -thetaOf ϰ by ring]
    exact timeRegLrENorm_congr_of_neg _ (neg_neg_of_pos hθ) fun t ht =>
      funext fun x => (hω (t, x) ht).2
  refine ⟨h.1.aemeasurable.congr hN, (eLpNorm_congr_ae hN).symm.le.trans (h.2.trans_eq ?_)⟩
  rw [show 1 - α - (1 - thetaOf ϰ) = thetaOf ϰ - α by ring]

/-- Internal. The remaining high-side control suffices for the subtracted estimate.
Measurability of the exact subtracted norm is supplied separately by the joint versions. -/
theorem renorm23_control_of_cutoffLastHighSum_control (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hQ : IsYEquivariant S Q)
    (hHigh : UniformBound.{uΩ} S χ (fun I ϰ C => ∀ k l : Fin 2,
      Control I.P (cutoffLastHighSum I ϰ Q k l)
        (timeNorm I ϰ (-thetaOf ϰ)) 1 (rawScale I.T ϰ C 3))) :
    UniformBound.{uΩ} S χ (fun I ϰ C =>
      ∀ k l : Fin 2, Control I.P (renorm23 I ϰ Q k l)
        (timeNorm I ϰ (-thetaOf ϰ)) 1 (rawScale I.T ϰ C 3)) := by
  apply renorm23_control_of_cutoffLastHighSum S hχ Q hQ
  have hMeas := cutoffLastHighSum_renorm23_timeNorm_aemeasurable S hχ Q
  unfold UniformBound at hHigh hMeas ⊢
  filter_upwards [hHigh, hMeas] with C₀ hHigh hMeas
  filter_upwards [hHigh, hMeas] with ϰ hHigh hMeas
  obtain ⟨T₁, hT₁, C, hC, hHigh⟩ := hHigh
  obtain ⟨T₂, hT₂, _, _, hMeas⟩ := hMeas
  refine ⟨min T₁ T₂, ⟨lt_min hT₁.1 hT₂.1, (min_le_left _ _).trans hT₁.2⟩, C, hC, ?_⟩
  intro Ω _ I hI k l
  have hMono {T' : ℝ} (hT : min T₁ T₂ ≤ T') : I.Admissible C₀ ϰ T' :=
    ⟨hI.1, hI.2.1, ⟨hI.2.2.1.1, hI.2.2.1.2.trans hT⟩, hI.2.2.2⟩
  exact ⟨hHigh I (hMono (min_le_left _ _)) k l,
    fun m => (hMeas I (hMono (min_le_right _ _)) k l m).2⟩

end YangMillsGlobal.Proofs.CutoffEnhancement

end
