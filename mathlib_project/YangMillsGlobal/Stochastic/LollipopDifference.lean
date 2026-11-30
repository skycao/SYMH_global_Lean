/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Initial.CovariantHeatJetOrderTwoNormCurv
public import YangMillsGlobal.Frozen.Noise.IsCylindricalWiener
public import YangMillsGlobal.Frozen.Section5.RoughAdmissibleWitness
public import YangMillsGlobal.Frozen.SYMHEps.NoisePathIntegral
public import YangMillsGlobal.YMFlow.RoughBackgroundAdjointCovariance

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.Stochastic.CylindricalCutoffResponse
import YangMillsGlobal.Stochastic.CylindricalKernelLowerCutoffVersion
import YangMillsGlobal.Stochastic.CylindricalKernelMeasurability
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison
import YangMillsGlobal.YMFlow.RoughBackgroundLollipopFixedPole
import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon

/-! # The stochastic lollipop difference on a fixed admissible witness -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (#98; TeX L13102ff.). The gauge-rotated rough kernel minus the smooth kernel. -/
@[expose] noncomputable def rotatedKernelDifference (S : YMHSetting n 𝔤 V)
    (g : ℝ → Torus2 → S.G)
    (qB qs : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (T : ℝ) (x : Torus2) (s : ℝ) (y : Torus2) : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤 :=
  ((Proofs.adjointOneFormOperator S (g T x)⁻¹).comp
    ((qB s y T x).comp (Proofs.adjointOneFormOperator S (g s y)))) - qs s y T x

local notation "Y" => OneFormVal 𝔤
local notation "X" => Fin 2 → ℝ
local notation "Kern" => ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y

section GaugeSmoothness

open scoped Matrix.Norms.Elementwise

private noncomputable local instance lollipopGaugeMatrixTopology {n : ℕ} :
    TopologicalSpace (GaugeMatrixSpace n) :=
  let m : MetricSpace (GaugeMatrixSpace n) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

private theorem rotatedKernelDifference_contDiffOn (S : YMHSetting n 𝔤 V)
    {T : ℝ} (hT : 0 < T) {g : ℝ → Torus2 → S.G} {qB qs : Kern}
    {LB LS : ℝ → (Torus2 → Y) → Torus2 → Y}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × X => gaugeMatrix S (g z.1) (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hB : IsFundamentalSolOn LB T qB) (hs : IsFundamentalSolOn LS T qs) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (X × X) =>
      rotatedKernelDifference S g qB qs T (torusProj z.2.2) z.1 (torusProj z.2.1))
      (Ioo 0 T ×ˢ univ) := by
  let tr : GaugeMatrixSpace n →L[ℝ] GaugeMatrixSpace n :=
    (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap
  have hgInv : ContDiffOn ℝ ∞
      (fun z : ℝ × X => gaugeMatrix S (fun x => (g z.1 x)⁻¹) (torusProj z.2))
      (Ioc 0 T ×ˢ univ) := by
    exact (tr.contDiff.comp_contDiffOn hg).congr fun z _ =>
      S.gaugeMatrix_inv_eq_transpose (g z.1) (torusProj z.2)
  have had {a : ℝ → Torus2 → S.G} (ha : ContDiffOn ℝ ∞
        (fun z : ℝ × X => gaugeMatrix S (a z.1) (torusProj z.2)) (Ioc 0 T ×ˢ univ)) :
      ContDiffOn ℝ ∞ (fun z : ℝ × X => Proofs.adjointOneFormOperator S (a z.1 (torusProj z.2)))
        (Ioc 0 T ×ˢ univ) :=
    contDiffOn_clm_apply.2 fun v =>
      Proofs.contDiffOn_adjointOneForm_lift S (g := a) (w := fun _ _ => v) ha contDiffOn_const
  let D : Set (ℝ × (X × X)) := Ioo 0 T ×ˢ univ
  have hSource : MapsTo (fun z : ℝ × (X × X) => (z.1, z.2.1)) D
      (Ioc 0 T ×ˢ (univ : Set X)) :=
    fun _ hz => ⟨Ioo_subset_Ioc_self hz.1, mem_univ _⟩
  have hTarget : MapsTo (fun z : ℝ × (X × X) => (T, z.2.2)) D
      (Ioc 0 T ×ˢ (univ : Set X)) :=
    fun _ _ => ⟨⟨hT, le_rfl⟩, mem_univ _⟩
  have hQ {q : Kern} {L : ℝ → (Torus2 → Y) → Torus2 → Y}
      (hq : IsFundamentalSolOn L T q) :
      ContDiffOn ℝ ∞ (fun z : ℝ × (X × X) =>
        q z.1 (torusProj z.2.1) T (torusProj z.2.2)) D :=
    hq.1.comp (contDiff_fst.prodMk (contDiff_snd.fst.prodMk
      (contDiff_const.prodMk contDiff_snd.snd))).contDiffOn
      (fun _ hz => ⟨hz.1.1, hz.1.2, le_rfl⟩)
  have hIn := (had hg).comp (contDiff_fst.prodMk contDiff_snd.fst).contDiffOn hSource
  have hOut := (had (a := fun t x => (g t x)⁻¹) hgInv).comp
    (contDiff_const.prodMk contDiff_snd.snd).contDiffOn hTarget
  exact (hOut.clm_comp ((hQ hB).clm_comp hIn)).sub (hQ hs)

end GaugeSmoothness

private theorem lollipop_eLpNorm_top_eq {E : Type*} [NormedAddCommGroup E]
    {f : Torus2 → E} (hf : Continuous f) :
    eLpNorm f ⊤ volume = ⨆ x, ‖f x‖ₑ := by
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable, eLpNormEssSup]
  symm
  exact iSup_eq_essSup fun x a ha =>
    ((isOpen_lt continuous_const hf.enorm).measure_pos (μ := (volume : Measure Torus2)) ⟨x, ha⟩).ne'

private theorem lollipop_rough_curvature_finite (S : YMHSetting n 𝔤 V)
    {κ T K C : ℝ} (hκ : κ < 1 / 2) (hT : 0 < T) (hCK : 0 ≤ C * K)
    {Bs B : ℝ → Torus2 → Y} (hBs : IsYMFlowOn S (Icc 0 T) Bs)
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hF : ∀ t ∈ Ioc 0 T,
      eLpNorm (fun x => curvature S (B t) x 0 1) ⊤ volume ≤
        eLpNorm (fun x => curvature S (Bs t) x 0 1) ⊤ volume +
        ENNReal.ofReal (C * K * t ^ (-(κ / 2)) * (t ^ (-(1 / 2 : ℝ)) + 1))) :
    twoFormL1LinfNorm (fun t => curvature S (B t)) 0 T ≠ ⊤ := by
  obtain ⟨M, _, hM, _, hRef⟩ :=
    exists_uniform_curvature_covDiv_bounds_of_isYMFlowOn_Icc S hT hBs
  let f (t : ℝ) := M + C * K * (t ^ (-(κ / 2) - 1 / 2) + t ^ (-(κ / 2)))
  have hi : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_const.add (((intervalIntegral.intervalIntegrable_rpow'
      (show -1 < -(κ / 2) - 1 / 2 by linarith)).add
      (intervalIntegral.intervalIntegrable_rpow' (show -1 < -(κ / 2) by linarith))).const_mul
      (C * K)))
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) T)] f :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
      add_nonneg hM (mul_nonneg hCK (add_nonneg (Real.rpow_nonneg ht.1.le _)
        (Real.rpow_nonneg ht.1.le _)))
  have hfin : (∫⁻ t in Ioc 0 T, ENNReal.ofReal (f t)) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi.1 hnn]
    exact ENNReal.ofReal_ne_top
  rw [twoFormL1LinfNorm_eq_Ioc]
  apply ne_top_of_le_ne_top hfin
  refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
  simp_rw [twoFormNorm_curvature_eq_norm, ofReal_norm]
  have hSmooth := contDiff_torusLift_slice hB.1 ht
  have hCont : Continuous (fun x => curvature S (B t) x 0 1) :=
    continuous_of_continuous_comp_torusProj
      (contDiff_curvature S (m := (⊤ : ℕ∞))
        (by simpa only [ENat.coe_top_add_one] using hSmooth) 0 1).continuous
  rw [← lollipop_eLpNorm_top_eq hCont]
  have hRefLe : eLpNorm (fun x => curvature S (Bs t) x 0 1) ⊤ volume ≤ ENNReal.ofReal M := by
    have hBsSmooth := contDiff_torusLift_slice hBs.1 (Ioc_subset_Icc_self ht)
    have hBsCont : Continuous (fun x => curvature S (Bs t) x 0 1) :=
      continuous_of_continuous_comp_torusProj
        (contDiff_curvature S (m := (⊤ : ℕ∞))
          (by simpa only [ENat.coe_top_add_one] using hBsSmooth) 0 1).continuous
    rw [eLpNorm_exponent_top hBsCont.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_enorm_bound (ae_of_all _ fun x => by
      rw [← ofReal_norm, ← twoFormNorm_curvature_eq_norm]
      exact ENNReal.ofReal_le_ofReal (hRef t (Ioc_subset_Icc_self ht) x).1)
  have hErr : 0 ≤ C * K * t ^ (-(κ / 2)) * (t ^ (-(1 / 2 : ℝ)) + 1) :=
    mul_nonneg (mul_nonneg hCK (Real.rpow_nonneg ht.1.le _))
      (add_nonneg (Real.rpow_nonneg ht.1.le _) zero_le_one)
  refine (hF t ht).trans ((add_le_add_left hRefLe _).trans_eq ?_)
  rw [← ENNReal.ofReal_add hM hErr]
  congr 1
  dsimp only [f]
  rw [mul_add, mul_one, mul_assoc (C * K), ← Real.rpow_add ht.1, sub_eq_add_neg, mul_add]

private theorem lollipop_positive_lag_bound (S : YMHSetting n 𝔤 V)
    {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → Y} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hFin : twoFormL1LinfNorm (fun t => curvature S (B t)) 0 T ≠ ⊤)
    {q : Kern} (hq : IsCovHeatKernelCurv S S.bracket T B q) :
    ∃ C : ℝ≥0, ∀ s ∈ Ioc (0 : ℝ) (T / 2), ∀ y x, ‖q s y T x‖ ≤ (C : ℝ) := by
  let F (r : ℝ) := ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
  let c := 2 * ‖S.bracket.toContinuousBilinearMap‖
  let G := Real.exp (c * ∫ r in (0 : ℝ)..T, F r)
  have hG : 0 ≤ G := (Real.exp_pos _).le
  have hInt : IntervalIntegrable F volume 0 T :=
    intervalIntegrable_iSup_curvature01_of_twoFormL1LinfNorm_ne_top S hT.le le_rfl hB
      (fun _ _ => rfl) hFin
  obtain ⟨M, hM⟩ := exists_bound_torusHeatKernel_positive_lag (b := T)
    (show 0 < T / 2 by positivity)
  refine ⟨⟨G * M, mul_nonneg hG M.coe_nonneg⟩, fun s hs y x => ?_⟩
  have hsT : s < T := hs.2.trans_lt (by linarith)
  have hI := intervalIntegral.integral_mono_interval hs.1.le hsT.le le_rfl
    (ae_of_all _ fun r => Real.iSup_nonneg (fun z => norm_nonneg (curvature S (B r) z 0 1))) hInt
  have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hI (show 0 ≤ c by positivity))
  have hHeat := hM (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (x - y)
  have hKernel := Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel
    S hB hq hs.1 hsT le_rfl y x
  exact hKernel.trans
    (mul_le_mul hExp ((le_abs_self _).trans hHeat) (torusHeatKernel_pos (sub_pos.mpr hsT) _).le hG)

private theorem lollipop_sum_adjoint_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E →L[ℝ] E) :
    (∑ j, ‖A.adjoint (stdOrthonormalBasis ℝ E j)‖ ^ 2) =
      ∑ i, ‖A (stdOrthonormalBasis ℝ E i)‖ ^ 2 := by
  let e := stdOrthonormalBasis ℝ E
  calc
    _ = ∑ j, ∑ i, inner ℝ (e i) (A.adjoint (e j)) ^ 2 :=
      Finset.sum_congr rfl fun j _ => (e.sum_sq_inner_right (A.adjoint (e j))).symm
    _ = ∑ i, ∑ j, inner ℝ (A (e i)) (e j) ^ 2 := by
      simp_rw [ContinuousLinearMap.adjoint_inner_right]
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_congr rfl fun i _ => e.sum_sq_inner_left (A (e i))

private theorem lollipop_lintegral_inverse_lag {T : ℝ} (hT : 0 < T) :
    (∫⁻ s in Ioc (0 : ℝ) (T / 2), ENNReal.ofReal (T - s)⁻¹) =
      ENNReal.ofReal (Real.log 2) := by
  have hb : T / 2 < T := by linarith
  have hn : ∀ r ∈ Icc (0 : ℝ) (T / 2), T - r ≠ 0 :=
    fun _ hr => (sub_pos.mpr (hr.2.trans_lt hb)).ne'
  have hc := (continuous_const.sub continuous_id).continuousOn.inv₀ hn
  have hi : IntegrableOn (fun s : ℝ => (T - s)⁻¹) (Ioc 0 (T / 2)) :=
    (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hnn := ae_restrict_of_forall_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc
    (fun s (hs : s ∈ Ioc (0 : ℝ) (T / 2)) => inv_nonneg.mpr (sub_nonneg.mpr (hs.2.trans hb.le)))
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn,
    ← intervalIntegral.integral_of_le (show 0 ≤ T / 2 by positivity),
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x⁻¹) T,
    integral_inv_of_pos (by linarith : 0 < T - T / 2) (by simpa using hT),
    show (T - 0) / (T - T / 2) = 2 by
      apply (div_eq_iff (by linarith)).2
      ring]

private theorem lollipop_slice_second_moment
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E} (hW : IsCylindricalWiener 𝓕 P W)
    (K : ℝ → Torus2 → E →L[ℝ] E) (b : ℝ)
    (F : Fin (Module.finrank ℝ E) → cylindricalIntervalClosure E)
    (hF : ∀ j, (F j : Lp E 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn K j 0 b)
    {Z : Ω → E} (hZ : Z =ᵐ[P] hW.cylindricalVectorIntegral F) :
    (∫⁻ w, ‖Z w‖ₑ ^ (2 : ℕ) ∂P) =
      ∫⁻ z in Prod.fst ⁻¹' Ioc (0 : ℝ) b,
        ∑ j, ‖K z.1 z.2 (stdOrthonormalBasis ℝ E j)‖ₑ ^ (2 : ℕ) := by
  let μ : Measure (ℝ × Torus2) := volume
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) b
  have hD : MeasurableSet D := measurableSet_Ioc.preimage measurable_fst
  let e := stdOrthonormalBasis ℝ E
  let I := hW.cylindricalVectorIntegral F
  have hLeft := hW.memLp_cylindricalVectorIntegral F
  have hRow (j : Fin (Module.finrank ℝ E)) : Integrable
      (fun z : ℝ × Torus2 => ‖(K z.1 z.2).adjoint (e j)‖ ^ 2) (μ.restrict D) := by
    let f : Lp E 2 μ := F j
    have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
    refine (hi.mono_measure Measure.restrict_le_self).congr ?_
    filter_upwards [(hF j).filter_mono (ae_mono (Measure.restrict_le_self (s := D))),
      ae_restrict_mem (μ := μ) hD] with z hz hm
    change ‖f z‖ ^ 2 = _
    rw [hz, cylindricalKernelRowOn, indicator_of_mem hm, cylindricalKernelRow_eq_adjoint]
  have hRight : Integrable (fun z : ℝ × Torus2 => ∑ j, ‖K z.1 z.2 (e j)‖ ^ 2) (μ.restrict D) :=
    (integrable_finsetSum _ (fun j _ => hRow j)).congr
      (ae_of_all _ fun z => lollipop_sum_adjoint_norm_sq (K z.1 z.2))
  have hOfReal (z : ℝ × Torus2) :
      ENNReal.ofReal (∑ j, ‖K z.1 z.2 (e j)‖ ^ 2) =
        ∑ j, ‖K z.1 z.2 (e j)‖ₑ ^ (2 : ℕ) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  calc
    _ = ∫⁻ w, ENNReal.ofReal (‖I w‖ ^ 2) ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hZ] with w hw
      rw [hw, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ = ENNReal.ofReal (∫ w, ‖I w‖ ^ 2 ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq_norm
        hLeft.aestronglyMeasurable).1 hLeft) (ae_of_all _ fun _ => sq_nonneg _)).symm
    _ = ENNReal.ofReal (∫ z in D, ∑ j, ‖K z.1 z.2 (e j)‖ ^ 2) := by
      rw [hW.integral_sq_norm_kernelVectorIntegral K 0 b F hF]
      exact congrArg ENNReal.ofReal
        (integral_congr_ae (ae_of_all _ fun z => lollipop_sum_adjoint_norm_sq (K z.1 z.2)))
    _ = _ := (ofReal_integral_eq_lintegral_ofReal hRight
      (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
      (lintegral_congr hOfReal)

private theorem lollipop_kernel_regularity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T : ℝ} {b : ℝ≥0} (hbT : (b : ℝ) < T)
    {J : Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hSmooth : ContDiffOn ℝ ∞ (fun z : ℝ × (X × X) =>
      J (torusProj z.2.2) z.1 (torusProj z.2.1)) (Ioo 0 T ×ˢ univ)) :
    Continuous (fun z : Ioo (0 : ℝ) T × (Torus2 × Torus2) => J z.2.2 z.1 z.2.1) ∧
    ∀ x : Torus2, KernelSmoothOnPositiveTails (J x) b := by
  constructor
  · let π : (Ioo (0 : ℝ) T × (X × X)) → Ioo (0 : ℝ) T × (Torus2 × Torus2) :=
      Prod.map id (Prod.map torusProj torusProj)
    have hπ : IsOpenQuotientMap π :=
      IsOpenQuotientMap.id.prodMap (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap)
    apply hπ.continuous_comp_iff.mp
    let f (z : Ioo (0 : ℝ) T × (X × X)) : ℝ × (X × X) := (z.1, z.2)
    have hf : Continuous f := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    exact hSmooth.continuousOn.comp_continuous hf (fun z => ⟨z.1.2, mem_univ _⟩)
  · intro x
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    intro r hr
    refine ⟨Ioo 0 T, isOpen_Ioo, fun s hs => ⟨hr.1.trans_le hs.1, hs.2.trans_lt hbT⟩, ?_⟩
    let f (z : ℝ × X) : ℝ × (X × X) := (z.1, z.2, ξ)
    have hf : ContDiff ℝ ∞ f :=
      contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
    exact hSmooth.comp hf.contDiffOn (fun _ hz => ⟨hz.1, mem_univ _⟩)

private theorem lollipop_field
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E} (hW : IsCylindricalWiener 𝓕 P W)
    {T : ℝ} {b : ℝ≥0} (hb : 0 < b) (hbT : (b : ℝ) < T)
    {J : Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hJoint : Continuous (fun z : Ioo (0 : ℝ) T × (Torus2 × Torus2) =>
      J z.2.2 z.1 z.2.1))
    (hTails : ∀ x : Torus2, KernelSmoothOnPositiveTails (J x) b)
    (Cb : ℝ≥0)
    (hBound : ∀ x s, s ∈ Ioc (0 : ℝ) (b : ℝ) → ∀ y, ‖J x s y‖ ≤ (Cb : ℝ)) :
    ∃ Z : Torus2 × Ω → E, StronglyMeasurable Z ∧
      (∀ x : Torus2, ∀ᵐ w ∂P,
        Tendsto (fun r => noisePathIntegral (W w) (J x) r b) (𝓝[>] (0 : ℝ)) (𝓝 (Z (x, w)))) ∧
      ∀ x : Torus2, (∫⁻ w, ‖Z (x, w)‖ₑ ^ (2 : ℕ) ∂P) =
        ∫⁻ z in Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ),
          ∑ j, ‖J x z.1 z.2 (stdOrthonormalBasis ℝ E j)‖ₑ ^ (2 : ℕ) := by
  let m := Module.finrank ℝ E
  have hPower (x : Torus2) (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (b : ℝ)) (y : Torus2) :
      ‖J x s y‖ ≤ (Cb : ℝ) * s ^ (-(0 : ℝ)) := by
    simpa only [neg_zero, Real.rpow_zero, mul_one] using hBound x s hs y
  let hLp (x : Torus2) (j : Fin m) :=
    memLp_cylindricalKernelInitialRow_of_power hb (hTails x) j
      (γ := 0) le_rfl (by norm_num) Cb (hPower x)
  let F (x : Torus2) (j : Fin m) := cylindricalKernelInitialInput hb (hTails x) (hLp x j)
  have hF (x : Torus2) (j : Fin m) :
      (F x j : Lp E 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (J x) j 0 b := (hLp x j).coeFn_toLp
  let A : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ)
  have hFc (j : Fin m) : Continuous (fun x => F x j) := by
    apply continuous_fixedWindow_closedRows (K := J) (fun x => F x j) (fun x => hF x j) Cb hBound
    intro z
    by_cases hz : z ∈ A
    · let s : Ioo (0 : ℝ) T := ⟨z.1, hz.1, hz.2.trans_lt hbT⟩
      have hc : Continuous (fun x => J x z.1 z.2) :=
        hJoint.comp (f := fun x => (s, z.2, x))
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      have hEq : (fun x => cylindricalKernelRowOn (J x) j 0 b z) =
          fun x => (J x z.1 z.2).adjoint (stdOrthonormalBasis ℝ E j) := by
        funext x
        rw [cylindricalKernelRowOn, indicator_of_mem (s := A) hz, cylindricalKernelRow_eq_adjoint]
      rw [hEq]
      exact (ContinuousLinearMap.adjoint.continuous.comp hc).clm_apply continuous_const
    · have hEq : (fun x => cylindricalKernelRowOn (J x) j 0 b z) =
          fun _ : Torus2 => (0 : E) := by
        funext x
        rw [cylindricalKernelRowOn, indicator_of_notMem (s := A) hz]
      rw [hEq]
      exact continuous_const
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  obtain ⟨Z, hZ, hVersion⟩ :=
    hW.exists_measurable_cylindricalVectorIntegral_family_of_continuous F hFc
  refine ⟨Z, hZ.stronglyMeasurable, ?_,
    fun x => lollipop_slice_second_moment hW (J x) b (F x) (hF x) (hVersion x)⟩
  intro x
  obtain ⟨_, _, _, _, _, hLim⟩ :=
    hW.exists_continuous_lowerCutoff_noisePathIntegral_of_power hb (hTails x)
      (γ := 0) le_rfl (by norm_num) Cb (hPower x)
  filter_upwards [hLim, hVersion x] with w hw hEq
  rw [hEq]
  exact hw.2

private theorem lollipop_integrated_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ} (hT : 0 < T) {J : Torus2 → ℝ → Torus2 → E →L[ℝ] E} {D : ℝ≥0∞}
    (hJoint : Continuous (fun z : Ioo (0 : ℝ) T × (Torus2 × Torus2) =>
      J z.2.2 z.1 z.2.1))
    (hPole : ∀ s ∈ Ioc (0 : ℝ) (T / 2), ∀ (y : Torus2) (j : Fin (Module.finrank ℝ E)),
      (∫⁻ x, ‖J x s y (stdOrthonormalBasis ℝ E j)‖ₑ ^ (2 : ℕ)) ≤
        D * ENNReal.ofReal (T - s)⁻¹)
    {Z : Torus2 × Ω → E} (hZ : Measurable Z)
    (hSlice : ∀ x : Torus2, (∫⁻ w, ‖Z (x, w)‖ₑ ^ (2 : ℕ) ∂P) =
      ∫⁻ z in Prod.fst ⁻¹' Ioc (0 : ℝ) (T / 2),
        ∑ j, ‖J x z.1 z.2 (stdOrthonormalBasis ℝ E j)‖ₑ ^ (2 : ℕ)) :
    (∫⁻ z, ‖Z z‖ₑ ^ (2 : ℕ) ∂((volume : Measure Torus2).prod P)) ≤
      (Module.finrank ℝ E : ℝ≥0∞) * D * (volume : Measure Torus2) univ *
        ENNReal.ofReal (Real.log 2) := by
  let ν : Measure Torus2 := volume
  let m := Module.finrank ℝ E
  have hbT : T / 2 < T := by linarith
  let A : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) (T / 2)
  have hA : MeasurableSet A := measurableSet_Ioc.preimage measurable_fst
  let e := stdOrthonormalBasis ℝ E
  let H (p : Torus2 × (ℝ × Torus2)) : ℝ≥0∞ :=
    (Prod.snd ⁻¹' A).indicator (fun p => ∑ j, ‖J p.1 p.2.1 p.2.2 (e j)‖ₑ ^ (2 : ℕ)) p
  have hHA : MeasurableSet (Prod.snd ⁻¹' A : Set (Torus2 × (ℝ × Torus2))) :=
    hA.preimage measurable_snd
  have hH : Measurable H := by
    let E : Set (Torus2 × (ℝ × Torus2)) := Prod.snd ⁻¹' A
    let f (p : E) := ∑ j, ‖J p.1.1 p.1.2.1 p.1.2.2 (e j)‖ₑ ^ (2 : ℕ)
    have hMap : Continuous (fun p : E =>
        (⟨p.1.2.1, p.2.1, p.2.2.trans_lt hbT⟩, p.1.2.2, p.1.1) :
          E → Ioo (0 : ℝ) T × (Torus2 × Torus2)) :=
      ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _).prodMk
        ((continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).prodMk
          (continuous_fst.comp continuous_subtype_val))
    have hf : Measurable f :=
      Finset.measurable_sum _ fun j _ => (((hJoint.comp hMap).clm_apply
        (continuous_const (y := e j))).enorm.measurable).pow_const _
    refine measurable_of_restrict_of_restrict_compl hHA ?_ ?_
    · have heq : E.domRestrict H = f := by
        funext p
        change H p.val = f p
        exact indicator_of_mem (s := Prod.snd ⁻¹' A) p.2 _
      rwa [heq]
    · have heq : Eᶜ.domRestrict H = fun _ => (0 : ℝ≥0∞) := by
        funext p
        change H p.val = 0
        exact indicator_of_notMem (s := Prod.snd ⁻¹' A) p.2 _
      rw [heq]
      exact measurable_const
  have hPoleSum (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (T / 2)) (y : Torus2) :
      (∫⁻ x, H (x, s, y) ∂ν) ≤
        (m : ℝ≥0∞) * (D * ENNReal.ofReal (T - s)⁻¹) := by
    let s₀ : Ioo (0 : ℝ) T := ⟨s, hs.1, hs.2.trans_lt hbT⟩
    have hJ : Continuous (fun x => J x s y) :=
      hJoint.comp (f := fun x => (s₀, y, x))
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have heq (x : Torus2) : H (x, s, y) = ∑ j, ‖J x s y (e j)‖ₑ ^ (2 : ℕ) :=
      indicator_of_mem (show (x, s, y) ∈ Prod.snd ⁻¹' A from hs) _
    simp_rw [heq]
    rw [lintegral_finsetSum _ (fun j _ => ((hJ.clm_apply
      (continuous_const (y := e j))).enorm.measurable).pow_const _)]
    calc
      _ ≤ ∑ _j : Fin m, D * ENNReal.ofReal (T - s)⁻¹ :=
        Finset.sum_le_sum fun j _ => hPole s hs y j
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ = ∫⁻ x, ∫⁻ z : ℝ × Torus2, H (x, z) ∂volume ∂ν := by
      rw [lintegral_prod _ (hZ.enorm.pow_const _).aemeasurable]
      refine lintegral_congr fun x => ?_
      rw [hSlice x, ← lintegral_indicator hA]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ A
      · rw [indicator_of_mem hz]
        exact (indicator_of_mem (show (x, z) ∈ Prod.snd ⁻¹' A from hz)
          (fun p => ∑ j, ‖J p.1 p.2.1 p.2.2 (e j)‖ₑ ^ (2 : ℕ))).symm
      · rw [indicator_of_notMem hz]
        exact (indicator_of_notMem (show (x, z) ∉ Prod.snd ⁻¹' A from hz)
          (fun p => ∑ j, ‖J p.1 p.2.1 p.2.2 (e j)‖ₑ ^ (2 : ℕ))).symm
    _ = ∫⁻ s in Ioc (0 : ℝ) (T / 2), ∫⁻ y, ∫⁻ x, H (x, s, y) ∂ν ∂ν := by
      rw [← lintegral_prod H hH.aemeasurable, lintegral_prod_symm H hH.aemeasurable,
        Measure.volume_eq_prod, lintegral_prod _ (hH.lintegral_prod_left' (μ := ν)).aemeasurable,
        ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun s => ?_
      by_cases hs : s ∈ Ioc (0 : ℝ) (T / 2)
      · rw [indicator_of_mem hs]
      · rw [indicator_of_notMem hs]
        have hZero (x y : Torus2) : H (x, s, y) = 0 :=
          indicator_of_notMem (show (x, s, y) ∉ Prod.snd ⁻¹' A from hs) _
        simp_rw [hZero, lintegral_zero]
    _ ≤ ∫⁻ s in Ioc (0 : ℝ) (T / 2),
        ((m : ℝ≥0∞) * D * ν univ) *
          ENNReal.ofReal (T - s)⁻¹ := by
      refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
      refine (lintegral_mono (hPoleSum s hs)).trans_eq ?_
      rw [lintegral_const]
      ac_rfl
    _ = (m : ℝ≥0∞) * D * ν univ * ENNReal.ofReal (Real.log 2) := by
      have hInv : Measurable (fun s : ℝ => ENNReal.ofReal (T - s)⁻¹) :=
        (measurable_const.sub measurable_id).inv.ennreal_ofReal
      rw [lintegral_const_mul'' _ hInv.aemeasurable,
        lollipop_lintegral_inverse_lag hT]

/-- Internal (#98; TeX L13102ff.). The stochastic convolution of the rotated kernel difference
over the first half exists as a jointly measurable field, with the L² bound of the lollipop
difference. -/
theorem lollipopDifference_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {κ C : ℝ}, 0 < κ → κ < 1 / 2 → 0 ≤ C →
      ∃ c₀ D : ℝ, 0 < c₀ ∧ 0 < D ∧
      ∀ {T K : ℝ}, T ∈ Ioc 0 1 → 1 ≤ K →
      ∀ {Bs B U L : ℝ → Torus2 → OneFormVal 𝔤} {u₀ : TestDual (OneFormVal 𝔤)}
        {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G},
      IsYMFlowOn S (Icc 0 T) Bs →
      covariantHeatJetOrderTwoNormCurv S κ (-κ) T Bs u₀ ≤ ENNReal.ofReal K →
      gronwallPertLoss S C₀ T Bs 2 * ENNReal.ofReal (T ^ ((1 - κ) / 2) * K) ≤ ENNReal.ofReal c₀ →
      RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀ →
      ∀ {qB qs : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket T B qB → IsCovHeatKernelCurv S S.bracket T Bs qs →
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual (OneFormVal 𝔤)),
        IsCylindricalWiener 𝓕 P W →
      ∃ Z : Torus2 × Ω → OneFormVal 𝔤, StronglyMeasurable Z ∧
        (∀ x : Torus2, ∀ᵐ w ∂P,
          Tendsto (fun r =>
            noisePathIntegral (W w) (rotatedKernelDifference S g qB qs T x) r (T / 2))
            (𝓝[>] (0 : ℝ)) (𝓝 (Z (x, w)))) ∧
        (∫⁻ z, ‖Z z‖ₑ ^ (2 : ℕ) ∂((volume : Measure Torus2).prod P)) ≤
          ENNReal.ofReal D * (gronwallPertLoss S C₀ T Bs 1) ^ (2 : ℕ) *
            (gronwallPertLoss S C₀ T B 1 + gronwallPertLoss S C₀ T Bs 1) *
            ENNReal.ofReal (T ^ ((1 - κ) / 2) * K) := by
  classical
  filter_upwards [Proofs.lollipop_fixedPole_l2_bound S] with C₀ hPole
  intro κ C hκ hκ' hC
  obtain ⟨c₀, hc₀, D, hD, hPole⟩ := hPole hκ hκ' hC
  let ν : Measure Torus2 := volume
  let m := Module.finrank ℝ Y
  let d := (1 + (m : ℝ)) * (1 + (ν univ).toReal * Real.log 2) * D
  have hLog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨c₀, d, hc₀.1, by dsimp [d]; positivity, ?_⟩
  intro T K hT hK Bs B U L u₀ g g₀ hBs hDatum hSmall hWitness qB qs hqB hqs Ω mΩ
    P hProb 𝓕 W hW
  let b : ℝ≥0 := ⟨T / 2, by positivity [hT.1]⟩
  have hb : 0 < b := by exact_mod_cast (show 0 < T / 2 by positivity [hT.1])
  have hbT : (b : ℝ) < T := by change T / 2 < T; linarith [hT.1]
  let J := rotatedKernelDifference S g qB qs T
  have hWitnessData := hWitness
  obtain ⟨_, _, _, hg, _, ⟨_, _, _, _, hFlow⟩, _, _, _, _, hCurv, _⟩ := hWitnessData
  have hB := hFlow.2.1
  have hSmooth := rotatedKernelDifference_contDiffOn S hT.1 hg
    (show IsFundamentalSolOn _ _ _ from hqB) (show IsFundamentalSolOn _ _ _ from hqs)
  obtain ⟨hJoint, hTails⟩ := lollipop_kernel_regularity (J := J) hbT hSmooth
  have hFin := lollipop_rough_curvature_finite S hκ' hT.1 (mul_nonneg hC (zero_le_one.trans hK))
    hBs hB (fun t ht => (hCurv t ht ⊤ (Or.inr rfl)).1)
  obtain ⟨CB, hCB⟩ := lollipop_positive_lag_bound S hT.1 hB hFin hqB
  obtain ⟨CS, hCS⟩ := lollipop_positive_lag_bound S hT.1 (hBs.mono Ioc_subset_Icc_self)
    (twoFormL1LinfNorm_curvature_ne_top S hT.1 hBs) hqs
  let Cb := CB + CS
  have hBound (x : Torus2) (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (b : ℝ)) (y : Torus2) :
      ‖J x s y‖ ≤ (Cb : ℝ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ Cb.coe_nonneg
    intro v
    let u := Proofs.adjointOneFormOperator S (g s y) v
    let w := Proofs.adjointOneFormOperator S (g T x)⁻¹ (qB s y T x u)
    have hu : ‖u‖ = ‖v‖ := Proofs.adjointOneFormOperator_norm_eq S (g s y) v
    have hw : ‖w‖ = ‖qB s y T x u‖ :=
      Proofs.adjointOneFormOperator_norm_eq S (g T x)⁻¹ (qB s y T x u)
    change ‖w - qs s y T x v‖ ≤ (Cb : ℝ) * ‖v‖
    calc
      _ ≤ ‖w‖ + ‖qs s y T x v‖ := norm_sub_le w (qs s y T x v)
      _ ≤ (CB : ℝ) * ‖v‖ + (CS : ℝ) * ‖v‖ := by
        rw [hw]
        apply add_le_add
        · exact ((qB s y T x).le_opNorm u).trans
            (by rw [hu]; exact mul_le_mul_of_nonneg_right (hCB s hs y x) (norm_nonneg v))
        · exact ((qs s y T x).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (hCS s hs y x) (norm_nonneg v))
      _ = _ := by
        change _ = ((CB + CS : ℝ≥0) : ℝ) * ‖v‖
        rw [NNReal.coe_add, add_mul]
  obtain ⟨Z, hZ, hLim, hSlice⟩ :=
    lollipop_field hW hb hbT hJoint hTails Cb hBound
  refine ⟨Z, hZ, hLim, ?_⟩
  let M := (gronwallPertLoss S C₀ T Bs 1) ^ (2 : ℕ) *
    (gronwallPertLoss S C₀ T B 1 + gronwallPertLoss S C₀ T Bs 1)
  let a := T ^ ((1 - κ) / 2) * K
  have ha : 0 ≤ a := mul_nonneg (Real.rpow_nonneg hT.1.le _) (zero_le_one.trans hK)
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have hPoleBound (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (T / 2)) (y : Torus2) (j : Fin m) :
      (∫⁻ x, ‖J x s y (stdOrthonormalBasis ℝ Y j)‖ₑ ^ (2 : ℕ)) ≤
        (ENNReal.ofReal D * M * ENNReal.ofReal a) * ENNReal.ofReal (T - s)⁻¹ := by
    let e := stdOrthonormalBasis ℝ Y
    have hj := hPole hT hBs hK hSmall hDatum hWitness hqB hqs s hs y (e j)
      (le_of_eq (e.orthonormal.norm_eq_one j))
    calc
      _ ≤ ENNReal.ofReal D * M * ENNReal.ofReal (a / (T - s)) := by
        simpa only [J, e, rotatedKernelDifference, sub_apply,
          ContinuousLinearMap.comp_apply, M, a, mul_assoc] using hj
      _ = _ := by simp only [div_eq_mul_inv, ENNReal.ofReal_mul ha, mul_assoc]
  refine (lollipop_integrated_bound hT.1 (D := ENNReal.ofReal D * M * ENNReal.ofReal a)
    hJoint hPoleBound hZ.measurable hSlice).trans ?_
  have hν : ν univ ≠ ⊤ := measure_ne_top _ _
  have hd : (m : ℝ≥0∞) * ν univ * ENNReal.ofReal (Real.log 2) * ENNReal.ofReal D ≤
      ENNReal.ofReal d := by
    rw [← ENNReal.ofReal_toReal hν, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [d]
    rw [mul_assoc (m : ℝ) (ν univ).toReal (Real.log 2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (le_add_of_nonneg_left zero_le_one)
      (le_add_of_nonneg_left zero_le_one) (by positivity) (by positivity)) hD.le
  have h := mul_le_mul_right (mul_le_mul_right hd M) (ENNReal.ofReal a)
  simpa only [M, a, mul_assoc, mul_left_comm, mul_comm] using h

end YangMillsGlobal
