module

public import YangMillsGlobal.Frozen.Setting.YMHSetting
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Local.DyadicDuhamel
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.IsParabolicC10On
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Params.RoughDataWeightOf

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import YangMillsGlobal.Heat.CovariantIntegralCalculus
import YangMillsGlobal.Heat.CovariantSchauder
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.RoughCoefficientBounds
import YangMillsGlobal.Heat.TransportParametrix
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.LocalTheory.WeightedSpaces
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.FlatHeat.TorusJet
import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import YangMillsGlobal.YMFlow.RoughBackgroundSmoothForcedEvolution

/-! # Derivative commutator of the dyadic Duhamel block

The scalar estimate from `kernel:lem-commutator-derivative` (TeX L8793–8841).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal

open Proofs

section DuhamelCommutator

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem exists_classical_covLap_forced_zero (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc a b ×ˢ univ)) {f : ℝ → Torus2 → E}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2))
      (Icc a b ×ˢ univ)) :
    ∃ u : ℝ → Torus2 → E,
      IsClassicalSolOn (fun r φ y => covLap act (B r) φ y + f r y) (Icc a b) u ∧ u a = 0 := by
  let A := act.toContinuousBilinearMap
  let D (j : Fin 2) (r : ℝ) := covLapFirstOrder A (B r) j
  let c (r : ℝ) := covLapDivergencePotential A (B r)
  have hD (j : Fin 2) := contDiffOn_covLapFirstOrder_lift A hB j
  have hc : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => c z.1 (torusProj z.2)) (Icc a b ×ˢ univ) := by
    rw [contDiffOn_infty]
    intro k
    have hZ := contDiffOn_covLapZerothOrder_lift A hab (m := (k : ℕ∞ω))
      (by simpa only [Nat.cast_succ] using (contDiffOn_infty.mp hB) k.succ)
    have hd (j : Fin 2) := contDiffOn_torusPartial_lift (f := D j) hab (m := (k : ℕ∞ω))
      (by simpa only [Nat.cast_succ] using (contDiffOn_infty.mp (hD j)) k.succ) j
    simpa only [c, D, covLapDivergencePotential, Fin.sum_univ_two] using hZ.sub (hd 0 |>.add (hd 1))
  obtain ⟨u, P, hu, hu₀, _, hP⟩ := exists_smooth_forcedDivergenceHeatSlab_zero hab D c f hD hc hf
  refine ⟨fun r y => u r y, ⟨hu, fun r hr x => ?_⟩, funext fun y => by simp [hu₀]⟩
  rw [interior_Icc] at hr
  have hr' := Ioo_subset_Icc_self hr
  have hDer := (hP r hr').1.hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  apply ((ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt r hDer).congr_deriv
  change P r x = _
  rw [(hP r hr').2]
  apply congrArg (fun z : E => z + f r x)
  have hAct : (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap = act := by
    ext X v
    exact act.toContinuousBilinearMap_apply X v
  have hBs : ContDiff ℝ 1 (B r ∘ torusProj) :=
    (contDiff_torusLift_slice hB hr').of_le (by simp)
  have hus : ContDiff ℝ 2 (u r ∘ torusProj) :=
    (contDiff_torusLift_slice (f := fun s y => u s y) hu hr').of_le (by simp)
  simpa only [torusDivergenceHeatOperator, D, c, covLapDivergencePotential, sub_add_cancel,
    Finset.sum_add_distrib, add_assoc, hAct] using (covLap_eq_sum_torusPartial_add A hBs hus x).symm

private theorem continuousOn_heat_source
    {L : ℝ → (Torus2 → E) → Torus2 → E} {T r : ℝ} (hr : r ≤ T)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsFundamentalSolOn L T p)
    (x : Torus2) :
    ContinuousOn (fun z : ℝ × Torus2 => p z.1 z.2 r x) (Ioo 0 r ×ˢ univ) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have hC : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => p z.1 (torusProj z.2) r (torusProj ξ))
      (Ioo 0 r ×ˢ univ) :=
    hp.1.continuousOn.comp (continuous_fst.prodMk
      (continuous_snd.prodMk (continuous_const.prodMk continuous_const))).continuousOn
      (fun _ hz => ⟨hz.1.1, hz.1.2, hr⟩)
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_torusLift_slab (f := fun s y => p s y r (torusProj ξ)) hC).comp
    (((continuous_fst.comp continuous_subtype_val).subtype_mk (fun z => z.property.1)).prodMk
      (continuous_snd.comp continuous_subtype_val))

private theorem contDiff_heat_spatial
    {L : ℝ → (Torus2 → E) → Torus2 → E} {T s t : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsFundamentalSolOn L T p)
    (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
    ContDiff ℝ 1 (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      p s (torusProj z.1) t (torusProj z.2)) :=
  (hp.1.comp_contDiff
    (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
    (fun _ => ⟨hs, hst, ht⟩)).of_le (by simp)

private theorem differentiable_heat_integral
    {K : Torus2 → Torus2 → E →L[ℝ] E}
    (hK : ContDiff ℝ 1 (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      K (torusProj z.1) (torusProj z.2))) (g : C(Torus2, E)) :
    Differentiable ℝ ((fun x => ∫ y, K y x (g y)) ∘ torusProj) := by
  let H (q : Torus2 × (Fin 2 → ℝ)) := K q.1 (torusProj q.2) (g q.1)
  let L (q : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := K (torusProj q.1) (torusProj q.2)
  let D (q : Torus2 × (Fin 2 → ℝ)) := fderiv ℝ (fun v => H (q.1, v)) q.2
  have hQ := torusProj_isOpenQuotientMap.prodMap
    (IsOpenQuotientMap.id (X := Fin 2 → ℝ))
  have hH : Continuous H := hQ.continuous_comp_iff.mp
    (hK.continuous.clm_apply (g.continuous.comp
      (torusProj_isOpenQuotientMap.continuous.comp continuous_fst)))
  have hDer (y : Torus2) (v : Fin 2 → ℝ) : HasFDerivAt (fun z => H (y, z)) (D (y, v)) v := by
    obtain ⟨η, rfl⟩ := torusProj_surjective y
    exact (((ContinuousLinearMap.apply ℝ E (g (torusProj η))).contDiff.comp
      (hK.comp (contDiff_const.prodMk contDiff_id))).differentiable (by simp) v).hasFDerivAt
  have hD : Continuous D := by
    apply hQ.continuous_comp_iff.mp
    let P := ContinuousLinearMap.inr ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)
    let T (q : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
      (ContinuousLinearMap.apply ℝ E (g (torusProj q.1))).comp ((fderiv ℝ L q).comp P)
    have hT : Continuous T :=
      ((ContinuousLinearMap.apply ℝ E).continuous.comp
        (g.continuous.comp (torusProj_isOpenQuotientMap.continuous.comp continuous_fst))).clm_comp
        ((contDiff_one_iff_fderiv.mp hK).2.clm_comp continuous_const)
    refine hT.congr fun q => ?_
    exact (((ContinuousLinearMap.apply ℝ E (g (torusProj q.1))).hasFDerivAt.comp q.2
      ((hK.differentiable (by simp) q).hasFDerivAt.comp q.2
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2))).fderiv).symm
  intro ξ
  obtain ⟨M, hM⟩ := (isCompact_univ.prod (isCompact_closedBall ξ 1)).exists_bound_of_continuousOn
    hD.continuousOn
  have hInt (v : Fin 2 → ℝ) : Integrable (fun y => H (y, v)) volume :=
    (hH.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (F := fun v y => H (y, v)) (F' := fun v y => D (y, v)) (Metric.ball_mem_nhds ξ zero_lt_one)
    (Eventually.of_forall fun v => (hInt v).aestronglyMeasurable) (hInt ξ)
    (hD.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    (Eventually.of_forall fun y v hv => hM (y, v)
      ⟨mem_univ _, Metric.ball_subset_closedBall hv⟩)
    (integrable_const M) (Eventually.of_forall fun y v _ => hDer y v)).differentiableAt

omit [FiniteDimensional ℝ 𝔤] in
private theorem aestronglyMeasurable_covD_of_integral_fields
    {μ : Measure ℝ} (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤)
    (F : ℝ → Torus2 → E) (hF : ∀ x, AEStronglyMeasurable (fun s => F s x) μ)
    (hDiff : ∀ᵐ s ∂μ, Differentiable ℝ (F s ∘ torusProj))
    (i : Fin 2) (x : Torus2) : AEStronglyMeasurable (fun s => covD act A i (F s) x) μ := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let v : Fin 2 → ℝ := Pi.single i 1
  let z (k : ℕ) := (1 : ℝ) / (k + 1)
  have hz : Tendsto z atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k => by
        have hk : 0 < (k : ℝ) + 1 := by positivity
        simpa [z] using hk.ne'⟩
  have hPartial : AEStronglyMeasurable (fun s => torusPartial i (F s) (torusProj ξ)) μ := by
    apply aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun k s => slope (fun r => F s (torusProj (ξ + r • v))) 0 (z k))
    · intro k
      simp only [slope, sub_zero, zero_smul, add_zero]
      exact ((hF _).sub (hF _)).const_smul _
    · filter_upwards [hDiff] with s hs
      have hLine : HasDerivAt (fun r : ℝ => ξ + r • v) v 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ξ)
      have h := (hs (ξ + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hLine
      rw [torusPartial_torusProj (hs ξ)]
      simpa only [Function.comp_def, id_eq, zero_smul, add_zero, v] using h.tendsto_slope.comp hz
  exact hPartial.add
    ((act (A (torusProj ξ) i)).toContinuousLinearMap.continuous.comp_aestronglyMeasurable (hF _))

private theorem covD_heat_time_integral
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {a r T : ℝ} (ha : 0 ≤ a) (hr : r ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : Continuous (B r))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {f : ℝ → Torus2 → E} (hf : ContinuousOn (fun z : ℝ × Torus2 => f z.1 z.2)
      (Ioo a r ×ˢ univ))
    (m d : ℝ → ℝ) (hm : IntegrableOn m (Ioo a r)) (hd : IntegrableOn d (Ioo a r))
    (i : Fin 2)
    (hbound : ∀ s ∈ Ioo a r, ∀ x,
      ‖∫ y, p s y r x (f s y)‖ ≤ m s ∧
        ‖covD act (B r) i (fun z => ∫ y, p s y r z (f s y)) x‖ ≤ d s) :
    (∀ x, IntegrableOn (fun s => ∫ y, p s y r x (f s y)) (Ioo a r)) ∧
      (∀ x, IntegrableOn (fun s => covD act (B r) i
        (fun z => ∫ y, p s y r z (f s y)) x) (Ioo a r)) ∧
      ∀ x, covD act (B r) i (fun z => ∫ s in Ioo a r, ∫ y, p s y r z (f s y)) x =
        ∫ s in Ioo a r, covD act (B r) i (fun z => ∫ y, p s y r z (f s y)) x := by
  let μ := (volume : Measure ℝ).restrict (Ioo a r)
  let F (s : ℝ) (x : Torus2) := ∫ y, p s y r x (f s y)
  have hF (x : Torus2) : AEStronglyMeasurable (fun s => F s x) μ := by
    apply AEStronglyMeasurable.integral_prod_right' (ν := (volume : Measure Torus2))
      (f := fun z : ℝ × Torus2 => p z.1 z.2 r x (f z.1 z.2))
    rw [show μ = volume.restrict (Ioo a r) from rfl, Measure.restrict_prod_eq_prod_univ]
    have hsub : Ioo a r ⊆ Ioo 0 r := fun _ hs => ⟨ha.trans_lt hs.1, hs.2⟩
    have hC := ((continuousOn_heat_source hr hp x).mono (prod_mono hsub Subset.rfl)).clm_apply hf
    exact hC.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
  have hDiff : ∀ᵐ s ∂μ, Differentiable ℝ (F s ∘ torusProj) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := a) (b := r))] with s hs
    exact differentiable_heat_integral (contDiff_heat_spatial hp (ha.trans_lt hs.1) hs.2 hr)
      ⟨f s, hf.comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ => ⟨hs, mem_univ _⟩)⟩
  have hM : ∀ᵐ s ∂μ, ∀ x, ‖F s x‖ ≤ m s ∧ ‖covD act (B r) i (F s) x‖ ≤ d s :=
    ae_restrict_of_forall_mem measurableSet_Ioo hbound
  have hFi (x : Torus2) : Integrable (fun s => F s x) μ :=
    Integrable.mono' hm (hF x) (hM.mono fun s hs => (hs x).1)
  have hDi (x : Torus2) : Integrable (fun s => covD act (B r) i (F s) x) μ :=
    Integrable.mono' hd (aestronglyMeasurable_covD_of_integral_fields act (B r) F hF hDiff i x)
      (hM.mono fun s hs => (hs x).2)
  exact ⟨hFi, hDi, covD_integral_of_dominated act (B r) hB i F m d hm hd hFi hDi hM hDiff⟩

private theorem twoFormNorm_smul_curvature (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2) {c : ℝ} (hc : 0 ≤ c) :
    twoFormNorm (fun i j => c • curvature S A x i j) = c * ‖curvature S A x 0 1‖ := by
  simp only [twoFormNorm, Fin.sum_univ_two, curvature_self, curvature_swap S A x 0 1,
    norm_zero, norm_smul, norm_neg, Real.norm_of_nonneg hc, mul_zero]
  rw [show (1 / 2 : ℝ) *
      ((0 ^ 2 + (c * ‖curvature S A x 0 1‖) ^ 2) + ((c * ‖curvature S A x 0 1‖) ^ 2 + 0 ^ 2)) =
      (c * ‖curvature S A x 0 1‖) ^ 2 by ring,
    Real.sqrt_sq (mul_nonneg hc (norm_nonneg _))]

private theorem weighted_curvature_l2_le_curvNorm (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {a b T e : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ENNReal.ofReal (Real.sqrt (∫ s in a..b, (s ^ (1 / 2 + e) *
      (⨆ x : Torus2, ‖curvature S (B s) x 0 1‖)) ^ 2)) ≤
      curvNorm S B (fun s x i j => s ^ e • curvature S (B s) x i j) 0 T 0 := by
  let F := fun s x i j => s ^ e • curvature S (B s) x i j
  let f := fun s : ℝ => s ^ (1 / 2 + e) * (⨆ x : Torus2, ‖curvature S (B s) x 0 1‖)
  have hI : 0 ≤ ∫ s in a..b, f s ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hab (fun _ => sq_nonneg _)
  have hpt (s : ℝ) (hs : s ∈ Ioc a b) :
      ENNReal.ofReal (f s ^ 2) ≤ weightedTwoFormSup S B F [] (1 / 2) 0 s ^ (2 : ℝ) := by
    have hs₀ := ha.trans_lt hs.1
    have h := ofReal_iSup_le_iSup_ofReal (fun x : Torus2 => s ^ e * ‖curvature S (B s) x 0 1‖)
    rw [← Real.mul_iSup_of_nonneg (Real.rpow_nonneg hs₀.le _)] at h
    have hf : f s = s ^ (1 / 2 : ℝ) *
        (s ^ e * ⨆ x : Torus2, ‖curvature S (B s) x 0 1‖) := by
      dsimp only [f]
      rw [Real.rpow_add hs₀, mul_assoc]
    rw [← Real.rpow_two, ← ENNReal.ofReal_rpow_of_nonneg (x := f s)
      (mul_nonneg (Real.rpow_nonneg hs₀.le _) (Real.iSup_nonneg fun _ => norm_nonneg _))
      (by norm_num : (0 : ℝ) ≤ 2)]
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    rw [hf, ENNReal.ofReal_mul (Real.rpow_nonneg hs₀.le _), weightedTwoFormSup, sub_zero]
    change ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * _ ≤
      ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * ⨆ x, ENNReal.ofReal (twoFormNorm (F s x))
    simp only [F, twoFormNorm_smul_curvature S _ _ (Real.rpow_nonneg hs₀.le _)]
    exact mul_le_mul_of_nonneg_left h zero_le
  change ENNReal.ofReal (Real.sqrt (∫ s in a..b, f s ^ 2)) ≤ curvNorm S B F 0 T 0
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hI (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine le_trans (b := (∫⁻ s in Ioc 0 T,
    weightedTwoFormSup S B F [] (1 / 2) 0 s ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
    (ENNReal.rpow_le_rpow ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2)) ?_
  · refine ((by rw [restrict_Ioc_eq_restrict_Icc]; exact
      ofReal_intervalIntegral_le_lintegral hab (fun _ _ => sq_nonneg _) :
        ENNReal.ofReal (∫ s in a..b, f s ^ 2) ≤ ∫⁻ s in Ioc a b, ENNReal.ofReal (f s ^ 2)).trans
      (setLIntegral_mono' measurableSet_Ioc hpt)).trans ?_
    exact lintegral_mono_set (Ioc_subset_Ioc ha hb)
  · rw [curvNorm_eq_Ioc]
    simp only [F, Finset.range_one, Finset.sum_singleton, covariantDerivativeWords,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_zero, zero_add,
      zero_div]
    exact le_self_add

private theorem weightedCurvature01L2Sq_bound (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {s r T : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ T) :
    ENNReal.ofReal (Real.sqrt (weightedCurvature01L2Sq S B s r)) ≤
      curvNorm S B (fun t => curvature S (B t)) 0 T 0 := by
  let F (t : ℝ) := ⨆ x : Torus2, ‖curvature S (B t) x 0 1‖
  let L := fun t : ℝ => weightedTwoFormSup S B (fun t => curvature S (B t)) [] (1 / 2) 0 t
  have hW : 0 ≤ weightedCurvature01L2Sq S B s r :=
    intervalIntegral.integral_nonneg hsr fun t ht =>
      mul_nonneg (sub_nonneg.mpr ht.1) (sq_nonneg _)
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hW (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    _ ≤ (∫⁻ t in Ioc 0 T, L t ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      have h := ofReal_intervalIntegral_le_lintegral (φ := fun t => (t - s) * F t ^ 2)
        hsr (fun t ht => mul_nonneg (sub_nonneg.mpr ht.1.le) (sq_nonneg _))
      rw [← restrict_Ioc_eq_restrict_Icc] at h
      refine h.trans ((setLIntegral_mono' measurableSet_Ioc (fun t ht => ?_)).trans
        (lintegral_mono_set (Ioc_subset_Ioc hs hr)))
      have ht₀ := hs.trans ht.1.le
      have hpow : t * F t ^ 2 = (t ^ (1 / 2 : ℝ) * F t) ^ 2 := by
        rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt ht₀]
      refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (sub_le_self t hs) (sq_nonneg (F t)))).trans ?_
      rw [hpow, ENNReal.ofReal_pow
        (mul_nonneg (Real.rpow_nonneg ht₀ _) (Real.iSup_nonneg fun _ => norm_nonneg _)),
        ← ENNReal.rpow_natCast]
      norm_num only [Nat.cast_ofNat]
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht₀ _)]
      unfold L weightedTwoFormSup
      rw [sub_zero]
      change ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * _ ≤
        ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * ⨆ x, ENNReal.ofReal (twoFormNorm (curvature S (B t) x))
      simp only [twoFormNorm_curvature_eq_norm]
      exact mul_le_mul_of_nonneg_left (ofReal_iSup_le_iSup_ofReal _) zero_le
    _ ≤ _ := by
      rw [curvNorm_eq_Ioc]
      simp only [L, Finset.range_one, Finset.sum_singleton, covariantDerivativeWords,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_zero,
        zero_add, zero_div]
      exact le_self_add

private theorem eq_heat_integral_of_classical_zero
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {a r b T : ℝ} (ha : 0 < a) (har : a < r) (hr : r ≤ b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {u f : ℝ → Torus2 → E} (hu : IsClassicalSolOn
      (fun t v y => covLap act (B t) v y + f t y) (Icc a b) u) (hu₀ : u a = 0)
    (hf : ContinuousOn (fun z : ℝ × Torus2 => f z.1 z.2) (Icc a b ×ˢ univ))
    (x : Torus2) : u r x = ∫ s in Ioo a r, ∫ y, p s y r x (f s y) := by
  have hsub : Icc a r ⊆ Icc a b := Icc_subset_Icc le_rfl hr
  rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le har.le]
  rw [eq_integral_isCovHeatKernel_add_duhamel_of_isClassicalSolOn_act S act hSkew hB hp
    ha har (hr.trans hb) (hf.mono (prod_mono hsub Subset.rfl))
    ⟨hu.1.mono (prod_mono hsub Subset.rfl), fun t ht => hu.2 t (interior_mono hsub ht)⟩ x,
    hu₀]
  simp

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem continuousOn_torus_of_lift {f : ℝ → Torus2 → E} {I : Set ℝ}
    (hf : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => f q.1 (torusProj q.2)) (I ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × Torus2 => f q.1 q.2) (I ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_torusLift_slab (f := f) hf).comp
    (((continuous_fst.comp continuous_subtype_val).subtype_mk (fun q => q.property.1)).prodMk
      (continuous_snd.comp continuous_subtype_val))

private theorem cutoff_norm_mem_Icc {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (u : ℝ) :
    χ u ∈ Icc (0 : ℝ) 1 := by
  by_cases hu : 0 ≤ u
  · exact hχ.2.1 u hu
  · have hz : χ u = 0 := by
      by_contra hne
      have h := (hχ.2.2.1 hne).1
      linarith
    simp [hz]

private theorem weighted_cutoff_gradient_integral {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {M w r : ℝ} (hM : 0 < M) (hr : 0 < r) (hw : 0 ≤ w) (hw₁ : w ≤ 1) (t : ℝ) :
    IntegrableOn (fun s => (r - s) ^ (-(1 / 2 : ℝ)) * χ (M ^ 2 * (t - s))) (Ioo 0 r) ∧
      (∫ s in Ioo 0 r, (r - s) ^ (-(1 / 2 : ℝ)) * χ (M ^ 2 * (t - s))) ≤
        8 * (r ^ (w / 2) * M ^ (-(1 - w))) := by
  obtain ⟨hi, h, _, _⟩ := integral_rpow_neg_half_mul_chi_lag_le hχ.1.continuous.measurable
    hχ.2.1 hχ.2.2.1 hM t r
  rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Ico] at hi
  rw [← restrict_Ioo_eq_restrict_Ico] at h
  refine ⟨hi, h.trans ?_⟩
  have h₁ : min (2 * Real.sqrt r) (8 / M) ≤ 8 * min (Real.sqrt r) M⁻¹ := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 8)]
    exact le_min ((min_le_left _ _).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg r)))
      ((min_le_right _ _).trans_eq (div_eq_mul_inv _ _))
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hmin := min_le_rpow_mul_rpow_one_sub (Real.sqrt_nonneg r) (inv_nonneg.mpr hM.le) hw hw₁
  simpa only [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le, ← Real.rpow_neg_eq_inv_rpow,
    show 1 / 2 * w = w / 2 by ring] using hmin

private theorem norm_curvatureContraction_le_sup (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : Torus2 → OneFormVal 𝔤) (i : Fin 2) (x : Torus2)
    {v : Fin 2 → E} {U X : ℝ} (hX : 0 ≤ X)
    (hv : ∀ j, ‖v j‖ ≤ U) (hF : ‖curvature S B x 0 1‖ ≤ X) :
    ‖curvatureContraction act (fun j => curvature S B x i j) v‖ ≤
      4 * ‖act.toContinuousBilinearMap‖ * X * U := by
  have hFl (j : Fin 2) : ‖curvature S B x i j‖ ≤ X := by
    fin_cases i <;> fin_cases j
    · simpa only [curvature_self, norm_zero] using hX
    · exact hF
    · change ‖curvature S B x 1 0‖ ≤ X
      rw [curvature_swap S B x 0 1, norm_neg]
      exact hF
    · simpa only [curvature_self, norm_zero] using hX
  have h (j : Fin 2) :
      ‖act (curvature S B x i j) (v j)‖ ≤ ‖act.toContinuousBilinearMap‖ * X * U := by
    rw [← LinearMap.toContinuousBilinearMap_apply]
    exact (act.toContinuousBilinearMap.le_opNorm₂ _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hFl j) (ContinuousLinearMap.opNorm_nonneg _)) (hv j)
        (norm_nonneg _) (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hX))
  rw [curvatureContraction, Fin.sum_univ_two, norm_smul, Real.norm_of_nonneg (by norm_num)]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (h 0) (h 1))) zero_le_two)
    |>.trans_eq (by ring)

private theorem integral_curvature_weight_le
    (S : YMHSetting n 𝔤 V) {B : ℝ → Torus2 → OneFormVal 𝔤}
    {a t T w N : ℝ} (ha : 0 < a) (hat : a < t) (ht : t ≤ T)
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hN₀ : 0 ≤ N)
    (hN : curvNorm S B (fun s x i j => s ^ (-(1 - w) / 2) • curvature S (B s) x i j)
      0 T 0 ≤ ENNReal.ofReal N) :
    let F (s : ℝ) := ⨆ x : Torus2, ‖curvature S (B s) x 0 1‖
    ContinuousOn F (Icc a t) ∧
      (∀ s ∈ Icc a t, ∀ x, ‖curvature S (B s) x 0 1‖ ≤ F s) ∧
      (∫ s in Ioo a t, s ^ (w / 2) * F s) ≤ N * Real.sqrt (t - a) := by
  intro F
  have hsub : Icc a t ⊆ Ioc 0 T := fun _ hs => ⟨ha.trans_le hs.1, hs.2.trans ht⟩
  have hF := contDiffOn_curvature_torusLift S hat (m := 0)
    ((hB.1.mono (prod_mono hsub Subset.rfl)).of_le (by simp)) 0 1
  let R : C(Icc a t × Torus2, 𝔤) := ⟨_,
    continuous_torusLift_slab (f := fun s x => curvature S (B s) x 0 1) hF.continuousOn⟩
  have hEq (s : Icc a t) : ‖R.curry s‖ = F s :=
    ContinuousMap.norm_eq_iSup_norm (R.curry s)
  have hFc : ContinuousOn F (Icc a t) := continuousOn_iff_continuous_domRestrict.mpr
    (R.curry.continuous.norm.congr hEq)
  refine ⟨hFc, fun s hs x => (R.curry ⟨s, hs⟩).norm_coe_le_norm x |>.trans
    (hEq ⟨s, hs⟩).le, ?_⟩
  let f (s : ℝ) := s ^ (w / 2) * F s
  have hf : ContinuousOn f (Icc a t) := (continuousOn_id.rpow_const
    (fun _ (hs : _ ∈ Icc a t) => Or.inl (ha.trans_le hs.1).ne')).mul hFc
  let μ : Measure ℝ := volume.restrict (Icc a t)
  have hLp : MemLp f 2 μ :=
    (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable measurableSet_Icc)).mpr
      ((hf.pow 2).integrableOn_compact isCompact_Icc)
  have hLp₁ : MemLp (fun _ : ℝ => (1 : ℝ)) 2 μ := by
    have : IsFiniteMeasure μ := by
      refine ⟨?_⟩
      simp [μ, Real.volume_Icc]
    exact memLp_const 1
  have hS := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := μ) (f := f) (g := fun _ => 1) (Real.HolderConjugate.two_two)
    (ae_restrict_of_forall_mem measurableSet_Icc (fun s hs =>
      mul_nonneg (Real.rpow_nonneg (ha.le.trans hs.1) _) (Real.iSup_nonneg fun _ => norm_nonneg _)))
    (ae_of_all _ fun _ => zero_le_one)
    (by simpa using hLp) (by simpa using hLp₁)
  have hW := weighted_curvature_l2_le_curvNorm S B (e := -(1 - w) / 2) ha.le hat.le ht
  rw [show 1 / 2 + -(1 - w) / 2 = w / 2 by ring] at hW
  have hSqrt : Real.sqrt (∫ s in Icc a t, f s ^ 2) ≤ max N 0 := by
    rw [← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le hat.le]
    exact (ENNReal.ofReal_le_iff_le_toReal ENNReal.ofReal_ne_top).mp (hW.trans hN) |>.trans_eq
      ENNReal.toReal_ofReal'
  rw [restrict_Ioo_eq_restrict_Icc]
  change (∫ s in Icc a t, f s) ≤ _
  calc
    _ ≤ Real.sqrt (∫ s in Icc a t, f s ^ 2) * Real.sqrt (t - a) := by
      simpa [μ, Real.sqrt_eq_rpow, Real.rpow_two, Real.volume_Icc,
        ENNReal.toReal_ofReal', max_eq_left (sub_nonneg.mpr hat.le)] using hS
    _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa [max_eq_left hN₀] using hSqrt)
      (Real.sqrt_nonneg _)

private theorem integrableOn_heat_action
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {a t T : ℝ} (ha : 0 ≤ a) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {f : ℝ → Torus2 → E} (hf : ContinuousOn (fun z : ℝ × Torus2 => f z.1 z.2)
      (Ioo a t ×ˢ univ))
    {m : ℝ → ℝ} (hm : IntegrableOn m (Ioo a t))
    (hbound : ∀ s ∈ Ioo a t, ∀ x, ‖f s x‖ ≤ m s) (x : Torus2) :
    IntegrableOn (fun s => ∫ y, p s y t x (f s y)) (Ioo a t) ∧
      ‖∫ s in Ioo a t, ∫ y, p s y t x (f s y)‖ ≤ ∫ s in Ioo a t, m s := by
  have hsub : Ioo a t ⊆ Ioo 0 t := fun _ hs => ⟨ha.trans_lt hs.1, hs.2⟩
  have hCont := ((continuousOn_heat_source ht hp x).mono (prod_mono hsub Subset.rfl)).clm_apply hf
  let μ : Measure ℝ := volume.restrict (Ioo a t)
  have hMeas : AEStronglyMeasurable (fun s => ∫ y, p s y t x (f s y)) μ := by
    apply AEStronglyMeasurable.integral_prod_right' (ν := (volume : Measure Torus2))
      (f := fun z : ℝ × Torus2 => p z.1 z.2 t x (f z.1 z.2))
    rw [show μ = volume.restrict (Ioo a t) from rfl, Measure.restrict_prod_eq_prod_univ]
    exact hCont.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
  have hpt : ∀ s ∈ Ioo a t, ‖∫ y, p s y t x (f s y)‖ ≤ m s := by
    intro s hs
    let g : C(Torus2, E) := ⟨f s, hf.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨hs, mem_univ _⟩)⟩
    exact (integrable_and_norm_integral_covHeatKernel_apply_le S act hSkew hB hp
      (hsub hs).1 hs.2 ht g x).2.trans
      ((ContinuousMap.norm_le _ ((norm_nonneg _).trans (hbound s hs 0))).mpr (hbound s hs))
  have hAE := ae_restrict_of_forall_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo hpt
  exact ⟨Integrable.mono' hm hMeas hAE, norm_integral_le_of_norm_le hm hAE⟩

private theorem cutoff_heat_integral_gradient
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {a t r T M w K U : ℝ} (ha : 0 ≤ a) (har : a < r) (hr : r ≤ T) (hM : 0 < M)
    (hw : 0 ≤ w) (hw₁ : w ≤ 1) (hK : 0 ≤ K) (hU : 0 ≤ U)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) {F : ℝ → Torus2 → E}
    (hF : ContinuousOn (fun z : ℝ × Torus2 => F z.1 z.2) (Ioo a r ×ˢ univ))
    (hFU : ∀ s ∈ Ioo a r, ∀ x, ‖F s x‖ ≤ U)
    (hgrad : ∀ s ∈ Ioo a r, ∀ (g : C(Torus2, E)) (x : Torus2),
      ‖covariantGradient act (B r) (fun z => ∫ y, p s y r z (g y)) x‖ ≤
        K * ‖g‖ / Real.sqrt (r - s)) (i : Fin 2) (x : Torus2) :
    let f (s : ℝ) (y : Torus2) := χ (M ^ 2 * (t - s)) • F s y
    let Kd (s : ℝ) := covD act (B r) i (fun z => ∫ y, p s y r z (f s y)) x
    IntegrableOn Kd (Ioo a r) ∧
      covD act (B r) i (fun z => ∫ s in Ioo a r, ∫ y, p s y r z (f s y)) x =
        (∫ s in Ioo a r, Kd s) ∧
      ‖covD act (B r) i (fun z => ∫ s in Ioo a r, ∫ y, p s y r z (f s y)) x‖ ≤
        8 * K * U * (r ^ (w / 2) * M ^ (-(1 - w))) := by
  intro f
  let c (s : ℝ) := χ (M ^ 2 * (t - s))
  let d (s : ℝ) := (r - s) ^ (-(1 / 2 : ℝ)) * c s
  have hc : Continuous c := hχ.1.continuous.comp (by fun_prop)
  have hfc : ContinuousOn (fun z : ℝ × Torus2 => f z.1 z.2) (Ioo a r ×ˢ univ) :=
    (hc.comp continuous_fst).continuousOn.smul hF
  obtain ⟨hdi, hd⟩ := weighted_cutoff_gradient_integral hχ hM (ha.trans_lt har) hw hw₁ t
  have hsub : Ioo a r ⊆ Ioo 0 r := Ioo_subset_Ioo_left ha
  have hdi' := hdi.mono_set hsub
  have hBt := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice (f := B) hB.1 ⟨ha.trans_lt har, hr⟩).continuous
  have hpt : ∀ s ∈ Ioo a r, ∀ x,
      ‖∫ y, p s y r x (f s y)‖ ≤ U ∧
        ‖covD act (B r) i (fun z => ∫ y, p s y r z (f s y)) x‖ ≤ (K * U) * d s := by
    intro s hs y
    let g : C(Torus2, E) := ⟨f s, hfc.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨hs, mem_univ _⟩)⟩
    have hc₀ := (cutoff_norm_mem_Icc hχ (M ^ 2 * (t - s))).1
    have hc₁ := (cutoff_norm_mem_Icc hχ (M ^ 2 * (t - s))).2
    have hg : ‖g‖ ≤ c s * U := (ContinuousMap.norm_le _ (mul_nonneg hc₀ hU)).mpr fun z => by
      change ‖c s • F s z‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg hc₀]
      exact mul_le_mul_of_nonneg_left (hFU s hs z) hc₀
    refine ⟨(integrable_and_norm_integral_covHeatKernel_apply_le S act hSkew hB hp
      (hsub hs).1 hs.2 hr g y).2.trans (hg.trans (mul_le_of_le_one_left hU hc₁)), ?_⟩
    refine (PiLp.norm_apply_le (covariantGradient act (B r)
      (fun z => ∫ y, p s y r z (g y)) y) i).trans ((hgrad s hs g y).trans ?_)
    unfold d
    rw [Real.rpow_neg (sub_nonneg.mpr hs.2.le), ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hK)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq (by ring)
  obtain ⟨_, hi, heq⟩ := covD_heat_time_integral act ha hr hBt hp hfc (fun _ => U)
    (fun s => (K * U) * d s) (integrableOn_const (measure_Ioo_lt_top.ne))
    (hdi'.const_mul _) i hpt
  refine ⟨hi x, heq x, ?_⟩
  rw [heq x]
  refine (norm_integral_le_of_norm_le (hdi'.const_mul _)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => (hpt s hs x).2)).trans ?_
  rw [integral_const_mul]
  have hle : (∫ s in Ioo a r, d s) ≤ ∫ s in Ioo 0 r, d s := by
    exact setIntegral_mono_set hdi
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
        mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (cutoff_norm_mem_Icc hχ _).1)
      (Filter.Eventually.of_forall hsub)
  exact (mul_le_mul_of_nonneg_left (hle.trans hd) (mul_nonneg hK hU)).trans_eq (by ring)

private theorem norm_commutator_smooth_on_slab
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y z, act (S.bracket X Y) z = act X (act Y z) - act Y (act X z))
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {a t T M w K U N : ℝ} (ha : 0 < a) (hat : a < t) (ht : t ≤ T) (hM : 0 < M)
    (hw : 0 ≤ w) (hw₁ : w ≤ 1) (hK : 0 ≤ K) (hU : 0 ≤ U) (hN₀ : 0 ≤ N)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) {F : ℝ → Torus2 → E}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => F z.1 (torusProj z.2))
      (Icc a t ×ˢ univ)) (hFU : ∀ s ∈ Icc a t, ∀ x, ‖F s x‖ ≤ U)
    (hN : curvNorm S B (fun s x i j => s ^ (-(1 - w) / 2) • curvature S (B s) x i j)
      0 T 0 ≤ ENNReal.ofReal N)
    (hgrad : ∀ s r, a ≤ s → s < r → r ≤ t → ∀ (g : C(Torus2, E)) (x : Torus2),
      ‖covariantGradient act (B r) (fun z => ∫ y, p s y r z (g y)) x‖ ≤
        K * ‖g‖ / Real.sqrt (r - s)) (i : Fin 2) (x : Torus2) :
    let f (s : ℝ) (y : Torus2) := χ (M ^ 2 * (t - s)) • F s y
    ‖covD act (B t) i (fun z => ∫ s in Ioo a t, ∫ y, p s y t z (f s y)) x -
        (∫ s in Ioo a t, ∫ y, p s y t x (covD act (B s) i (f s) y))‖ ≤
      32 * ‖act.toContinuousBilinearMap‖ * K * U * M ^ (-(1 - w)) * N *
        Real.sqrt (t - a) := by
  intro f
  let c (s : ℝ) := χ (M ^ 2 * (t - s))
  have hsub : Icc a t ⊆ Ioc 0 T := fun _ hs => ⟨ha.trans_le hs.1, hs.2.trans ht⟩
  have hBc := hB.1.mono (prod_mono hsub Subset.rfl)
  have hc : ContDiff ℝ (⊤ : ℕ∞) c := hχ.1.comp (by fun_prop)
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2))
      (Icc a t ×ˢ univ) := (hc.comp contDiff_fst).contDiffOn.smul hF
  obtain ⟨u, hu, hu₀⟩ := exists_classical_covLap_forced_zero act hat hBc hf
  let D (j : Fin 2) (s : ℝ) := covD act (B s) j (u s)
  let Q (s : ℝ) (y : Torus2) := curvatureContraction act
    (fun j => curvature S (B s) y i j) (fun j => D j s y)
  let H (s : ℝ) := covD act (B s) i (f s)
  have hD (v : ℝ → Torus2 → E)
      (hv : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => v z.1 (torusProj z.2))
        (Icc a t ×ˢ univ)) (j : Fin 2) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
        covD act (B z.1) j (v z.1) (torusProj z.2)) (Icc a t ×ˢ univ) := by
    rw [contDiffOn_infty]
    intro k
    exact contDiffOn_covD_torusLift act hat (m := (k : ℕ∞ω))
      (hBc.of_le (by simp)) (by simpa only [Nat.cast_succ] using (contDiffOn_infty.mp hv) k.succ) j
  have hC (j : Fin 2) : ContDiffOn ℝ 0 (fun z : ℝ × (Fin 2 → ℝ) =>
      curvature S (B z.1) (torusProj z.2) i j) (Icc a t ×ˢ univ) :=
    contDiffOn_curvature_torusLift S hat (hBc.of_le (by simp)) i j
  have hQ : ContinuousOn (fun z : ℝ × Torus2 => Q z.1 z.2) (Icc a t ×ˢ univ) := by
    apply continuousOn_torus_of_lift (f := Q)
    simp only [Q, curvatureContraction, Fin.sum_univ_two]
    exact (((act.toContinuousBilinearMap.continuous.comp_continuousOn
      (hC 0).continuousOn).clm_apply (hD u hu.1 0).continuousOn).add
      ((act.toContinuousBilinearMap.continuous.comp_continuousOn
        (hC 1).continuousOn).clm_apply (hD u hu.1 1).continuousOn)).const_smul _
  have hH := continuousOn_torus_of_lift (f := H) (hD f hf i).continuousOn
  have huD : IsClassicalSolOn (fun s v y => covLap act (B s) v y + (H s y + Q s y))
      (Icc a t) (D i) := by
    refine ⟨hD u hu.1 i, fun r hr y => ?_⟩
    have hr' : r ∈ Ioo a t := by simpa only [interior_Icc] using hr
    simpa only [D, Q, H, ← add_assoc] using
      hasDerivAt_covD_forced_heat_of_isYMFlowOn S act hLie ha ht hr' hB
        (hu.1.of_le (by simp)) ((contDiff_torusLift_slice hu.1 (Ioo_subset_Icc_self hr')).of_le
          (by simp))
        ((contDiff_torusLift_slice hf (Ioo_subset_Icc_self hr')).differentiable (by simp))
        (hu.2 r hr) i y
  have huD₀ : D i a = 0 := by
    funext y
    simp [D, hu₀, covD, torusPartial]
  have hfc := continuousOn_torus_of_lift (f := f) hf.continuousOn
  have huEq (r : ℝ) (har : a < r) (hrt : r ≤ t) :
      u r = fun z => ∫ s in Ioo a r, ∫ y, p s y r z (f s y) :=
    funext (eq_heat_integral_of_classical_zero S act hSkew ha har hrt ht hB hp hu hu₀ hfc)
  obtain ⟨hXc, hX, hXint⟩ := integral_curvature_weight_le S ha hat ht hB hN₀ hN
  let X (s : ℝ) := ⨆ y : Torus2, ‖curvature S (B s) y 0 1‖
  let L := 32 * ‖act.toContinuousBilinearMap‖ * K * U * M ^ (-(1 - w))
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hM₀ : ∀ s ∈ Ioo a t, ∀ y, ‖Q s y‖ ≤ L * (s ^ (w / 2) * X s) := by
    intro s hs y
    have hsr : Ioo a s ⊆ Icc a t := fun _ hz => ⟨hz.1.le, hz.2.le.trans hs.2.le⟩
    have hDU (j : Fin 2) : ‖D j s y‖ ≤
        8 * K * U * (s ^ (w / 2) * M ^ (-(1 - w))) := by
      dsimp only [D]
      rw [huEq s hs.1 hs.2.le]
      exact (cutoff_heat_integral_gradient S act hSkew ha.le hs.1 (hs.2.le.trans ht)
        hM hw hw₁ hK hU hB hp hχ
        ((continuousOn_torus_of_lift (f := F) hF.continuousOn).mono (prod_mono hsr Subset.rfl))
        (fun r hr => hFU r (hsr hr)) (fun r hr => hgrad r s hr.1.le hr.2 hs.2.le) j y).2.2
    refine (norm_curvatureContraction_le_sup S act (B s) i y
      (Real.iSup_nonneg fun _ => norm_nonneg _) hDU (hX s (Ioo_subset_Icc_self hs) y)).trans_eq ?_
    dsimp only [L]
    ring
  have hm : IntegrableOn (fun s => L * (s ^ (w / 2) * X s)) (Ioo a t) := by
    refine IntegrableOn.mono_set ?_ Ioo_subset_Icc_self
    exact ((continuousOn_const.mul ((continuousOn_id.rpow_const
      (fun _ (hs : _ ∈ Icc a t) => Or.inl (ha.trans_le hs.1).ne')).mul
        hXc)).integrableOn_compact isCompact_Icc)
  obtain ⟨hQi, hQle⟩ := integrableOn_heat_action S act hSkew ha.le ht hB hp
    (hQ.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)) hm hM₀ x
  obtain ⟨A, _, hA⟩ := exists_bound_torusLift_slab (f := H) (hD f hf i).continuousOn
  have hHi := (integrableOn_heat_action S act hSkew ha.le ht hB hp
    (hH.mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
    (integrableOn_const (measure_Ioo_lt_top.ne))
    (fun s hs => hA s (Ioo_subset_Icc_self hs)) x).1
  have hRep := eq_heat_integral_of_classical_zero S act hSkew ha hat le_rfl ht hB hp
    huD huD₀ (hH.add hQ) x
  have hsplit : (∫ s in Ioo a t, ∫ y, p s y t x (H s y + Q s y)) =
      (∫ s in Ioo a t, ∫ y, p s y t x (H s y)) + ∫ s in Ioo a t, ∫ y, p s y t x (Q s y) := by
    rw [← integral_add hHi hQi]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hI (v : ℝ → Torus2 → E) (hv : ContinuousOn (fun z : ℝ × Torus2 => v z.1 z.2)
        (Icc a t ×ˢ univ)) : Integrable (fun y => p s y t x (v s y)) volume :=
      (integrable_and_norm_integral_covHeatKernel_apply_le S act hSkew hB hp
        (ha.trans hs.1) hs.2 ht ⟨v s, hv.comp_continuous (continuous_const.prodMk continuous_id)
          (fun _ => ⟨Ioo_subset_Icc_self hs, mem_univ _⟩)⟩ x).1
    simp only [map_add]
    exact integral_add (hI H hH) (hI Q hQ)
  rw [hsplit] at hRep
  rw [← huEq t hat le_rfl, ← show D i t x = covD act (B t) i (u t) x from rfl,
    hRep, add_sub_cancel_left]
  rw [integral_const_mul] at hQle
  exact hQle.trans ((mul_le_mul_of_nonneg_left hXint hL).trans_eq (by dsimp [L]; ring))

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem continuousOn_parabolic_value (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} {G : ℝ → Torus2 → E}
    (hG : IsParabolicC10On act B T G) :
    ContinuousOn (fun z : ℝ × Torus2 => G z.1 z.2) (Ioc 0 T ×ˢ univ) :=
  (hG [] (by decide)).1

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem continuousOn_parabolic_covD (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} {G : ℝ → Torus2 → E}
    (hG : IsParabolicC10On act B T G) (i : Fin 2) :
    ContinuousOn (fun z : ℝ × Torus2 => covD act (B z.1) i (G z.1) z.2) (Ioc 0 T ×ˢ univ) :=
  (hG [some i] (by simp [parabolicOrder])).1

private theorem exists_firstJet_of_parabolic
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {a t T : ℝ} (ha : 0 < a) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {G : ℝ → Torus2 → E} (hG : IsParabolicC10On act B T G) :
    ∃ J : C(Icc a t, torusC1Submodule E), ∀ s x, (J s).1.1 x = G s x := by
  let I := Icc a t
  have hsub : I ⊆ Ioc 0 T := fun _ hs => ⟨ha.trans_le hs.1, hs.2.trans ht⟩
  have hMap : MapsTo (fun q : I × Torus2 => ((q.1 : ℝ), q.2)) univ (Ioc 0 T ×ˢ univ) :=
    fun q _ => ⟨hsub q.1.property, mem_univ _⟩
  have hG₀ : Continuous (fun q : I × Torus2 => G q.1 q.2) :=
    (continuousOn_parabolic_value act hG).comp_continuous
      (continuous_subtype_val.prodMap continuous_id) (fun q => hMap (mem_univ q))
  have hBc : Continuous (fun q : I × Torus2 => B q.1 q.2) :=
    continuous_torusLift_slab (f := B) (hB.1.continuousOn.mono (prod_mono hsub Subset.rfl))
  let L (j : Fin 2) (s : I) (x : Torus2) : ℝ →L[ℝ] E :=
    ContinuousLinearMap.toSpanSingleton ℝ (torusPartial j (G s) x)
  let P : (Fin 2 → ℝ) →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1)
  let L' (s : I) (x : Torus2) := ((L 0 s x).coprod (L 1 s x)).comp P
  have hL (j : Fin 2) : Continuous (fun q : I × Torus2 => L j q.1 q.2) := by
    have hcov := (continuousOn_parabolic_covD act hG j).comp_continuous
      (continuous_subtype_val.prodMap continuous_id) (fun q => hMap (mem_univ q))
    have hact := (act.toContinuousBilinearMap.continuous.comp
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).continuous.comp hBc)).clm_apply hG₀
    apply ((ContinuousLinearMap.smulRightL ℝ ℝ E) 1).continuous.comp
    exact (hcov.sub hact).congr fun q => by
      change covD act (B q.1) j (G q.1) q.2 -
        act.toContinuousBilinearMap (B q.1 q.2 j) (G q.1 q.2) = _
      rw [LinearMap.toContinuousBilinearMap_apply, covD, add_sub_cancel_right]
  have hL' : Continuous (fun q : I × Torus2 => L' q.1 q.2) := by
    simp only [L', ← ContinuousLinearMap.comp_fst_add_comp_snd]
    exact (((hL 0).clm_comp continuous_const).add ((hL 1).clm_comp continuous_const)).clm_comp
      continuous_const
  let v := (⟨_, hG₀⟩ : C(I × Torus2, E)).curry
  let d := (⟨_, hL'⟩ : C(I × Torus2, (Fin 2 → ℝ) →L[ℝ] E)).curry
  have hGraph (s : I) : (v s, d s) ∈ torusC1Submodule E := by
    intro ξ
    let A (z : ℝ × ℝ) (j : Fin 2) := if j = 0 then z.1 else z.2
    let u (z : ℝ × ℝ) := G s (torusProj (A z))
    have hder (z : ℝ × ℝ) (j : Fin 2) :
        HasDerivAt (fun r : ℝ => G s
          (torusProj (A z) + Pi.single j ((r - A z j : ℝ) : AddCircle (2 * Real.pi))))
          (torusPartial j (G s) (torusProj (A z))) (A z j) := by
      have h := ((hG [] (by decide)).2.2 (by decide) s (hsub s.property)
        (torusProj (A z)) j).hasDerivAt
      have ht : HasDerivAt (fun r : ℝ => r - A z j) 1 (A z j) := (hasDerivAt_id _).sub_const _
      simpa only [torusPartial, spaceTimeDerivativeWord, one_smul, Function.comp_def] using
        h.scomp_of_eq (A z j) ht (sub_self (A z j)).symm
    have h₀ (z : ℝ × ℝ) : HasFDerivAt (fun r => u (r, z.2))
        (L 0 s (torusProj (A z))) z.1 := by
      have h := (hder z 0).hasFDerivAt
      change HasFDerivAt _ (L 0 s (torusProj (A z))) z.1 at h
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun r => by
        apply congrArg (G s)
        ext j
        fin_cases j <;> simp [A, torusProj])
    have h₁ (z : ℝ × ℝ) : HasFDerivAt (fun r => u (z.1, r))
        (L 1 s (torusProj (A z))) z.2 := by
      have h := (hder z 1).hasFDerivAt
      change HasFDerivAt _ (L 1 s (torusProj (A z))) z.2 at h
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun r => by
        apply congrArg (G s)
        ext j
        fin_cases j <;> simp [A, torusProj])
    have hA : Continuous A := continuous_pi fun j => by
      by_cases hj : j = 0 <;> simp [A, hj, continuous_fst, continuous_snd]
    have hLD (j : Fin 2) : Continuous (fun z : ℝ × ℝ => L j s (torusProj (A z))) :=
      (hL j).comp (continuous_const.prodMk (torusProj_isOpenQuotientMap.continuous.comp hA))
    have hU := (hasStrictFDerivAt_uncurry_coprod (f := Function.curry u)
      (f₁ := fun r q => L 0 s (torusProj (A (r, q))))
      (f₂ := fun r q => L 1 s (torusProj (A (r, q))))
      (Eventually.of_forall h₀) (Eventually.of_forall h₁)
      ((hLD 0).continuousAt (x := P ξ)) (hLD 1).continuousAt).hasFDerivAt
    have hPA (η : Fin 2 → ℝ) : A (P η) = η := by
      ext j
      fin_cases j <;> rfl
    change HasFDerivAt (G s ∘ torusProj) (L' s (torusProj ξ)) ξ
    have h' : HasFDerivAt (u ∘ P) (((L 0 s (torusProj (A (P ξ)))).coprod
        (L 1 s (torusProj (A (P ξ))))).comp P) ξ := hU.comp ξ P.hasFDerivAt
    simpa only [L', Function.comp_def, u, hPA] using h'
  exact ⟨⟨fun s => ⟨(v s, d s), hGraph s⟩, (v.continuous.prodMk d.continuous).subtype_mk _⟩,
    fun _ _ => rfl⟩

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem covD_sub_of_differentiable_lift (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔤) {f g : Torus2 → E}
    (hf : Differentiable ℝ (f ∘ torusProj)) (hg : Differentiable ℝ (g ∘ torusProj))
    (i : Fin 2) (x : Torus2) :
    covD act A i (f - g) x = covD act A i f x - covD act A i g x := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have h : HasFDerivAt ((f - g) ∘ torusProj) _ ξ := (hf ξ).hasFDerivAt.sub (hg ξ).hasFDerivAt
  simp only [covD, Pi.sub_apply, map_sub]
  rw [torusPartial_torusProj h.differentiableAt, torusPartial_torusProj (hf ξ),
    torusPartial_torusProj (hg ξ), h.fderiv]
  simp only [sub_apply]
  abel

private theorem norm_diff_heat_and_gradient
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {s t T K R : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (hK : 0 ≤ K) (hR : 0 ≤ R)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    (hgrad : ∀ (g : C(Torus2, E)) (x : Torus2),
      ‖covariantGradient act (B t) (fun z => ∫ y, p s y t z (g y)) x‖ ≤
        K * ‖g‖ / Real.sqrt (t - s)) (g f : C(Torus2, E)) (hgf : ∀ x, ‖g x - f x‖ ≤ R)
    (i : Fin 2) (x : Torus2) :
    let P (u : C(Torus2, E)) (x : Torus2) := ∫ y, p s y t x (u y)
    ‖P g x - P f x‖ ≤ R ∧
      ‖covD act (B t) i (P g) x - covD act (B t) i (P f) x‖ ≤
        K * R / Real.sqrt (t - s) := by
  intro P
  have hInt (u : C(Torus2, E)) := integrable_and_norm_integral_covHeatKernel_apply_le
    S act hSkew hB hp hs hst ht u
  have hSub : P g - P f = P (g - f) := by
    funext y
    dsimp only [P, Pi.sub_apply, ContinuousMap.sub_apply]
    simp only [map_sub]
    exact (integral_sub (hInt g y).1 (hInt f y).1).symm
  have hBound : ‖g - f‖ ≤ R := (ContinuousMap.norm_le _ hR).mpr hgf
  constructor
  · change ‖(P g - P f) x‖ ≤ R
    rw [hSub]
    exact (hInt (g - f) x).2.trans hBound
  have hdiff (u : C(Torus2, E)) : Differentiable ℝ (P u ∘ torusProj) :=
    differentiable_heat_integral (contDiff_heat_spatial hp hs hst ht) u
  rw [← covD_sub_of_differentiable_lift act (B t) (hdiff g) (hdiff f), hSub]
  exact (PiLp.norm_apply_le (covariantGradient act (B t) (P (g - f)) x) i).trans
    ((hgrad (g - f) x).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hBound hK) (Real.sqrt_nonneg _)))

private theorem norm_commutator_on_positive_slab
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y z, act (S.bracket X Y) z = act X (act Y z) - act Y (act X z))
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {a t T M w K U N : ℝ} (ha : 0 < a) (hat : a < t) (ht : t ≤ T) (hM : 0 < M)
    (hw : 0 ≤ w) (hw₁ : w ≤ 1) (hK : 0 ≤ K) (hU : 0 ≤ U) (hN₀ : 0 ≤ N)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) {G : ℝ → Torus2 → E}
    (hG : IsParabolicC10On act B T G) (hGU : ∀ s ∈ Icc a t, ∀ x, ‖G s x‖ ≤ U)
    (hN : curvNorm S B (fun s x i j => s ^ (-(1 - w) / 2) • curvature S (B s) x i j)
      0 T 0 ≤ ENNReal.ofReal N)
    (hgrad : ∀ s r, a ≤ s → s < r → r ≤ t → ∀ (g : C(Torus2, E)) (x : Torus2),
      ‖covariantGradient act (B r) (fun z => ∫ y, p s y r z (g y)) x‖ ≤
        K * ‖g‖ / Real.sqrt (r - s)) (i : Fin 2) (x : Torus2) :
    let c (s : ℝ) := χ (M ^ 2 * (t - s))
    ‖covD act (B t) i (fun z => ∫ s in Ioo a t, ∫ y, p s y t z (c s • G s y)) x -
        (∫ s in Ioo a t, ∫ y, p s y t x (c s • covD act (B s) i (G s) y))‖ ≤
      32 * ‖act.toContinuousBilinearMap‖ * K * U * M ^ (-(1 - w)) * N *
        Real.sqrt (t - a) := by
  intro c
  obtain ⟨J, hJ⟩ := exists_firstJet_of_parabolic S act ha ht hB hG
  let ε (k : ℕ) := (1 : ℝ) / (k + 1)
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hε₁ (k : ℕ) : ε k ≤ 1 := (div_le_one (by positivity)).2 (by
    linarith [Nat.cast_nonneg (α := ℝ) k])
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose Jk hJk hsmooth using fun k => exists_jointSmooth_torusFirstJet_approx_on_slab hat J (hε k)
  let F (k : ℕ) (s : ℝ) (y : Torus2) := (Jk k s).1.1 y
  have hsub : Icc a t ⊆ Ioc 0 T := fun _ hs => ⟨ha.trans_le hs.1, hs.2.trans ht⟩
  have hc : Continuous c := hχ.1.continuous.comp (by fun_prop)
  have hG₀ := (continuousOn_parabolic_value act hG).mono (prod_mono hsub Subset.rfl)
  have hG₁ := (continuousOn_parabolic_covD act hG i).mono (prod_mono hsub Subset.rfl)
  have hF₀ (k : ℕ) := continuousOn_torus_of_lift (f := F k) (hJk k).continuous.continuousOn
    (I := Icc a t)
  have hB' := hB.1.mono (prod_mono hsub Subset.rfl)
  have hF₁ (k : ℕ) : ContinuousOn
      (fun z : ℝ × Torus2 => covD act (B z.1) i (F k z.1) z.2) (Icc a t ×ˢ univ) :=
    continuousOn_torus_of_lift (f := fun s => covD act (B s) i (F k s))
      (contDiffOn_covD_torusLift act hat (m := 0) (hB'.of_le (by simp))
        ((hJk k).of_le (by simp)).contDiffOn i).continuousOn
  have hClose₀ (k : ℕ) (s : Icc a t) (y : Torus2) : ‖F k s y - G s y‖ ≤ ε k := by
    rw [← hJ s y]
    exact ((ContinuousMap.norm_coe_le_norm (Jk k s - J s).1.1 y).trans
      (le_max_left _ _)).trans (hsmooth k s).le
  obtain ⟨R, hR, hRB⟩ := exists_bound_torusLift_slab hB'.continuousOn
  let L := 1 + ‖act.toContinuousBilinearMap‖ * R
  have hClose₁ (k : ℕ) (s : Icc a t) (y : Torus2) :
      ‖covD act (B s) i (F k s) y - covD act (B s) i (G s) y‖ ≤ L * ε k := by
    have hVal : G s.val = (J s).1.1 := funext fun y => (hJ s y).symm
    rw [hVal, ← covD_sub_of_differentiable_lift act (B s)
      ((contDiff_torusC1Value (Jk k s)).differentiable (by simp))
      ((contDiff_torusC1Value (J s)).differentiable (by simp))]
    change ‖covD act (B s) i (Jk k s - J s).1.1 y‖ ≤ _
    rw [covD, torusPartial_eq_torusC1Submodule_snd, ← LinearMap.toContinuousBilinearMap_apply]
    refine (norm_add_le _ _).trans ?_
    have hD := ((Jk k s - J s).1.2 y).le_opNorm (Pi.single i 1)
    have hD₀ : ‖(Pi.single i (1 : ℝ) : Fin 2 → ℝ)‖ = 1 := by rw [Pi.norm_single, norm_one]
    rw [hD₀, mul_one] at hD
    have hPos : 0 ≤ ‖act.toContinuousBilinearMap‖ * R := by positivity
    have hValε : ‖(Jk k s - J s).1.1 y‖ ≤ ε k := by
      change ‖F k s y - (J s).1.1 y‖ ≤ _
      rw [hJ s y]
      exact hClose₀ k s y
    refine (add_le_add ((hD.trans ((ContinuousMap.norm_coe_le_norm _ y).trans
      (le_max_right _ _))).trans (hsmooth k s).le)
      ((act.toContinuousBilinearMap.le_opNorm₂ _ _).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le (B s y) i).trans
          (hRB s s.property y)) (ContinuousLinearMap.opNorm_nonneg _))
          hValε (norm_nonneg _) hPos))).trans_eq (by dsimp only [L]; ring)
  have hFU (k : ℕ) (s : ℝ) (hs : s ∈ Icc a t) (y : Torus2) : ‖F k s y‖ ≤ U + ε k := by
    calc
      _ ≤ ‖F k s y - G s y‖ + ‖G s y‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := by linarith [hClose₀ k ⟨s, hs⟩ y, hGU s hs y]
  let f₀ (s : ℝ) (y : Torus2) := c s • G s y
  let f₁ (s : ℝ) (y : Torus2) := c s • covD act (B s) i (G s) y
  let f₀k (k : ℕ) (s : ℝ) (y : Torus2) := c s • F k s y
  let f₁k (k : ℕ) (s : ℝ) (y : Torus2) := c s • covD act (B s) i (F k s) y
  let H (f : ℝ → Torus2 → E) (s : ℝ) (y : Torus2) := ∫ z, p s z t y (f s z)
  have hCont (f : ℝ → Torus2 → E) (hf : ContinuousOn (fun q : ℝ × Torus2 => f q.1 q.2)
      (Icc a t ×ˢ univ)) (s : ℝ) (hs : s ∈ Ioo a t) : Continuous (f s) :=
    hf.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨Ioo_subset_Icc_self hs, mem_univ _⟩)
  have hCut (f : ℝ → Torus2 → E) (hf : ContinuousOn (fun q : ℝ × Torus2 => f q.1 q.2)
      (Icc a t ×ˢ univ)) :
      ContinuousOn (fun q : ℝ × Torus2 => c q.1 • f q.1 q.2) (Icc a t ×ˢ univ) :=
    (hc.comp continuous_fst).continuousOn.smul hf
  have hRow₀ (k : ℕ) (s : ℝ) (hs : s ∈ Ioo a t) :
      ‖covD act (B t) i (H (f₀k k) s) x - covD act (B t) i (H f₀ s) x‖ ≤
        K * ε k / Real.sqrt (t - s) := by
    have hf := hCont (f₀k k) (hCut _ (hF₀ k)) s hs
    have hg := hCont f₀ (hCut _ hG₀) s hs
    have hgε (y : Torus2) : ‖f₀k k s y - f₀ s y‖ ≤ ε k := by
      change ‖c s • F k s y - c s • G s y‖ ≤ _
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (cutoff_norm_mem_Icc hχ _).1]
      exact (mul_le_mul_of_nonneg_right (cutoff_norm_mem_Icc hχ _).2 (norm_nonneg _)).trans
        (by simpa only [one_mul] using hClose₀ k ⟨s, Ioo_subset_Icc_self hs⟩ y)
    exact (norm_diff_heat_and_gradient S act hSkew (ha.trans hs.1) hs.2 ht hK (hε k).le hB hp
      (hgrad s t hs.1.le hs.2 le_rfl) ⟨_, hf⟩ ⟨_, hg⟩ hgε i x).2
  have hRow₁ (k : ℕ) (s : ℝ) (hs : s ∈ Ioo a t) :
      ‖H (f₁k k) s x - H f₁ s x‖ ≤ L * ε k := by
    have hf := hCont (f₁k k) (hCut (fun s => covD act (B s) i (F k s)) (hF₁ k)) s hs
    have hg := hCont f₁ (hCut (fun s => covD act (B s) i (G s)) hG₁) s hs
    have hgε (y : Torus2) : ‖f₁k k s y - f₁ s y‖ ≤ L * ε k := by
      change ‖c s • covD act (B s) i (F k s) y - c s • covD act (B s) i (G s) y‖ ≤ _
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (cutoff_norm_mem_Icc hχ _).1]
      exact (mul_le_mul_of_nonneg_right (cutoff_norm_mem_Icc hχ _).2 (norm_nonneg _)).trans
        (by simpa only [one_mul] using hClose₁ k ⟨s, Ioo_subset_Icc_self hs⟩ y)
    exact (norm_diff_heat_and_gradient S act hSkew (ha.trans hs.1) hs.2 ht hK (by positivity) hB hp
      (hgrad s t hs.1.le hs.2 le_rfl) ⟨_, hf⟩ ⟨_, hg⟩ hgε i x).1
  have hV (f : ℝ → Torus2 → E) (hf : ContinuousOn (fun q : ℝ × Torus2 => f q.1 q.2)
      (Icc a t ×ˢ univ)) :
      IntegrableOn (fun s => H f s x) (Ioo a t) := by
    obtain ⟨R, hR⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hf
    exact (integrableOn_heat_action S act hSkew ha.le ht hB hp
      (hf.mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
      (integrableOn_const (measure_Ioo_lt_top.ne))
      (fun s hs y => hR (s, y) ⟨Ioo_subset_Icc_self hs, mem_univ _⟩) x).1
  have hgrad' : ∀ s ∈ Ioo a t, ∀ (g : C(Torus2, E)) (x : Torus2),
      ‖covariantGradient act (B t) (fun z => ∫ y, p s y t z (g y)) x‖ ≤
        K * ‖g‖ / Real.sqrt (t - s) := fun s hs => hgrad s t hs.1.le hs.2 le_rfl
  have hDg := cutoff_heat_integral_gradient S act hSkew (t := t) ha.le hat ht hM hw hw₁ hK hU
    hB hp hχ (hG₀.mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
    (fun s hs => hGU s (Ioo_subset_Icc_self hs)) hgrad' i x
  have hDf (k : ℕ) := cutoff_heat_integral_gradient S act hSkew (t := t) ha.le hat ht hM hw hw₁
    hK (add_nonneg hU (hε k).le) hB hp hχ ((hF₀ k).mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
    (fun s hs => hFU k s (Ioo_subset_Icc_self hs)) hgrad' i x
  let μ : Measure ℝ := volume.restrict (Ioo a t)
  let D (f : ℝ → Torus2 → E) (s : ℝ) := covD act (B t) i (H f s) x
  have hInv : IntegrableOn (fun s => (Real.sqrt (t - s))⁻¹) (Ioo a t) := by
    have h₀ : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) volume 0 (t - a) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h : IntervalIntegrable (fun s : ℝ => (t - s) ^ (-(1 / 2 : ℝ))) volume a t := by
      simpa only [sub_sub_cancel, sub_zero] using (h₀.comp_sub_left t).symm
    have h' := h.1.mono_set Ioo_subset_Ioc_self
    refine h'.congr_fun (fun s hs => ?_) measurableSet_Ioo
    change (t - s) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (t - s))⁻¹
    rw [Real.rpow_neg (sub_nonneg.mpr hs.2.le), ← Real.sqrt_eq_rpow]
  have hlim₀ : Tendsto (fun k => ∫ s, D (f₀k k) s ∂μ) atTop (𝓝 (∫ s, D f₀ s ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s => ‖D f₀ s‖ + K * (Real.sqrt (t - s))⁻¹)
      (Eventually.of_forall fun k => (hDf k).1.aestronglyMeasurable) ?_
      (Integrable.add (hDg.1.norm) (hInv.const_mul K)) ?_
    · exact Eventually.of_forall fun k =>
        ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => by
          refine ((norm_le_norm_sub_add (D (f₀k k) s) (D f₀ s)).trans
            (add_le_add_left ?_ _)).trans_eq (add_comm _ _)
          rw [← div_eq_mul_inv]
          exact (hRow₀ k s hs).trans (div_le_div_of_nonneg_right
            (by simpa using mul_le_mul_of_nonneg_left (hε₁ k) hK) (Real.sqrt_nonneg _))
    · exact ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => by
        rw [tendsto_iff_dist_tendsto_zero]
        exact squeeze_zero (fun _ => dist_nonneg) (fun k => by
          simpa only [dist_eq_norm, D] using hRow₀ k s hs)
          (by simpa using (hεlim.const_mul K).div_const (Real.sqrt (t - s)))
  have hlim₁ : Tendsto (fun k => ∫ s, H (f₁k k) s x ∂μ) atTop (𝓝 (∫ s, H f₁ s x ∂μ)) := by
    have hi := hV f₁ (hCut (fun s => covD act (B s) i (G s)) hG₁)
    have hik (k : ℕ) := hV (f₁k k) (hCut (fun s => covD act (B s) i (F k s)) (hF₁ k))
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s => ‖H f₁ s x‖ + L)
      (Eventually.of_forall fun k => (hik k).aestronglyMeasurable) ?_
      (Integrable.add hi.norm (integrableOn_const (measure_Ioo_lt_top.ne))) ?_
    · exact Eventually.of_forall fun k => ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
        ((norm_le_norm_sub_add (H (f₁k k) s x) (H f₁ s x)).trans
          (add_le_add_left ((hRow₁ k s hs).trans
          (by simpa using mul_le_mul_of_nonneg_left (hε₁ k) (by positivity : 0 ≤ L))) _)).trans_eq
          (add_comm _ _)
    · exact ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => by
        rw [tendsto_iff_dist_tendsto_zero]
        exact squeeze_zero (fun _ => dist_nonneg)
          (fun k => by simpa only [dist_eq_norm] using hRow₁ k s hs)
          (by simpa using hεlim.const_mul L)
  rw [hDg.2.1]
  have hscale : Tendsto (fun k => 32 * ‖act.toContinuousBilinearMap‖ * K * (U + ε k) *
      M ^ (-(1 - w)) * N * Real.sqrt (t - a)) atTop (𝓝
        (32 * ‖act.toContinuousBilinearMap‖ * K * U * M ^ (-(1 - w)) * N *
          Real.sqrt (t - a))) := by
    have h := (hεlim.const_add U).const_mul (32 * ‖act.toContinuousBilinearMap‖ * K)
    simpa only [add_zero] using ((h.mul_const _).mul_const _).mul_const _
  apply le_of_tendsto_of_tendsto (hlim₀.sub hlim₁).norm hscale
  refine Eventually.of_forall fun k => ?_
  have h := norm_commutator_smooth_on_slab S act hLie hSkew ha hat ht hM hw hw₁ hK
    (add_nonneg hU (hε k).le) hN₀ hB hp hχ (hJk k).contDiffOn (hFU k) hN hgrad i x
  dsimp only at h
  rw [(hDf k).2.1] at h
  refine le_trans (Eq.le ?_) h
  apply congrArg (fun v => ‖(∫ s, D (f₀k k) s ∂μ) - v‖)
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
  apply integral_congr_ae
  refine Eventually.of_forall fun y => congrArg (p s y t x) ?_
  change c s • covD act (B s) i (F k s) y = covD act (B s) i (fun y => c s • F k s y) y
  rw [covD_smul_of_contDiff act _ contDiff_const (contDiff_torusC1Value (Jk k s)),
    show torusPartial i (fun _ => c s) y = 0 by simp [torusPartial], zero_smul, zero_add]

private theorem dyadicDuhamel_eq_iterated_integral
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {t T M U : ℝ} (ht : t ≤ T) (hM : 0 < M) (hU : 0 ≤ U)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) {G : ℝ → Torus2 → E}
    (hG : ContinuousOn (fun z : ℝ × Torus2 => G z.1 z.2) (Ioo 0 t ×ˢ univ))
    (hGU : ∀ s ∈ Ioo 0 t, ∀ x, ‖G s x‖ ≤ U) (x : Torus2) :
    dyadicDuhamel p χ M G t x =
      ∫ s in Ioo 0 t, ∫ y, p s y t x (χ (M ^ 2 * (t - s)) • G s y) := by
  let c (s : ℝ) := χ (M ^ 2 * (t - s))
  let f (z : ℝ × Torus2) := p z.1 z.2 t x (c z.1 • G z.1 z.2)
  let μ : Measure ℝ := volume.restrict (Ioo 0 t)
  let δ := 1 / (16 * M ^ 2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hc : Continuous c := hχ.1.continuous.comp (by fun_prop)
  let k (s : ℝ) (y : Torus2) := torusHeatKernel s (x - y)
  have hk : ContinuousOn (fun z : ℝ × Torus2 => k z.1 z.2) (Icc δ t ×ˢ univ) := by
    have hflat : ContinuousOn (fun z : ℝ × Torus2 => torusHeatKernel z.1 z.2)
        (Icc δ t ×ˢ univ) :=
      continuousOn_torus_of_lift (f := torusHeatKernel)
        (contDiffOn_torusHeatKernel_lift.continuousOn.mono
          (prod_mono (fun _ (hz : _ ∈ Icc δ t) => hδ.trans_le hz.1) Subset.rfl))
    exact hflat.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd)).continuousOn
      (fun _ hz => ⟨hz.1, mem_univ _⟩)
  obtain ⟨A, hA⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hk
  have hfc := (continuousOn_heat_source ht hp x).clm_apply
    ((hc.comp continuous_fst).continuousOn.smul hG)
  have hfi : Integrable f (μ.prod (volume : Measure Torus2)) := by
    rw [show μ = volume.restrict (Ioo 0 t) from rfl, Measure.restrict_prod_eq_prod_univ]
    refine Integrable.mono' (g := fun _ => max 0 A * U)
      (integrableOn_const ?_)
      (hfc.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)) ?_
    · rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_Ioo_lt_top.ne (measure_lt_top _ _).ne
    · refine ae_restrict_of_forall_mem (measurableSet_Ioo.prod MeasurableSet.univ) fun z hz => ?_
      by_cases hcz : c z.1 = 0
      · simp [f, hcz, mul_nonneg (le_max_left _ _) hU]
      have hd : t - z.1 ∈ Icc δ t := by
        have h := (hχ.2.2.1 hcz).1
        refine ⟨(div_le_iff₀ (by positivity : 0 < 16 * M ^ 2)).2 ?_, by linarith [hz.1.1]⟩
        nlinarith
      have hB₁ (s : ℝ) (hs : s ∈ Ioo z.1 t) : ContDiff ℝ 1 (B s ∘ torusProj) :=
        (contDiff_torusLift_slice hB.1 ⟨hz.1.1.trans hs.1, hs.2.le.trans ht⟩).of_le (by simp)
      have hKernel : ‖p z.1 z.2 t x‖ ≤ max 0 A :=
        (norm_isCovHeatKernel_le_torusHeatKernel_of_skew act hSkew hp hz.1.1 hz.1.2 ht hB₁ z.2 x)
          |>.trans ((le_abs_self _).trans ((hA (t - z.1, z.2) ⟨hd, mem_univ _⟩).trans
            (le_max_right _ _)))
      refine ((p z.1 z.2 t x).le_opNorm _).trans (mul_le_mul hKernel ?_ (norm_nonneg _)
        (le_max_left _ _))
      rw [norm_smul, Real.norm_of_nonneg (cutoff_norm_mem_Icc hχ _).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (cutoff_norm_mem_Icc hχ _).2).trans
        (hGU z.1 hz.1 z.2)
  unfold dyadicDuhamel
  simp only [dyadicKernel, dyadicCutoffN, smul_apply, ← map_smul]
  change (∫ z in Ioo 0 t ×ˢ univ, f z) = _
  rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
  exact integral_prod f hfi

/-- Internal (`kernel:lem-commutator-derivative`, L8793–8841): the scalar form of the derivative
commutator of a dyadic Duhamel block on the positive slab, with `w = roughDataWeightOf ϰ`:
`sup |∇_{B,i} Duh(G) − Duh(∇_{B,i} G)| ≲ Λ T^{−(1−w)/2} (2^j)^{−(2−w)} sup |G|`.

The scalar Duhamel bounds carry no Grönwall factor, so `0 ≤ C₀` suffices. The parabolic `C¹⁰`
and boundedness premises are regularity side conditions.

Route: freeze the output time in the source cutoff (L8800–8812) and apply the forced heat–gradient
commutator `hasDerivAt_covD_forced_heat_of_isYMFlowOn` on positive slabs. The Yang–Mills equation
gives a curvature-times-gradient source. Bound the first gradient of the scalar kernel with an
integrable majorant at lag zero, then use the weighted window bounds of
`LocalTheory.WeightedSchauder` for the `t^{w/2} M^{−1+w}` factor, and Cauchy–Schwarz on the
shortened support with the weighted curvature norm in `lossFactor` for `T^{−(1−w)/2} M^{−1}`.
Send the start to zero by absolute convergence of both truncated streams. -/
theorem exists_weighted_dyadicDuhamel_covD_commutator_le (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y z, act (S.bracket X Y) z = act X (act Y z) - act Y (act X z))
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) (χ : ℝ → ℝ)
    (hχ : χ ∈ dyadicCutoffClass) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {C₀ ϰ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
        {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} {G : ℝ → Torus2 → E} {j : ℕ}
        (i : Fin 2),
        0 ≤ C₀ → 0 ≤ roughDataWeightOf ϰ → roughDataWeightOf ϰ ≤ 1 →
        0 < T → T ≤ 1 / 128 → IsYMFlowOn S (Ioc 0 T) B → IsCovHeatKernel act T B p →
        lossFactor S C₀ ϰ T B < ⊤ → lowDyadicScale T ≤ (2 : ℝ) ^ j →
        IsParabolicC10On act B T G →
        (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ‖G t x‖ₑ) < ⊤ →
        (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ‖covD act (B t) i (G t) x‖ₑ) < ⊤ →
        (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
          ‖covD act (B t) i (dyadicDuhamel p χ ((2 : ℝ) ^ j) G t) x -
            dyadicDuhamel p χ ((2 : ℝ) ^ j) (fun s => covD act (B s) i (G s)) t x‖ₑ) ≤
          ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
            ENNReal.ofReal (T ^ (-(1 - roughDataWeightOf ϰ) / 2)) *
            ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-(2 - roughDataWeightOf ϰ))) *
            (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ‖G t x‖ₑ) := by
  obtain ⟨C₁, hC₁, hgrad⟩ :=
    exists_norm_covariantGradient_integral_covHeatKernel_le (n := n) (𝔤 := 𝔤) (E := E) (V := V)
  let A := ‖act.toContinuousBilinearMap‖
  let C := 128 * (1 + A) * C₁ * (1 + 2 * A)
  refine ⟨C, by dsimp only [C, A]; positivity, ?_⟩
  intro C₀ ϰ T B p G j i hC₀ hw hw₁ hT hT₁ hB hp hΛ _ hG hU hV
  let M : ℝ := (2 : ℝ) ^ j
  let w := roughDataWeightOf ϰ
  let e : ℝ := -(1 - w) / 2
  let F := fun s => curvature S (B s)
  let W := fun s x k l => s ^ e • F s x k l
  let P := 1 + curvNorm S B F 0 T 100 + ENNReal.ofReal (T ^ (-e)) * curvNorm S B W 0 T 1
  let U₀ := ⨆ s ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ‖G s x‖ₑ
  let V₀ := ⨆ s ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ‖covD act (B s) i (G s) x‖ₑ
  let U := U₀.toReal
  let N := P.toReal * T ^ e
  let K := C₁ * (1 + 2 * A) * P.toReal
  have hM : 0 < M := by dsimp only [M]; positivity
  have hP₁ : 1 ≤ P := le_self_add.trans le_self_add
  have hPΛ : P ^ (100 : ℕ) ≤ lossFactor S C₀ ϰ T B := by
    have he : -e = (1 - roughDataWeightOf ϰ) / 2 := by dsimp [e, w]; ring
    unfold lossFactor
    rw [← he]
    change P ^ (100 : ℕ) ≤ gronwallFactor C₀ F 0 T * P ^ (100 : ℕ)
    simpa using (mul_le_mul_of_nonneg_right (one_le_gronwallFactor hC₀ F 0 T)
      (zero_le : (0 : ℝ≥0∞) ≤ P ^ (100 : ℕ)))
  have hP : P ≠ ⊤ := ((le_self_pow₀ hP₁ (by decide : 100 ≠ (0 : ℕ))).trans_lt
    (hPΛ.trans_lt hΛ)).ne
  have hP₂ : P ^ (2 : ℕ) ≤ lossFactor S C₀ ϰ T B :=
    (pow_le_pow_right' hP₁ (by norm_num : 2 ≤ (100 : ℕ))).trans hPΛ
  have hSup (g : ℝ → Torus2 → E) (hg : (⨆ s ∈ Ioc 0 T, ⨆ x : Torus2, ‖g s x‖ₑ) < ⊤)
      (s : ℝ) (hs : s ∈ Ioc 0 T) (x : Torus2) :
      ‖g s x‖ ≤ (⨆ s ∈ Ioc 0 T, ⨆ x : Torus2, ‖g s x‖ₑ).toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal hg.ne).mp
    rw [ofReal_norm (g s x)]
    exact (le_iSup (fun y : Torus2 => ‖g s y‖ₑ) x).trans
      ((le_iSup (fun _ : s ∈ Ioc 0 T => ⨆ y : Torus2, ‖g s y‖ₑ) hs).trans
        (le_iSup (fun r : ℝ => ⨆ (_ : r ∈ Ioc 0 T), ⨆ y : Torus2, ‖g r y‖ₑ) s))
  have hFU := hSup G hU
  have hFV := hSup (fun s => covD act (B s) i (G s)) hV
  have hN : curvNorm S B W 0 T 0 ≤ ENNReal.ofReal N := by
    let Z := curvNorm S B W 0 T 0
    have hZP : ENNReal.ofReal (T ^ (-e)) * Z ≤ P :=
      (mul_le_mul_of_nonneg_left (curvNorm_mono_k S B W 0 T (by decide : 0 ≤ 1))
        zero_le).trans le_add_self
    have hTe := Real.rpow_pos_of_pos hT (-e)
    have hZ : Z ≠ ⊤ := by
      intro h
      rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hTe).ne'] at hZP
      exact hP (top_unique hZP)
    have h := ENNReal.toReal_mono hP hZP
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hTe.le, mul_comm] at h
    have h' := (le_div_iff₀ hTe).mpr h
    rw [div_eq_mul_inv, ← Real.rpow_neg hT.le, neg_neg] at h'
    change Z ≤ ENNReal.ofReal N
    rw [← ENNReal.ofReal_toReal hZ]
    exact ENNReal.ofReal_le_ofReal h'
  have hK : 0 ≤ K := by dsimp only [K, A]; positivity
  have hN₀ : 0 ≤ N := mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hT.le _)
  have hgrad' (s r : ℝ) (hs : 0 < s) (hsr : s < r) (hr : r ≤ T)
      (g : C(Torus2, E)) (x : Torus2) :
      ‖covariantGradient act (B r) (fun z => ∫ y, p s y r z (g y)) x‖ ≤
        K * ‖g‖ / Real.sqrt (r - s) := by
    have hLag : r - s ≤ 1 := by linarith
    have hF₀ : curvNorm S B F 0 T 0 ≤ P := (curvNorm_mono_k S B F 0 T
      (by decide : 0 ≤ 100)).trans (le_add_self.trans le_self_add)
    have hW := (ENNReal.ofReal_le_iff_le_toReal hP).mp
      ((weightedCurvature01L2Sq_bound S B hs.le hsr.le hr).trans hF₀)
    have h₁ : 1 ≤ P.toReal := by
      simpa using ENNReal.toReal_mono hP hP₁
    apply (hgrad S act hLie hSkew hB hp hs hsr hr hLag g x).trans
    have hA : 0 ≤ A := ContinuousLinearMap.opNorm_nonneg _
    have hP' : 1 + 2 * A * Real.sqrt (weightedCurvature01L2Sq S B s r) ≤ (1 + 2 * A) * P.toReal :=
      (add_le_add h₁ (mul_le_mul_of_nonneg_left hW (mul_nonneg zero_le_two hA))).trans_eq (by ring)
    have hK' : C₁ * (1 + 2 * A * Real.sqrt (weightedCurvature01L2Sq S B s r)) ≤ K :=
      (mul_le_mul_of_nonneg_left hP' hC₁.le).trans_eq (mul_assoc _ _ _).symm
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK' (norm_nonneg g))
      (Real.sqrt_nonneg _)
  refine iSup_le fun t => iSup_le fun ht => iSup_le fun x => ?_
  have hsub : Ioo 0 t ⊆ Ioc 0 T := fun _ hs => ⟨hs.1, hs.2.le.trans ht.2⟩
  let c (s : ℝ) := χ (M ^ 2 * (t - s))
  let f₀ (s : ℝ) (y : Torus2) := c s • G s y
  let f₁ (s : ℝ) (y : Torus2) := c s • covD act (B s) i (G s) y
  let D (s : ℝ) := covD act (B t) i (fun z => ∫ y, p s y t z (f₀ s y)) x
  let H (s : ℝ) := ∫ y, p s y t x (f₁ s y)
  have hG₀ := (continuousOn_parabolic_value act hG).mono (prod_mono hsub Subset.rfl)
  have hG₁ := (continuousOn_parabolic_covD act hG i).mono (prod_mono hsub Subset.rfl)
  have hc : Continuous c := hχ.1.continuous.comp (by fun_prop)
  have hD (a : ℝ) (ha : 0 ≤ a) (hat : a < t) :=
    cutoff_heat_integral_gradient S act hSkew (t := t) ha hat ht.2 hM hw hw₁ hK
      ENNReal.toReal_nonneg hB hp hχ
      (hG₀.mono (prod_mono (Ioo_subset_Ioo_left ha) Subset.rfl))
      (fun s hs => hFU s (hsub (Ioo_subset_Ioo_left ha hs)))
      (fun s hs => hgrad' s t (ha.trans_lt hs.1) hs.2 ht.2) i x
  have hH : IntegrableOn H (Ioo 0 t) :=
    (integrableOn_heat_action S act hSkew le_rfl ht.2 hB hp (m := fun _ => V₀.toReal)
      ((hc.comp continuous_fst).continuousOn.smul hG₁)
      (integrableOn_const (measure_Ioo_lt_top.ne)) (fun s hs y => by
        dsimp only [f₁]
        rw [norm_smul, Real.norm_of_nonneg (cutoff_norm_mem_Icc hχ _).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (cutoff_norm_mem_Icc hχ _).2).trans
          (hFV s (hsub hs) y)) x).1
  rw [show dyadicDuhamel p χ M G t = (fun z => ∫ s in Ioo 0 t, ∫ y, p s y t z (f₀ s y)) from
    funext (dyadicDuhamel_eq_iterated_integral S act hSkew ht.2 hM ENNReal.toReal_nonneg hB hp hχ
      hG₀ (fun s hs => hFU s (hsub hs))),
    dyadicDuhamel_eq_iterated_integral S act hSkew ht.2 hM ENNReal.toReal_nonneg hB hp hχ
      hG₁ (fun s hs => hFV s (hsub hs)), (hD 0 le_rfl ht.1).2.1]
  let b := max 0 (t - 16 / M ^ 2)
  let a (k : ℕ) := max (t * ((1 : ℝ) / (k + 2))) b
  have ha (k : ℕ) : 0 < a k := (mul_pos ht.1 (by positivity)).trans_le
    (le_max_left (t * ((1 : ℝ) / (k + 2))) b)
  have hbt : b < t := max_lt ht.1 (sub_lt_self _ (by positivity))
  have hat (k : ℕ) : a k < t := max_lt
    (mul_lt_of_lt_one_right ht.1 ((div_lt_one (by positivity)).2
      (by linarith [Nat.cast_nonneg (α := ℝ) k]))) hbt
  have hlen (k : ℕ) : Real.sqrt (t - a k) ≤ 4 / M := by
    calc
      _ ≤ Real.sqrt (16 / M ^ 2) := Real.sqrt_le_sqrt (by
        linarith [(le_max_right 0 (t - 16 / M ^ 2)).trans (le_max_right _ _ : b ≤ a k)])
      _ = _ := by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_sq hM.le,
          ← show (4 : ℝ) ^ 2 = 16 by norm_num, Real.sqrt_sq (by norm_num)]
  have hab : Tendsto a atTop (𝓝 b) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)
    have h' := (h.const_mul t).max (tendsto_const_nhds (x := b))
    simpa [a, Nat.cast_add, add_assoc, one_add_one_eq_two, b,
      max_eq_right (le_max_left _ _)] using h'
  have hmon : Monotone fun k => Ioo (a k) t := by
    intro k l hkl
    apply Ioo_subset_Ioo_left
    exact max_le_max_right _ (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left zero_le_one (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hkl 2)) ht.1.le)
  have hUnion : (⋃ k, Ioo (a k) t) = Ioo b t := by
    ext s
    simp only [mem_iUnion, mem_Ioo]
    refine ⟨fun ⟨k, hk, hkt⟩ => ⟨(le_max_right _ _ : b ≤ a k).trans_lt hk, hkt⟩, ?_⟩
    intro hs
    obtain ⟨k, hk⟩ := (hab.eventually_lt_const hs.1).exists
    exact ⟨k, hk, hs.2⟩
  have hvanish (s : ℝ) (hs : s ∈ Ioo 0 t) (hsb : ¬ s ∈ Ioo b t) : c s = 0 := by
    by_contra hne
    have h := (hχ.2.2.1 hne).2
    have hs' : t - 16 / M ^ 2 ≤ s := by
      have hh := (le_div_iff₀ (by positivity : 0 < M ^ 2)).2
        (by simpa only [mul_comm (M ^ 2)] using h)
      linarith
    have hstrict : t - 16 / M ^ 2 < s := by
      refine lt_of_le_of_ne hs' fun eq => hne ?_
      have hzero : χ 16 = 0 := by
        by_contra hn
        have hm : Function.support χ ∈ 𝓝 (16 : ℝ) :=
          hχ.1.continuous.isOpen_support.mem_nhds hn
        obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp (mem_of_superset hm hχ.2.2.1)
        have hmem := hεsub (Metric.mem_ball.mpr (show dist (16 + ε / 2) 16 < ε by
          rw [Real.dist_eq, show 16 + ε / 2 - 16 = ε / 2 by ring, abs_of_pos (half_pos hε)]
          exact half_lt_self hε))
        linarith [hmem.2]
      have heq : M ^ 2 * (t - s) = 16 := by rw [← eq]; field_simp; ring
      change χ (M ^ 2 * (t - s)) = 0
      rwa [heq]
    exact hsb ⟨max_lt hs.1 hstrict, hs.2⟩
  have hlim (v : ℝ → E) (hv : IntegrableOn v (Ioo 0 t))
      (hv₀ : ∀ s ∈ Ioo 0 t, ¬ s ∈ Ioo b t → v s = 0) :
      Tendsto (fun k => ∫ s in Ioo (a k) t, v s) atTop (𝓝 (∫ s in Ioo 0 t, v s)) := by
    have hsub' : Ioo b t ⊆ Ioo 0 t := Ioo_subset_Ioo_left (le_max_left _ _)
    have h := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Ioo) hmon
      (hUnion.symm ▸ hv.mono_set hsub')
    rw [hUnion, ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub'
      (fun s hs => hv₀ s hs.1 hs.2)] at h
    exact h
  have hlimD := hlim D (hD 0 le_rfl ht.1).1 (fun s hs hsb => by
    simp [D, f₀, hvanish s hs hsb, covD, torusPartial])
  have hlimH := hlim H hH (fun s hs hsb => by simp [H, f₁, hvanish s hs hsb])
  have hPt : ‖(∫ s in Ioo 0 t, D s) - ∫ s in Ioo 0 t, H s‖ ≤
      128 * A * K * U * M ^ (-(2 - w)) * N := by
    apply le_of_tendsto_of_tendsto (hlimD.sub hlimH).norm tendsto_const_nhds
    refine Eventually.of_forall fun k => ?_
    have h := norm_commutator_on_positive_slab S act hLie hSkew (ha k) (hat k) ht.2 hM hw hw₁
      hK ENNReal.toReal_nonneg hN₀ hB hp hχ hG
      (fun s hs => hFU s ⟨(ha k).trans_le hs.1, hs.2.trans ht.2⟩) hN
      (fun s r hs hsr hr => hgrad' s r ((ha k).trans_le hs) hsr (hr.trans ht.2)) i x
    dsimp only at h
    rw [(hD (a k) (ha k).le (hat k)).2.1] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (hlen k) (by positivity)).trans_eq ?_)
    have hpow : M ^ (-(1 - w)) * M⁻¹ = M ^ (-(2 - w)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hM]
      congr 1
      ring
    calc
      _ = 128 * A * K * U * (M ^ (-(1 - w)) * M⁻¹) * N := by rw [div_eq_mul_inv]; ring
      _ = _ := by rw [hpow]
  have hPt' : ‖(∫ s in Ioo 0 t, D s) - ∫ s in Ioo 0 t, H s‖ ≤
      C * P.toReal ^ 2 * (T ^ e) * (M ^ (-(2 - w))) * U := by
    refine hPt.trans ?_
    calc
      _ = A * (128 * K * U * M ^ (-(2 - w)) * N) := by ring
      _ ≤ (1 + A) * (128 * K * U * M ^ (-(2 - w)) * N) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by dsimp only [C, K, N]; ring
  have h := ENNReal.ofReal_le_ofReal hPt'
  rw [ofReal_norm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hP,
    ENNReal.ofReal_toReal hU.ne] at h
  calc
    _ ≤ ENNReal.ofReal C * P ^ 2 * ENNReal.ofReal (T ^ e) *
        ENNReal.ofReal (M ^ (-(2 - w))) * U₀ := h
    _ ≤ _ := by gcongr

end DuhamelCommutator
end YangMillsGlobal
end
