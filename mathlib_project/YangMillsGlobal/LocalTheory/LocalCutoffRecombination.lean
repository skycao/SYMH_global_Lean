/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Analysis.TorusC1
public import YangMillsGlobal.LocalTheory.LocalCutoffNonlinearity
public import YangMillsGlobal.LocalTheory.SchauderKernelRows

import Mathlib.Analysis.Normed.Group.FunctionSeries
import YangMillsGlobal.Heat.CurvatureKernelBounds
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.ParametrixResidualRegularity
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.LocalTheory.LocalFixedPoint
import YangMillsGlobal.LocalTheory.LocalMapRows
import YangMillsGlobal.LocalTheory.ParacontrolledTensors
import YangMillsGlobal.LocalTheory.ProductEstimateInputs
import YangMillsGlobal.LocalTheory.SolutionNormSeries
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

/-!
# Estimates for cutoff fixed-point recombination

Extract geometric majorants for values and first derivatives from the solution block norms.
A bounded forcing at fixed cutoff gives two spatial orders of gain, and a summable raw forcing
majorant permits the exchange with the localized Duhamel integral.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

section Estimates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Internal. A finite solution norm gives a geometric bound on each admissible value or
first derivative, with the solution norm's time weight. -/
theorem cutoffBlock_word_le (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T α η : ℝ} {F : ℕ → ℝ → Torus2 → E}
    (hF : solNorm act B T α η F < ⊤) {j : ℕ} (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j)
    (w : List (Option (Fin 2))) (hw : parabolicOrder w ≤ 10)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    ‖spaceTimeDerivativeWord act B T (F j) w t x‖ ≤
      (solNorm act B T α η F).toReal * ((2 : ℝ) ^ (-α + (parabolicOrder w : ℝ))) ^ j *
        t ^ (η / 2) := by
  have hj' : solBlockNorm act B T α η ((2 : ℝ) ^ j) (F j) ≤ solNorm act B T α η F :=
    (solNorm_le_iff α η F).1 le_rfl j hj
  have hN : 0 < (2 : ℝ) ^ j := by positivity
  have hword := weightedWordSup_le_scaled_solBlockNorm act B (α := α) (η := η)
    (T := T) hN (F j) w hw
  have hle := (enorm_spaceTimeDerivativeWord_le_weightedWordSup (act := act) (B := B)
    η (F j) w ht x).trans (mul_le_mul' le_rfl (hword.trans (mul_le_mul' le_rfl hj')))
  rw [← ENNReal.ofReal_toReal hF.ne, ← ENNReal.ofReal_mul (Real.rpow_nonneg hN.le _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)] at hle
  have hpow : ((2 : ℝ) ^ j) ^ (-α + (parabolicOrder w : ℝ)) =
      ((2 : ℝ) ^ (-α + (parabolicOrder w : ℝ))) ^ j := by
    rw [← Real.rpow_natCast_mul (by norm_num), mul_comm,
      Real.rpow_mul_natCast (by norm_num)]
  rw [hpow, ← ofReal_norm] at hle
  have hright : 0 ≤ t ^ (η / 2) *
      (((2 : ℝ) ^ (-α + (parabolicOrder w : ℝ))) ^ j * (solNorm act B T α η F).toReal) :=
    mul_nonneg (Real.rpow_nonneg ht.1.le _) (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
  have hreal := (ENNReal.ofReal_le_ofReal_iff hright).mp hle
  simpa only [mul_comm, mul_left_comm, mul_assoc] using hreal

/-- Internal. A positive spatial gain in the block estimate gives a summable majorant on
any subtype of dyadic scales. -/
theorem cutoffBlock_summable_geometric {P : ℕ → Prop} {a : ℝ} (ha : a < 0) :
    Summable (fun j : Subtype P => ((2 : ℝ) ^ a) ^ (j : ℕ)) :=
  (summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _)
    (by simpa only [Real.rpow_zero] using
      (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).2 ha)).subtype _

variable [CompleteSpace E]

/-- Internal. A summable raw forcing majorant times an integrable kernel weight supplies
the absolute integrability required to sum the localized Duhamel blocks. -/
theorem hasSum_cutoffDyadicDuhamel_of_majorant {ι : Type*} [Countable ι]
    (K : OperatorKernel E) (χ : ℝ → ℝ) (N : ℝ) {t : ℝ} {x : Torus2}
    (F : ι → ℝ → Torus2 → E) (a : ι → ℝ) (g : ℝ → ℝ)
    (ha : Summable a) (ha₀ : ∀ i, 0 ≤ a i)
    (hbound : ∀ i s, s ∈ Ioo 0 t → ∀ y, ‖F i s y‖ ≤ a i * g s)
    (hint : ∀ i, IntegrableOn
      (fun z : ℝ × Torus2 => dyadicKernel K χ N t x z.1 z.2 (F i z.1 z.2))
      (Ioo 0 t ×ˢ univ))
    (hg : IntegrableOn (fun z : ℝ × Torus2 =>
      ‖dyadicKernel K χ N t x z.1 z.2‖ * g z.1) (Ioo 0 t ×ˢ univ)) :
    IntegrableOn (fun z : ℝ × Torus2 =>
      dyadicKernel K χ N t x z.1 z.2 (∑' i, F i z.1 z.2)) (Ioo 0 t ×ˢ univ) ∧
      HasSum (fun i => dyadicDuhamel K χ N (F i) t x)
        (dyadicDuhamel K χ N (fun s y => ∑' i, F i s y) t x) := by
  let μ := (volume : Measure (ℝ × Torus2)).restrict (Ioo 0 t ×ˢ univ)
  let G (z : ℝ × Torus2) := ‖dyadicKernel K χ N t x z.1 z.2‖ * g z.1
  have hG : Integrable G μ := hg
  have hz : ∀ᵐ z ∂μ, z ∈ Ioo 0 t ×ˢ (univ : Set Torus2) :=
    ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)
  refine hasSum_dyadicDuhamel_tsum K χ N
    (fun s hs y => (ha.mul_right (g s)).of_norm_bounded (fun i => hbound i s hs y)) hint ?_
  have hle (i : ι) :
      (∫⁻ z, ‖dyadicKernel K χ N t x z.1 z.2 (F i z.1 z.2)‖ₑ ∂μ) ≤
        ENNReal.ofReal (a i) * ∫⁻ z, ‖G z‖ₑ ∂μ := by
    rw [← lintegral_const_mul'' _ hG.aestronglyMeasurable.enorm]
    refine lintegral_mono_ae (hz.mono fun z hz => ?_)
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (ha₀ i)]
    refine ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    calc
      _ ≤ ‖dyadicKernel K χ N t x z.1 z.2‖ * (a i * g z.1) :=
        mul_le_mul_of_nonneg_left (hbound i z.1 hz.1 z.2) (norm_nonneg _)
      _ = a i * G z := by simp only [G]; ring
      _ ≤ a i * ‖G z‖ := mul_le_mul_of_nonneg_left (le_abs_self _) (ha₀ i)
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_ne_top ha.tsum_ofReal_lt_top.ne
    ((hasFiniteIntegral_iff_enorm.mp hG.hasFiniteIntegral).ne)

end Estimates

section KernelWeight

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem cutoff_kernel_source_continuousOn {K : OperatorKernel Y} {T t : ℝ}
    (hK : IsPositiveGapSmooth K T) (ht : t ≤ T) (x : Torus2) :
    ContinuousOn (fun z : ℝ × Torus2 => K z.1 z.2 t x) (Ioo 0 t ×ˢ univ) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  refine continuousOn_torus_slab_of_lift (f := fun z => K z.1 z.2 t (torusProj ξ)) ?_
  let lift (z : ℝ × (Fin 2 → ℝ)) := (z.1, z.2, t, ξ)
  have hLift : Continuous lift := continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  exact hK.continuousOn.comp hLift.continuousOn (fun _ hz => ⟨hz.1.1, hz.1.2, ht⟩)

private theorem cutoff_integrableOn_of_heat_majorant {t : ℝ} (ht : 0 < t) (x : Torus2)
    {A : ℝ} {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 t) {W : ℝ × Torus2 → ℝ}
    (hcW : ContinuousOn W (Ioo 0 t ×ˢ univ))
    (hbound : ∀ s ∈ Ioo 0 t, ∀ y : Torus2,
      ‖W (s, y)‖ ≤ (A * ‖g s‖) * torusHeatKernel (t - s) (x - y)) :
    IntegrableOn W (Ioo 0 t ×ˢ univ) := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 t)
  let D := Ioo 0 t ×ˢ (univ : Set Torus2)
  have hμ : (volume : Measure (ℝ × Torus2)).restrict D = μ.prod volume :=
    (Measure.restrict_prod_eq_prod_univ _).symm
  have hmeas : AEStronglyMeasurable W (μ.prod volume) :=
    hμ ▸ hcW.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
  change Integrable W (volume.restrict D)
  rw [hμ]
  refine (integrable_prod_iff hmeas).2 ⟨?_, ?_⟩
  · refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_
    exact (hcW.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨hs, mem_univ _⟩)).integrable_of_hasCompactSupport (.of_compactSpace _)
  · have hg' : Integrable (fun s => A * ‖g s‖) μ :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp hg).norm.const_mul A
    apply hg'.mono_nonneg hmeas.norm.integral_prod_right'
      (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _)
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_
    let lag := t - s
    have hlag : 0 < lag := sub_pos.mpr hs.2
    have hkInt : Integrable (fun y => (A * ‖g s‖) * torusHeatKernel lag (x - y)) :=
      ((continuous_torusHeatKernel hlag).comp (continuous_const.sub continuous_id)).const_mul _
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hMass : (∫ y, torusHeatKernel lag (x - y)) = 1 := by
      let r : ℝ≥0 := ⟨lag, hlag.le⟩
      have hr : (r : ℝ) = lag := rfl
      have h := flatHeatEvolution_apply_pos_kernel_sub (t := r) hlag
        (ContinuousMap.const Torus2 (1 : ℝ)) x
      simpa only [flatHeatEvolution_const, ContinuousMap.const_apply, smul_eq_mul, mul_one, hr]
        using h.symm
    calc
      _ ≤ ∫ y, (A * ‖g s‖) * torusHeatKernel lag (x - y) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hkInt ?_
        refine Eventually.of_forall fun y => ?_
        exact hbound s hs y
      _ = _ := by rw [integral_const_mul, hMass, mul_one]

/-- Internal. Finite loss gives integrability of the joint kernel norm against any continuous
integrable time weight on the positive interval. This also controls the localized kernel weights. -/
theorem cutoff_integrableOn_yKernel_weight (S : YMHSetting n 𝔤 V) {C₀ ϰ T t : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {q : OperatorKernel (OneFormVal 𝔤)} {p : OperatorKernel V}
    (hC₀ : 2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀) (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (hp : IsCovHeatKernel (higgsAct S) T B p)
    (hloss : lossFactor S C₀ ϰ T B < ⊤) (ht : t ∈ Ioc 0 T) (x : Torus2)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 t) (hgc : ContinuousOn g (Ioo 0 t)) :
    IntegrableOn (fun z : ℝ × Torus2 => ‖yKernel q p z.1 z.2 t x‖ * g z.1)
      (Ioo 0 t ×ˢ univ) := by
  let c := 2 * ‖S.bracket.toContinuousBilinearMap‖
  have hc : 0 ≤ c := by positivity
  let F := fun r => curvature S (B r)
  let Gr := gronwallFactor C₀ F 0 T
  have hGrLoss : Gr ≤ lossFactor S C₀ ϰ T B := by
    unfold lossFactor
    refine le_mul_of_one_le_right' (one_le_pow₀ ?_)
    rw [add_assoc]
    exact le_self_add
  have hGr : Gr ≠ ⊤ := (hGrLoss.trans_lt hloss).ne
  let A := max 1 Gr.toReal
  have hA : 0 ≤ A := zero_le_one.trans (le_max_left _ _)
  have hQ {s : ℝ} (hs : s ∈ Ioo 0 t) (y : Torus2) :
      ‖q s y t x‖ ≤ A * torusHeatKernel (t - s) (x - y) := by
    have hExp : Real.exp (c * ∫ r in s..t, ⨆ y : Torus2, ‖F r y 0 1‖) ≤ A := by
      apply le_trans _ (le_max_right _ _)
      apply (ENNReal.ofReal_le_iff_le_toReal hGr).mp
      exact (ofReal_exp_curvature01_le_gronwallFactor S B hc hs.2.le).trans
        ((gronwallFactor_mono_const hC₀ F s t).trans
          (gronwallFactor_mono_interval (hc.trans hC₀) F hs.1.le ht.2))
    exact (norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel S hB hq hs.1 hs.2 ht.2 y x).trans
      (mul_le_mul_of_nonneg_right hExp (torusHeatKernel_pos (sub_pos.mpr hs.2) _).le)
  have hP {s : ℝ} (hs : s ∈ Ioo 0 t) (y : Torus2) :
      ‖p s y t x‖ ≤ A * torusHeatKernel (t - s) (x - y) := by
    refine (norm_isCovHeatKernel_le_torusHeatKernel_of_skew _ S.inner_rhoStar_left hp
      hs.1 hs.2 ht.2 (fun r hr => ?_) y x).trans ?_
    · exact contDiff_torusLift_slice (hB.1.of_le (by simp))
        ⟨hs.1.trans hr.1, hr.2.le.trans ht.2⟩
    · exact le_mul_of_one_le_left (torusHeatKernel_pos (sub_pos.mpr hs.2) _).le (le_max_left _ _)
  have hK {s : ℝ} (hs : s ∈ Ioo 0 t) (y : Torus2) :
      ‖yKernel q p s y t x‖ ≤ A * torusHeatKernel (t - s) (x - y) := by
    let M := A * torusHeatKernel (t - s) (x - y)
    have hM : 0 ≤ M := mul_nonneg hA (torusHeatKernel_pos (sub_pos.mpr hs.2) _).le
    apply ContinuousLinearMap.opNorm_le_bound _ hM
    intro u
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg u))).mp
    change ‖WithLp.toLp 2 (q s y t x u.fst, p s y t x u.snd)‖ ^ 2 ≤ (M * ‖u‖) ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2 u,
      mul_add, ← mul_pow, ← mul_pow]
    refine add_le_add ?_ ?_ <;> apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    · exact ((q s y t x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hQ hs y) (norm_nonneg _))
    · exact ((p s y t x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hP hs y) (norm_nonneg _))
  refine cutoff_integrableOn_of_heat_majorant ht.1 x (A := A) hg ?_ (fun s hs y => ?_)
  · have hKc := cutoff_kernel_source_continuousOn (isPositiveGapSmooth_yKernel hq.1 hp.1) ht.2 x
    exact hKc.norm.mul (hgc.comp continuous_fst.continuousOn (fun _ hz => hz.1))
  · change ‖‖yKernel q p s y t x‖ * g s‖ ≤ _
    rw [norm_mul, norm_norm]
    exact (mul_le_mul_of_nonneg_right (hK hs y) (norm_nonneg _)).trans_eq (mul_right_comm _ _ _)

/-- Internal. A continuous forcing bounded by an integrable power of positive time
is integrable against the joint heat kernel under finite loss. -/
theorem cutoff_yKernel_integrableOn_of_rpow_bound (S : YMHSetting n 𝔤 V) {C₀ ϰ T t β M : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {q : OperatorKernel (OneFormVal 𝔤)} {p : OperatorKernel V}
    (hC₀ : 2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀) (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (hp : IsCovHeatKernel (higgsAct S) T B p)
    (hloss : lossFactor S C₀ ϰ T B < ⊤) (ht : t ∈ Ioc 0 T) (x : Torus2)
    (hβ : -1 < β) {F : ℝ → Torus2 → Y}
    (hF : ContinuousOn (Function.uncurry F) (Ioc 0 T ×ˢ univ))
    (hbound : ∀ s ∈ Ioc 0 T, ∀ y, ‖F s y‖ ≤ M * s ^ β) :
    IntegrableOn (fun z : ℝ × Torus2 => yKernel q p z.1 z.2 t x (F z.1 z.2))
      (Ioo 0 t ×ˢ univ) := by
  let D := Ioo 0 t ×ˢ (univ : Set Torus2)
  have hD : MeasurableSet D := measurableSet_Ioo.prod MeasurableSet.univ
  have hs {s : ℝ} (h : s ∈ Ioo 0 t) : s ∈ Ioc 0 T := ⟨h.1, h.2.le.trans ht.2⟩
  have hRow := cutoff_kernel_source_continuousOn (isPositiveGapSmooth_yKernel hq.1 hp.1) ht.2 x
  have hRowF := hRow.clm_apply (hF.mono (prod_mono (fun _ h => hs h) Subset.rfl))
  have hmeas := hRowF.aestronglyMeasurable (μ := volume) hD
  have hpow : ContinuousOn (fun s : ℝ => s ^ β) (Ioo 0 t) :=
    continuousOn_id.rpow_const fun _ h => Or.inl h.1.ne'
  have hG := cutoff_integrableOn_yKernel_weight S hC₀ hB hq hp hloss ht x
    ((intervalIntegral.intervalIntegrable_rpow' hβ).const_mul M) (hpow.const_mul M)
  refine hG.mono' hmeas ?_
  filter_upwards [ae_restrict_mem hD] with z hz
  exact ((yKernel q p z.1 z.2 t x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hbound z.1 (hs hz.1) z.2) (norm_nonneg _))

/-- Internal. An integrable time power times the full kernel norm also dominates the
corresponding time power times the dyadic kernel norm. -/
theorem cutoff_dyadicKernel_integrableOn_weight (S : YMHSetting n 𝔤 V) {C₀ ϰ T t β N : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {q : OperatorKernel (OneFormVal 𝔤)} {p : OperatorKernel V}
    (hC₀ : 2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀) (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (hp : IsCovHeatKernel (higgsAct S) T B p)
    (hloss : lossFactor S C₀ ϰ T B < ⊤) (ht : t ∈ Ioc 0 T) (x : Torus2)
    (hβ : -1 < β) {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    IntegrableOn (fun z : ℝ × Torus2 => ‖dyadicKernel (yKernel q p) χ N t x z.1 z.2‖ * z.1 ^ β)
      (Ioo 0 t ×ˢ univ) := by
  let D := Ioo 0 t ×ˢ (univ : Set Torus2)
  have hD : MeasurableSet D := measurableSet_Ioo.prod MeasurableSet.univ
  have hK := cutoff_kernel_source_continuousOn (isPositiveGapSmooth_yKernel hq.1 hp.1) ht.2 x
  have hχc : Continuous (fun z : ℝ × Torus2 => χ (N ^ 2 * (t - z.1))) :=
    hχ.1.continuous.comp (continuous_const.mul (continuous_const.sub continuous_fst))
  have hpow : ContinuousOn (fun s : ℝ => s ^ β) (Ioo 0 t) :=
    continuousOn_id.rpow_const fun _ h => Or.inl h.1.ne'
  have hw : ContinuousOn (fun z : ℝ × Torus2 => z.1 ^ β) D :=
    hpow.comp continuous_fst.continuousOn fun _ hz => hz.1
  have hG := cutoff_integrableOn_yKernel_weight S hC₀ hB hq hp hloss ht x
    (intervalIntegral.intervalIntegrable_rpow' hβ) hpow
  refine hG.mono' (((hχc.continuousOn.smul hK).norm.mul hw).aestronglyMeasurable hD) ?_
  filter_upwards [ae_restrict_mem hD] with z hz
  have hpw := Real.rpow_nonneg hz.1.1.le β
  have hlag : 0 ≤ N ^ 2 * (t - z.1) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hz.1.2.le)
  have hcut := hχ.2.1 _ hlag
  change ‖‖χ (N ^ 2 * (t - z.1)) • yKernel q p z.1 z.2 t x‖ * z.1 ^ β‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hpw), norm_smul,
    Real.norm_of_nonneg hcut.1]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hcut.2) hpw

end KernelWeight

section FixedCutoffGain

variable {E : Type*} [NormedAddCommGroup E]

/-- Internal. A positive-time continuous forcing vanishing on a common initial interval
has finite joint essential supremum on the entire cylinder. -/
theorem cutoffJointSup_lt_top_of_early {T δ : ℝ} {f : ℝ → Torus2 → E} (hδ : 0 < δ)
    (hc : ContinuousOn (Function.uncurry f) (Ioc 0 T ×ˢ univ))
    (hearly : ∀ t ∈ Ioc 0 T, t < δ → f t = 0) :
    schauderJointSup T f < ⊤ := by
  have hsub : Icc δ T ×ˢ (univ : Set Torus2) ⊆ Ioc 0 T ×ˢ univ :=
    prod_mono (fun _ ht => ⟨hδ.trans_le ht.1, ht.2⟩) Subset.rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (hc.mono hsub)
  let μ := schauderCylinder T
  have hμ : μ = (volume : Measure (ℝ × Torus2)).restrict (Ioc 0 T ×ˢ univ) :=
    Measure.restrict_prod_eq_prod_univ _
  have hmeas : AEStronglyMeasurable (Function.uncurry f) μ := by
    rw [hμ]
    exact hc.aestronglyMeasurable (measurableSet_Ioc.prod MeasurableSet.univ)
  have hs : ∀ᵐ z ∂μ, z ∈ Ioc 0 T ×ˢ (univ : Set Torus2) := by
    rw [hμ]
    exact ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)
  change eLpNorm (Function.uncurry f) ⊤ μ < ⊤
  rw [eLpNorm_exponent_top hmeas]
  refine (eLpNormEssSup_le_of_ae_enorm_bound (C := ENNReal.ofReal (max M 0)) ?_).trans_lt
    ENNReal.ofReal_lt_top
  filter_upwards [hs] with z hz
  by_cases h : z.1 < δ
  · simp [Function.uncurry, hearly z.1 hz.1 h]
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((hM z ⟨⟨le_of_not_gt h, hz.1.2⟩, hz.2⟩).trans
      (le_max_left _ _))

/-- Internal. Uniform localized order-zero kernel bounds give a finite order-two solution
norm for a bounded forcing at fixed cutoff. -/
theorem cutoffSolNorm_dyadicDuhamel_lt_top (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) {D c T : ℝ} (hD : 0 < D) (hc : 0 < c) (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {K : OperatorKernel Y} (hK : IsPositiveGapSmooth K T) {Λ : ℝ≥0∞}
    (hΛ₁ : 1 ≤ Λ) (hΛ : Λ < ⊤)
    (hrows : ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j →
      localizedRowBounds (yAct S) B K χ T ((2 : ℝ) ^ j) Λ 0 D c)
    {F : ℝ → Torus2 → Y} (hF : schauderJointSup T F < ⊤) :
    solNorm (yAct S) B T 2 0 (blockDuhamel K χ F) < ⊤ := by
  obtain ⟨C, _, hEnd⟩ := schauderEndpointBound_of_localizedRows S hχ 0 hD hc
  have hle : solNorm (yAct S) B T 2 0 (blockDuhamel K χ F) ≤
      ENNReal.ofReal C * Λ * schauderJointSup T F := by
    refine (solNorm_le_iff 2 0 _).2 fun j hj => ?_
    have h := (hEnd hT (by positivity) hB hΛ₁ hK (hrows j hj) F).1
    change ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-(0 : ℝ) - 0)) *
      nlBlockNorm (yAct S) B K χ T 0 0 ((2 : ℝ) ^ j) F ≤ _ at h
    simp only [neg_zero, sub_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at h
    have hint := integrableOn_of_nlBlockNorm_ne_top
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΛ.ne) hF.ne) h)
    have heq := nlBlockNorm_eq_of_integrableOn (act := yAct S) (B := B)
      K χ 0 0 ((2 : ℝ) ^ j) hint
    rw [heq, zero_add] at h
    exact h
  exact hle.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΛ) hF)

end FixedCutoffGain

section EarlyVanishing

/-- Internal. Capping the linear blocks preserves their early vanishing on admissible scales. -/
theorem cutoff_linear_vanishesEarly (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (ϰ T : ℝ) (K₀ : OperatorKernel Y)
    (χ ρ : ℝ → ℝ) (m : ℕ) (input : EnhancedAnsatz 𝔤 V)
    (hc : VanishesEarly T (1 / 16) input.linearConn)
    (hh : VanishesEarly T (1 / 16) input.linearHiggs) :
    VanishesEarly T (1 / 16) (makeEnhancedData S B ϰ T K₀ χ ρ m input).ansatz.linear := by
  intro j hj t ht he
  funext x
  have hc' := congrFun (hc j hj t ht he) x
  have hh' := congrFun (hh j hj t ht he) x
  by_cases hm : j ≤ m + 1 <;>
    simp [makeEnhancedData, EnhancedAnsatz.linear, hm, hc', hh']

/-- Internal. The capped linear field and every capped covariant first derivative
vanish on the same initial interval. -/
theorem cutoff_linSum_vanishes_early (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T : ℝ} (J : ℕ)
    {g : ℕ → ℝ → Torus2 → Y} (hg : VanishesEarly T (1 / 16) g) :
    ∃ δ > 0, ∀ t ∈ Ioc 0 T, t < δ →
      linSum T J g t = 0 ∧ ∀ j ∈ cappedScales T J, ∀ i : Fin 2,
        g j t = 0 ∧ linDeriv S B g i j t = 0 := by
  let δ := (1 / 16 : ℝ) / ((2 : ℝ) ^ J) ^ 2
  refine ⟨δ, by positivity, fun t ht he => ?_⟩
  have hval (j : ℕ) (hj : j ∈ cappedScales T J) : g j t = 0 := by
    obtain ⟨hJ, hj'⟩ := Finset.mem_filter.mp hj
    have hJ' : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hJ)
    have hd : δ ≤ (1 / 16 : ℝ) / ((2 : ℝ) ^ j) ^ 2 := by
      dsimp only [δ]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hJ') _
    exact hg j hj' t ⟨ht.1.le, ht.2⟩ (he.trans_le hd)
  refine ⟨funext (fun x => ?_), fun j hj i => ⟨hval j hj, ?_⟩⟩
  · change (∑ j ∈ cappedScales T J, g j t x) = 0
    exact Finset.sum_eq_zero fun j hj => congrFun (hval j hj) x
  · funext x
    change covD (yAct S) (B t) i (g j t) x = 0
    rw [hval j hj]
    simp [covD, torusPartial]

/-- Internal. A forcing vanishing on an initial interval has zero Duhamel output on that
interval, at every scale. -/
theorem cutoff_dyadicDuhamel_vanishes_early {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (K : OperatorKernel E) (χ : ℝ → ℝ) (N : ℝ)
    {T δ : ℝ} {F : ℝ → Torus2 → E}
    (hF : ∀ s ∈ Ioc 0 T, s < δ → F s = 0)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (hδ : t < δ) :
    dyadicDuhamel K χ N F t = 0 := by
  funext x
  rw [dyadicDuhamel, Pi.zero_apply]
  calc
    _ = ∫ _ : ℝ × Torus2 in Ioo 0 t ×ˢ univ, (0 : E) := by
      apply setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ)
      intro z hz
      change dyadicKernel K χ N t x z.1 z.2 (F z.1 z.2) = 0
      rw [hF z.1 ⟨hz.1.1, hz.1.2.le.trans ht.2⟩ (hz.1.2.trans hδ), Pi.zero_apply, map_zero]
    _ = 0 := integral_zero _ _

private theorem cutoff_localForcings_vanish_early (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T θ : ℝ} (J : ℕ)
    {g : ℕ → ℝ → Torus2 → Y} (hg : VanishesEarly T (1 / 16) g) (W : ℕ → ℝ → Torus2 → Y) :
    ∃ δ > 0,
      (∀ t ∈ Ioc 0 T, t < δ → linSum T J g t = 0) ∧
      (∀ t ∈ Ioc 0 T, t < δ →
        remainderPairProduct S B (fun _ => linSum T J g) 0 0 t = 0) ∧
      (∀ t ∈ Ioc 0 T, t < δ → xWhiteForcing S B T θ J g W t = 0) ∧
      (∀ t ∈ Ioc 0 T, t < δ → xBlackForcing S B T θ J g W t = 0) ∧
      (∀ t ∈ Ioc 0 T, t < δ → xHiggsForcing S B T θ J g W t = 0) := by
  let L := linSum T J g
  obtain ⟨δ, hδ, he⟩ := cutoff_linSum_vanishes_early S B J hg
  have hQuad : ∀ t ∈ Ioc 0 T, t < δ →
      remainderPairProduct S B (fun _ => L) 0 0 t = 0 := by
    intro t ht htδ
    funext x
    have hL : L t = 0 := (he t ht htδ).1
    suffices WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin 2 => (0 : 𝔤)), (0 : V)) +
        WithLp.toLp 2 ((0 : OneFormVal 𝔤), (0 : V)) = (0 : Y) by
      simpa [remainderPairProduct, hL, covD, torusPartial, yInl, yInr] using this
    exact zero_add _
  have hWhite : ∀ t ∈ Ioc 0 T, t < δ → xWhiteForcing S B T θ J g W t = 0 := by
    intro t ht htδ
    funext x
    unfold xWhiteForcing
    refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun l _ => ?_
    have hzero (i : Fin 2) : linDeriv S B g i k t x = 0 :=
      congrFun ((he t ht htδ).2 k hk i).2 x
    simp [hzero, yInl, Pi.zero_def]
  have hBlack : ∀ t ∈ Ioc 0 T, t < δ → xBlackForcing S B T θ J g W t = 0 := by
    intro t ht htδ
    funext x
    unfold xBlackForcing
    refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun l _ => ?_
    have hzero (i : Fin 2) : linDeriv S B g i k t x = 0 :=
      congrFun ((he t ht htδ).2 k hk i).2 x
    simp [hzero, yInl, Pi.zero_def]
  have hHiggs : ∀ t ∈ Ioc 0 T, t < δ → xHiggsForcing S B T θ J g W t = 0 := by
    intro t ht htδ
    funext x
    unfold xHiggsForcing
    refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun l _ => ?_
    have hzero (i : Fin 2) : linDeriv S B g i k t x = 0 :=
      congrFun ((he t ht htδ).2 k hk i).2 x
    simp [hzero, yInr]
  exact ⟨δ, hδ, fun t ht h => (he t ht h).1, hQuad, hWhite, hBlack, hHiggs⟩

/-- Internal. The quadratic identity and fixed-point equations give common initial
vanishing of all the quadratic and X blocks at fixed cutoff. -/
theorem cutoff_quadratic_and_X_vanish_early (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T ϰ : ℝ} {χ : ℝ → ℝ}
    (q : OperatorKernel (OneFormVal 𝔤)) (p : OperatorKernel V) (ρ : ℝ → ℝ) (m : ℕ)
    (D : EnhancedData 𝔤 V) (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤)
    (hd : ℕ → ℝ → Torus2 → V) (u : LocalUnknowns 𝔤 V)
    (hg : VanishesEarly T (1 / 16) D.ansatz.linear)
    (hfix : localMap S B T ϰ χ q p ρ m D Sd hd u = u)
    (hQ : ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Ioc 0 T, ∀ x,
      localRemY D LocalUnknowns.zero j t x = dyadicDuhamel (yKernel q p) χ ((2 : ℝ) ^ j)
        (remainderPairProduct S B (fun _ => linSum T (m + 1) D.ansatz.linear) 0 0) t x) :
    ∃ δ > 0, ∀ t ∈ Ioc 0 T, t < δ →
      linSum T (m + 1) D.ansatz.linear t = 0 ∧
      ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j →
        localRemY D LocalUnknowns.zero j t = 0 ∧
        u.xWhite j t = 0 ∧ u.xBlack j t = 0 ∧ u.xHiggs j t = 0 := by
  let g := D.ansatz.linear
  let W := localW Sd hd D u
  let K := yKernel q p
  let θ := thetaOf ϰ
  let J := m + 1
  obtain ⟨δ, hδ, he, hQuad, hWhite, hBlack, hHiggs⟩ :=
    cutoff_localForcings_vanish_early S B J hg W (θ := θ)
  refine ⟨δ, hδ, fun t ht htδ => ⟨he t ht htδ, fun j hj => ⟨?_, ?_, ?_, ?_⟩⟩⟩
  · exact (funext (hQ j hj t ht)).trans
      (cutoff_dyadicDuhamel_vanishes_early K χ ((2 : ℝ) ^ j) hQuad ht htδ)
  · funext x
    rw [← congrArg (fun v : LocalUnknowns 𝔤 V => v.xWhite j t x) hfix]
    change localBlockGuard T (1 / 16)
      (fun k s y => (dyadicDuhamel K χ ((2 : ℝ) ^ k) (xWhiteForcing S B T θ J g W) s y).fst)
      j t x = 0
    have h := cutoff_dyadicDuhamel_vanishes_early K χ ((2 : ℝ) ^ j)
      (F := xWhiteForcing S B T θ J g W) hWhite ht htδ
    simp [localBlockGuard, h]
  · funext x
    rw [← congrArg (fun v : LocalUnknowns 𝔤 V => v.xBlack j t x) hfix]
    change localBlockGuard T (1 / 16)
      (fun k s y => (dyadicDuhamel K χ ((2 : ℝ) ^ k) (xBlackForcing S B T θ J g W) s y).fst)
      j t x = 0
    have h := cutoff_dyadicDuhamel_vanishes_early K χ ((2 : ℝ) ^ j)
      (F := xBlackForcing S B T θ J g W) hBlack ht htδ
    simp [localBlockGuard, h]
  · funext x
    rw [← congrArg (fun v : LocalUnknowns 𝔤 V => v.xHiggs j t x) hfix]
    change localBlockGuard T (1 / 16)
      (fun k s y => (dyadicDuhamel K χ ((2 : ℝ) ^ k) (xHiggsForcing S B T θ J g W) s y).snd)
      j t x = 0
    have h := cutoff_dyadicDuhamel_vanishes_early K χ ((2 : ℝ) ^ j)
      (F := xHiggsForcing S B T θ J g W) hHiggs ht htδ
    simp [localBlockGuard, h]

private theorem cutoff_continuousOn_bilin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set (ℝ × Torus2)} (P : Y →ₗ[ℝ] Y →ₗ[ℝ] E) {f g : ℝ × Torus2 → Y}
    (hf : ContinuousOn f I) (hg : ContinuousOn g I) :
    ContinuousOn (fun z => P (f z) (g z)) I := by
  simpa only [Function.comp_apply, LinearMap.toContinuousBilinearMap_apply] using
    (P.toContinuousBilinearMap.continuous.comp_continuousOn hf).clm_apply hg

/-- Internal. For a finite cutoff, the quadratic forcing and the three X forcings have
finite joint essential suprema whenever their input blocks are parabolic. -/
theorem cutoffJointSup_quadAndX_lt_top (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T θ : ℝ} (J : ℕ)
    {g : ℕ → ℝ → Torus2 → Y} (hg : VanishesEarly T (1 / 16) g)
    (W : ℕ → ℝ → Torus2 → Y)
    (hgPar : ∀ k ∈ cappedScales T J, IsParabolicC10On (yAct S) B T (g k))
    (hWPar : ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → IsParabolicC10On (yAct S) B T (W j)) :
    schauderJointSup T (remainderPairProduct S B (fun _ => linSum T J g) 0 0) < ⊤ ∧
      schauderJointSup T (xWhiteForcing S B T θ J g W) < ⊤ ∧
      schauderJointSup T (xBlackForcing S B T θ J g W) < ⊤ ∧
      schauderJointSup T (xHiggsForcing S B T θ J g W) < ⊤ := by
  obtain ⟨δ, hδ, _, hQ, hWh, hBl, hHi⟩ := cutoff_localForcings_vanish_early S B J hg W (θ := θ)
  let I := Ioc (0 : ℝ) T ×ˢ (univ : Set Torus2)
  let L := linSum T J g
  have hl : IsParabolicC10On (yAct S) B T L := by
    have hEq : L = ∑ k ∈ cappedScales T J, g k := by
      funext t x
      simp only [L, linSum, Finset.sum_apply]
    rw [hEq]
    exact IsParabolicC10On.finset_sum (cappedScales T J) hgPar
  have hval {f : ℝ → Torus2 → Y} (hf : IsParabolicC10On (yAct S) B T f) :
      ContinuousOn (Function.uncurry f) I := (hf [] (by decide)).1
  have hder {f : ℝ → Torus2 → Y} (hf : IsParabolicC10On (yAct S) B T f) (i : Fin 2) :
      ContinuousOn (fun z : ℝ × Torus2 => covD (yAct S) (B z.1) i (f z.1) z.2) I :=
    (hf [some i] (by simp [parabolicOrder])).1
  have hQuad : ContinuousOn (Function.uncurry
      (remainderPairProduct S B (fun _ => L) 0 0)) I := by
    refine (continuousOn_finsetSum Finset.univ (fun i _ =>
      cutoff_continuousOn_bilin (specificWhite S i + specificBlack S i + specificPhi S i)
        (hval hl) (hder hl i))).congr (fun z hz => ?_)
    exact nonresonantPairForcing_eq_sum S B (fun _ => L) (fun _ => L) 0 0 z.1 hz.1 z.2
  have hW (k l : ℕ) (hl : l ∈ lowScales T θ k) :
      ContinuousOn (Function.uncurry (W l)) I :=
    hval (hWPar l (Finset.mem_filter.mp hl).2.1)
  have hgD (k : ℕ) (hk : k ∈ cappedScales T J) (i : Fin 2) :
      ContinuousOn (Function.uncurry (linDeriv S B g i k)) I := hder (hgPar k hk) i
  refine ⟨cutoffJointSup_lt_top_of_early hδ hQuad hQ, ?_, ?_, ?_⟩
  · refine cutoffJointSup_lt_top_of_early (f := xWhiteForcing S B T θ J g W) hδ ?_ hWh
    change ContinuousOn (fun z : ℝ × Torus2 =>
      ∑ k ∈ cappedScales T J, ∑ l ∈ lowScales T θ k,
        (yInl (WithLp.toLp 2 (fun a : Fin 2 => ∑ i : Fin 2,
          ((2 : ℝ) • specificBracket S i a (W l z.1 z.2) (linDeriv S B g i k z.1 z.2) -
            specificBracket S i i (W l z.1 z.2) (linDeriv S B g a k z.1 z.2)))) : Y)) I
    refine continuousOn_finsetSum _ fun k hk => continuousOn_finsetSum _ fun l hl => ?_
    apply (yInl (𝔤 := 𝔤) (V := V)).continuous.comp_continuousOn
    apply (PiLp.continuous_toLp 2 _).comp_continuousOn
    refine continuousOn_pi.2 fun a => continuousOn_finsetSum _ fun i _ => ?_
    have hbr := cutoff_continuousOn_bilin (specificBracket S i a) (hW k l hl) (hgD k hk i)
    exact (hbr.const_smul (2 : ℝ)).sub
      (cutoff_continuousOn_bilin (specificBracket S i i) (hW k l hl) (hgD k hk a))
  · refine cutoffJointSup_lt_top_of_early (f := xBlackForcing S B T θ J g W) hδ ?_ hBl
    change ContinuousOn (fun z : ℝ × Torus2 =>
      ∑ k ∈ cappedScales T J, ∑ l ∈ lowScales T θ k,
        (yInl (WithLp.toLp 2 (fun a : Fin 2 =>
          specificBil S (W l z.1 z.2) (linDeriv S B g a k z.1 z.2))) : Y)) I
    refine continuousOn_finsetSum _ fun k hk => continuousOn_finsetSum _ fun l hl => ?_
    apply (yInl (𝔤 := 𝔤) (V := V)).continuous.comp_continuousOn
    apply (PiLp.continuous_toLp 2 _).comp_continuousOn
    exact continuousOn_pi.2 fun a =>
      cutoff_continuousOn_bilin (specificBil S) (hW k l hl) (hgD k hk a)
  · refine cutoffJointSup_lt_top_of_early (f := xHiggsForcing S B T θ J g W) hδ ?_ hHi
    change ContinuousOn (fun z : ℝ × Torus2 =>
      ∑ k ∈ cappedScales T J, ∑ l ∈ lowScales T θ k,
        (yInr ((2 : ℝ) • ∑ i : Fin 2,
          specificRho S i (W l z.1 z.2) (linDeriv S B g i k z.1 z.2)) : Y)) I
    refine continuousOn_finsetSum _ fun k hk => continuousOn_finsetSum _ fun l hl => ?_
    apply (yInr (𝔤 := 𝔤)).continuous.comp_continuousOn
    have hρ := continuousOn_finsetSum Finset.univ
      (fun i _ => cutoff_continuousOn_bilin (specificRho S i) (hW k l hl) (hgD k hk i))
    exact hρ.const_smul (2 : ℝ)

end EarlyVanishing

/-- Internal. At fixed cutoff, the quadratic identity and the three fixed-point X equations
yield order-two solution norms for their blocks on the positive interval. -/
theorem cutoffSolNorm_quadAndX_lt_top (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T ϰ C c : ℝ} {χ ρ : ℝ → ℝ}
    (hT : 0 < T) (hχ : χ ∈ dyadicCutoffClass) (hC : 0 < C) (hc : 0 < c)
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    (q : OperatorKernel (OneFormVal 𝔤)) (p : OperatorKernel V) (m : ℕ)
    (hK : IsPositiveGapSmooth (yKernel q p) T) {Λ : ℝ≥0∞} (hΛ₁ : 1 ≤ Λ) (hΛ : Λ < ⊤)
    (hrows : ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j →
      localizedRowBounds (yAct S) B (yKernel q p) χ T ((2 : ℝ) ^ j) Λ 0 C c)
    (D : EnhancedData 𝔤 V) (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤)
    (hd : ℕ → ℝ → Torus2 → V) (u : LocalUnknowns 𝔤 V)
    (hg : VanishesEarly T (1 / 16) D.ansatz.linear)
    (hgPar : ∀ j ∈ cappedScales T (m + 1),
      IsParabolicC10On (yAct S) B T (D.ansatz.linear j))
    (hWPar : ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j →
      IsParabolicC10On (yAct S) B T (localW Sd hd D u j))
    (hfix : localMap S B T ϰ χ q p ρ m D Sd hd u = u)
    (hQ : ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Ioc 0 T, ∀ x,
      localRemY D LocalUnknowns.zero j t x = dyadicDuhamel (yKernel q p) χ ((2 : ℝ) ^ j)
        (remainderPairProduct S B (fun _ => linSum T (m + 1) D.ansatz.linear) 0 0) t x) :
    solNorm (yAct S) B T 2 0 (localRemY D LocalUnknowns.zero) < ⊤ ∧
      solNorm (oneFormAct S.bracket) B T 2 0 u.xWhite < ⊤ ∧
      solNorm (oneFormAct S.bracket) B T 2 0 u.xBlack < ⊤ ∧
      solNorm (higgsAct S) B T 2 0 u.xHiggs < ⊤ := by
  let K := yKernel q p
  let W := localW Sd hd D u
  let g := D.ansatz.linear
  let L := linSum T (m + 1) g
  let θ := thetaOf ϰ
  obtain ⟨hFQ, hFw, hFb, hFh⟩ :=
    cutoffJointSup_quadAndX_lt_top S B (m + 1) hg W hgPar hWPar (θ := θ)
  have hGain {F : ℝ → Torus2 → Y} (hF : schauderJointSup T F < ⊤) :
      solNorm (yAct S) B T 2 0 (blockDuhamel K χ F) < ⊤ :=
    cutoffSolNorm_dyadicDuhamel_lt_top S hχ hC hc hT hB hK hΛ₁ hΛ hrows hF
  have hFirst {F : ℝ → Torus2 → Y} (hF : schauderJointSup T F < ⊤)
      (X : ℕ → ℝ → Torus2 → OneFormVal 𝔤)
      (hX : ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j →
        EqOn (X j) (fun t x => (blockDuhamel K χ F j t x).fst) (Ioc 0 T)) :
      solNorm (oneFormAct S.bracket) B T 2 0 X < ⊤ := by
    refine ((solNorm_le_iff 2 0 X).2 fun j hj => ?_).trans_lt (hGain hF)
    rw [solBlockNorm_congr_Ioc 2 0 ((2 : ℝ) ^ j) (hX j hj)]
    exact (solBlockNorm_y_fst_le S B T 2 0 ((2 : ℝ) ^ j) (blockDuhamel K χ F j)).trans
      ((solNorm_le_iff 2 0 (blockDuhamel K χ F)).1 le_rfl j hj)
  have hGuard (F : ℝ → Torus2 → Y) {j : ℕ} (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j)
      {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
      localBlockGuard T (1 / 16) (blockDuhamel K χ F) j t x = blockDuhamel K χ F j t x :=
    congrFun (localBlockGuard_dyadicDuhamel_eqOn hχ hj K F ht) x
  have hfst₀ : (0 : Y).fst = 0 := rfl
  have hsnd₀ : (0 : Y).snd = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · let F := remainderPairProduct S B (fun _ => L) 0 0
    refine ((solNorm_le_iff 2 0 (localRemY D LocalUnknowns.zero)).2 fun j hj => ?_).trans_lt
      (hGain (F := F) hFQ)
    rw [solBlockNorm_congr_Ioc 2 0 ((2 : ℝ) ^ j) (fun t ht => funext (hQ j hj t ht))]
    exact (solNorm_le_iff 2 0 (blockDuhamel K χ F)).1 le_rfl j hj
  · let F := xWhiteForcing S B T θ (m + 1) g W
    refine hFirst (F := F) hFw u.xWhite fun j hj t ht => funext fun x => ?_
    rw [← congrArg (fun v : LocalUnknowns 𝔤 V => v.xWhite j t x) hfix]
    change localBlockGuard T (1 / 16)
      (fun k s y => (blockDuhamel K χ F k s y).fst) j t x = _
    have h := congrArg WithLp.fst (hGuard F hj ht x)
    simpa only [localBlockGuard, apply_ite WithLp.fst, hfst₀] using h
  · let F := xBlackForcing S B T θ (m + 1) g W
    refine hFirst (F := F) hFb u.xBlack fun j hj t ht => funext fun x => ?_
    rw [← congrArg (fun v : LocalUnknowns 𝔤 V => v.xBlack j t x) hfix]
    change localBlockGuard T (1 / 16)
      (fun k s y => (blockDuhamel K χ F k s y).fst) j t x = _
    have h := congrArg WithLp.fst (hGuard F hj ht x)
    simpa only [localBlockGuard, apply_ite WithLp.fst, hfst₀] using h
  · let F := xHiggsForcing S B T θ (m + 1) g W
    refine ((solNorm_le_iff 2 0 u.xHiggs).2 fun j hj => ?_).trans_lt (hGain (F := F) hFh)
    have heq : EqOn (u.xHiggs j) (fun t x => (blockDuhamel K χ F j t x).snd) (Ioc 0 T) := by
      intro t ht
      funext x
      rw [← congrArg (fun v : LocalUnknowns 𝔤 V => v.xHiggs j t x) hfix]
      change localBlockGuard T (1 / 16)
        (fun k s y => (blockDuhamel K χ F k s y).snd) j t x = _
      have h := congrArg WithLp.snd (hGuard F hj ht x)
      simpa only [localBlockGuard, apply_ite WithLp.snd, hsnd₀] using h
    rw [solBlockNorm_congr_Ioc 2 0 ((2 : ℝ) ^ j) heq]
    exact (solBlockNorm_y_snd_le S B T 2 0 ((2 : ℝ) ^ j) (blockDuhamel K χ F j)).trans
      ((solNorm_le_iff 2 0 (blockDuhamel K χ F)).1 le_rfl j hj)

section FirstJet

/-- Internal. Package a parabolic block as a continuous first jet on the positive cylinder. -/
theorem cutoff_firstJet_of_parabolic (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {F : ℝ → Torus2 → Y} (hF : IsParabolicC10On (yAct S) B T F) :
    ∃ J : C(Ioc (0 : ℝ) T, torusC1Submodule Y), ∀ (t : Ioc (0 : ℝ) T) x,
      (J t).1.1 x = F t x := by
  let I := Ioc (0 : ℝ) T
  have hval : ContinuousOn (Function.uncurry F) (I ×ˢ univ) := (hF [] (by decide)).1
  have hBc : ContinuousOn (Function.uncurry B) (I ×ˢ univ) :=
    continuousOn_torus_slab_of_lift hB.1.continuousOn
  have hpar (i : Fin 2) : ContinuousOn (fun z : ℝ × Torus2 =>
      torusPartial i (F z.1) z.2) (I ×ˢ univ) := by
    have hc : ContinuousOn (fun z : ℝ × Torus2 =>
        covD (yAct S) (B z.1) i (F z.1) z.2) (I ×ˢ univ) :=
      (hF [some i] (by simp [parabolicOrder])).1
    have hBi := (PiLp.continuous_apply 2 (fun _ : Fin 2 => 𝔤) i).comp_continuousOn hBc
    have ha := ((yAct S).toContinuousBilinearMap.continuous.comp_continuousOn hBi).clm_apply hval
    exact (hc.sub ha).congr fun z _ => by
      simp only [covD, Pi.sub_apply, Function.comp_apply, Function.uncurry,
        LinearMap.toContinuousBilinearMap_apply,
        add_sub_cancel_right]
  have hder : ContinuousOn (fun z : ℝ × Torus2 => torusSpatialDerivative (F z.1) z.2)
      (I ×ˢ univ) := by
    simp only [torusSpatialDerivative]
    exact continuousOn_finsetSum _ (fun i _ =>
      (ContinuousLinearMap.smulRightL ℝ (Fin 2 → ℝ) Y
        (ContinuousLinearMap.proj i)).continuous.comp_continuousOn (hpar i))
  let lift : I × Torus2 → ℝ × Torus2 := fun z => (z.1, z.2)
  have hlift : Continuous lift := continuous_subtype_val.prodMap continuous_id
  have hm : ∀ z : I × Torus2, lift z ∈ I ×ˢ (univ : Set Torus2) :=
    fun z => ⟨z.1.property, mem_univ _⟩
  let val := (⟨_, hval.comp_continuous hlift hm⟩ : C(I × Torus2, Y)).curry
  let der := (⟨_, hder.comp_continuous hlift hm⟩ :
    C(I × Torus2, (Fin 2 → ℝ) →L[ℝ] Y)).curry
  have hmem (t : I) : (val t, der t) ∈ torusC1Submodule Y := by
    intro y
    have hslice := schauderSliceC1_of_parabolic S B hB F hF t t.property
    have hd := hslice.differentiable one_ne_zero y
    change HasFDerivAt (F t ∘ torusProj) (torusSpatialDerivative (F t) (torusProj y)) y
    rw [torusSpatialDerivative_torusProj hd]
    exact hd.hasFDerivAt
  exact ⟨⟨fun t => ⟨(val t, der t), hmem t⟩,
    (val.continuous.prodMk der.continuous).subtype_mk _⟩, fun _ _ => rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal. Locally uniform absolute summability of the jets allows reconstruction in the
closed periodic first-jet space, with the value and each covariant derivative summing there. -/
theorem cutoff_firstJet_tsum {ι : Type*} {T : ℝ} (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (F : ι → C(Ioc (0 : ℝ) T, torusC1Submodule E))
    (hbound : ∀ a > 0, ∃ c : ι → ℝ, Summable c ∧ ∀ j (t : Ioc (0 : ℝ) T),
      a ≤ (t : ℝ) → ‖F j t‖ ≤ c j) :
    ∃ J : C(Ioc (0 : ℝ) T, torusC1Submodule E), ∀ (t : Ioc (0 : ℝ) T) x,
      HasSum (fun j => (F j t).1.1 x) ((J t).1.1 x) ∧
      ∀ i : Fin 2, HasSum (fun j => covD act (B t) i (F j t).1.1 x)
        (covD act (B t) i (J t).1.1 x) := by
  let I := Ioc (0 : ℝ) T
  have hcont : Continuous (fun t : I => ∑' j, F j t) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    obtain ⟨c, hc, hle⟩ := hbound ((t : ℝ) / 2) (half_pos t.property.1)
    have hct := continuousOn_tsum (f := fun j t => F j t)
      (s := {s : I | (t : ℝ) / 2 < (s : ℝ)})
      (fun j => (F j).continuous.continuousOn) hc (fun j s hs => hle j s hs.le)
    have ht : (t : ℝ) / 2 < (t : ℝ) := half_lt_self t.property.1
    exact (hct t ht).continuousAt ((isOpen_Ioi.preimage continuous_subtype_val).mem_nhds ht)
  refine ⟨⟨_, hcont⟩, fun t x => ?_⟩
  obtain ⟨c, hc, hle⟩ := hbound t t.property.1
  have hs : HasSum (fun j => F j t) (∑' j, F j t) :=
    (hc.of_norm_bounded fun j => hle j t le_rfl).hasSum
  let val := (ContinuousMap.evalCLM ℝ x).comp
    ((ContinuousLinearMap.fst ℝ C(Torus2, E) C(Torus2, (Fin 2 → ℝ) →L[ℝ] E)).comp
      (torusC1Submodule E).subtypeL)
  let der := (ContinuousMap.evalCLM ℝ x).comp
    ((ContinuousLinearMap.snd ℝ C(Torus2, E) C(Torus2, (Fin 2 → ℝ) →L[ℝ] E)).comp
      (torusC1Submodule E).subtypeL)
  refine ⟨hs.mapL val, fun i => ?_⟩
  let d := (ContinuousLinearMap.apply ℝ E (Pi.single i (1 : ℝ))).comp der
  let b := (act (B t x i)).toContinuousLinearMap.comp val
  have heq (p : torusC1Submodule E) : d p + b p = covD act (B t) i p.1.1 x := by
    rw [covD, torusPartial_eq_torusC1Submodule_snd]
    rfl
  change HasSum _ (covD act (B t) i (∑' j, F j t).1.1 x)
  simpa only [heq] using (hs.mapL d).add (hs.mapL b)

/-- Internal. Control the ordinary first-jet norm on a slab by the value and covariant
derivative bounds and the spatial supremum of the background connection. -/
theorem cutoff_firstJet_norm_le
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤)
    (J : torusC1Submodule E) {v d M : ℝ} (hv : 0 ≤ v) (hd : 0 ≤ d) (hM : 0 ≤ M)
    (hval : ∀ x, ‖J.1.1 x‖ ≤ v) (hcov : ∀ i x, ‖covD act A i J.1.1 x‖ ≤ d)
    (hA : ∀ x, ‖A x‖ ≤ M) :
    ‖J‖ ≤ v + 2 * (d + ‖act.toContinuousBilinearMap‖ * M * v) := by
  let g := d + ‖act.toContinuousBilinearMap‖ * M * v
  have hg : 0 ≤ g := by dsimp [g]; positivity
  have hpart (i : Fin 2) (x : Torus2) : ‖torusPartial i J.1.1 x‖ ≤ g := by
    have h := act.toContinuousBilinearMap.le_opNorm₂ (A x i) (J.1.1 x)
    have hAi : ‖A x i‖ ≤ M := (PiLp.norm_apply_le (A x) i).trans (hA x)
    have hact : ‖act (A x i) (J.1.1 x)‖ ≤ ‖act.toContinuousBilinearMap‖ * M * v :=
      (by simpa only [LinearMap.toContinuousBilinearMap_apply] using h :
        ‖act (A x i) (J.1.1 x)‖ ≤ ‖act.toContinuousBilinearMap‖ * ‖A x i‖ * ‖J.1.1 x‖)
      |>.trans (by gcongr; exact hval x)
    rw [show torusPartial i J.1.1 x = covD act A i J.1.1 x - act (A x i) (J.1.1 x) by
      rw [covD, add_sub_cancel_right]]
    exact (norm_sub_le _ _).trans (add_le_add (hcov i x) hact)
  have hder (x : Torus2) : ‖J.1.2 x‖ ≤ 2 * g := by
    obtain ⟨y, rfl⟩ := torusProj_surjective x
    have hJ : HasFDerivAt (J.1.1 ∘ torusProj) (J.1.2 (torusProj y)) y := J.2 y
    rw [← hJ.fderiv, ← torusSpatialDerivative_torusProj hJ.differentiableAt]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun z => ?_)
    simp only [torusSpatialDerivative, sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
    calc
      ‖∑ i : Fin 2, z i • torusPartial i J.1.1 (torusProj y)‖ ≤
          ∑ i : Fin 2, ‖z i • torusPartial i J.1.1 (torusProj y)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 2, ‖z‖ * g := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul]
        exact mul_le_mul (norm_le_pi_norm z i) (hpart i _) (norm_nonneg _) (norm_nonneg _)
      _ = (2 * g) * ‖z‖ := by simp only [Fin.sum_univ_two]; ring
  change max ‖J.1.1‖ ‖J.1.2‖ ≤ v + 2 * g
  exact max_le (((ContinuousMap.norm_le J.1.1 hv).2 hval).trans
      (le_add_of_nonneg_right (by positivity)))
    (((ContinuousMap.norm_le J.1.2 (by positivity : 0 ≤ 2 * g)).2 hder).trans
      (le_add_of_nonneg_left hv))

/-- Internal. The value and derivative solution norms can have different spatial
exponents and time weights. Positive dyadic gain in both norms gives a reconstructed first jet
and the termwise covariant derivative identity. -/
theorem cutoff_firstJet_blockSum_of_solNorm (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {F : ℕ → ℝ → Torus2 → Y} {α α' η η' : ℝ}
    (hα : 0 < α) (hα' : 1 < α') (hη : η ≤ 0) (hη' : η' ≤ 0)
    (hF : solNorm (yAct S) B T α η F < ⊤) (hF' : solNorm (yAct S) B T α' η' F < ⊤) :
    ∃ J : C(Ioc (0 : ℝ) T, torusC1Submodule Y), ∀ (t : Ioc (0 : ℝ) T) x,
      (J t).1.1 x = blockSum T F t x ∧
      ∀ i : Fin 2, HasSum
        (fun j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j} =>
          covD (yAct S) (B t) i (F j t) x) (covD (yAct S) (B t) i (blockSum T F t) x) := by
  let I := Ioc (0 : ℝ) T
  let Scale := {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}
  let aVal := (solNorm (yAct S) B T α η F).toReal
  let aDer := (solNorm (yAct S) B T α' η' F).toReal
  let bVal (j : Scale) := ((2 : ℝ) ^ (-α)) ^ (j : ℕ)
  let bDer (j : Scale) := ((2 : ℝ) ^ (-α' + 1)) ^ (j : ℕ)
  have hpar (j : Scale) : IsParabolicC10On (yAct S) B T (F j) :=
    isParabolicC10On_of_solBlockNorm_ne_top
      (((solNorm_le_iff α η F).1 le_rfl j j.property).trans_lt hF).ne
  choose J hJ using fun j : Scale => cutoff_firstJet_of_parabolic S hB (hpar j)
  have hsVal : Summable bVal := cutoffBlock_summable_geometric (neg_neg_of_pos hα)
  have hsDer : Summable bDer := cutoffBlock_summable_geometric (by linarith)
  have hBc : ContinuousOn (Function.uncurry B) (I ×ˢ univ) :=
    continuousOn_torus_slab_of_lift hB.1.continuousOn
  have hbound (a : ℝ) (ha : 0 < a) : ∃ c : Scale → ℝ, Summable c ∧
      ∀ j (t : I), a ≤ (t : ℝ) → ‖J j t‖ ≤ c j := by
    have hsub : Icc a T ×ˢ (univ : Set Torus2) ⊆ I ×ˢ univ :=
      prod_mono (fun _ ht => ⟨ha.trans_le ht.1, ht.2⟩) Subset.rfl
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
      (hBc.mono hsub)
    let v := fun j => (aVal * a ^ (η / 2)) * bVal j
    let d := fun j => (aDer * a ^ (η' / 2)) * bDer j
    let A := ‖(yAct S).toContinuousBilinearMap‖ * max M 0
    refine ⟨fun j => v j + 2 * (d j + A * v j), ?_, fun j t hat => ?_⟩
    · have hv : Summable v := hsVal.mul_left _
      have hd : Summable d := hsDer.mul_left _
      exact hv.add ((hd.add (hv.mul_left A)).mul_left 2)
    have hv : 0 ≤ v j := by dsimp only [v, aVal, bVal]; positivity
    have hd : 0 ≤ d j := by dsimp only [d, aDer, bDer]; positivity
    refine cutoff_firstJet_norm_le (yAct S) (B t) (J j t) hv hd (le_max_right _ _) ?_ ?_ ?_
    · intro x
      rw [hJ]
      have h := cutoffBlock_word_le (yAct S) B hF j.property [] (by decide) t.property x
      have hword : parabolicOrder [] = 0 := rfl
      simp only [spaceTimeDerivativeWord, hword, Nat.cast_zero, add_zero] at h
      refine h.trans ?_
      have he := Real.rpow_le_rpow_of_nonpos ha hat (by linarith : η / 2 ≤ 0)
      simpa only [v, aVal, bVal, mul_right_comm] using
        mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ aVal * bVal j)
    · intro i x
      have heq : (J j t).1.1 = F j t := funext (hJ j t)
      rw [heq]
      have h := cutoffBlock_word_le (yAct S) B hF' j.property [some i]
        (by simp [parabolicOrder]) t.property x
      have hword : parabolicOrder [some i] = 1 := rfl
      simp only [spaceTimeDerivativeWord, hword, Nat.cast_one] at h
      refine h.trans ?_
      have he := Real.rpow_le_rpow_of_nonpos ha hat (by linarith : η' / 2 ≤ 0)
      simpa only [d, aDer, bDer, mul_right_comm] using
        mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ aDer * bDer j)
    · intro x
      exact (hM (t, x) ⟨⟨hat, t.property.2⟩, mem_univ _⟩).trans (le_max_left _ _)
  obtain ⟨U, hU⟩ := cutoff_firstJet_tsum (yAct S) B J hbound
  have hEq (t : I) : (U t).1.1 = blockSum T F t := by
    funext x
    simpa only [hJ, blockSum] using (hU t x).1.tsum_eq.symm
  refine ⟨U, fun t x => ⟨congrFun (hEq t) x, fun i => ?_⟩⟩
  have hjEq (j : Scale) : (J j t).1.1 = F j t := funext (hJ j t)
  simpa only [hjEq, hEq] using (hU t x).2 i

end FirstJet

section FixedPointBounds

private theorem cutoff_solNorm_detPair_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T α η : ℝ)
    (A : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (H : ℕ → ℝ → Torus2 → V) :
    solNorm (yAct S) B T α η (localDetY A H) ≤
      solNorm (oneFormAct S.bracket) B T α η A + solNorm (higgsAct S) B T α η H := by
  refine (solNorm_le_iff _ _ _).2 fun j hj => ?_
  refine (solBlockNorm_add_le α η ((2 : ℝ) ^ j)
    (fun t x => yInl (A j t x)) (fun t x => yInr (H j t x))).trans ?_
  rw [solBlockNorm_yInl, solBlockNorm_yInr]
  exact add_le_add ((solNorm_le_iff α η A).1 le_rfl j hj)
    ((solNorm_le_iff α η H).1 le_rfl j hj)

/-- Internal. The fixed-point estimates give a common summable spatial gain for values
and first derivatives of the three raw forcing inputs, with separate time weights. -/
theorem cutoff_fixedPoint_block_norms (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T ϰ C c : ℝ} {χ ρ : ℝ → ℝ}
    (hϰ : 0 < ϰ) (hsmall : ϰ < 1 / 64) (hT : 0 < T) (hT₁ : T ≤ 1)
    (hχ : χ ∈ dyadicCutoffClass) (hC : 0 < C) (hc : 0 < c)
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    (q : OperatorKernel (OneFormVal 𝔤)) (p : OperatorKernel V) (m : ℕ)
    (hK : IsPositiveGapSmooth (yKernel q p) T) {Λ : ℝ≥0∞} (hΛ₁ : 1 ≤ Λ) (hΛ : Λ < ⊤)
    (hrows : ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j →
      localizedRowBounds (yAct S) B (yKernel q p) χ T ((2 : ℝ) ^ j) Λ 0 C c)
    (D : EnhancedData 𝔤 V) (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤)
    (hd : ℕ → ℝ → Torus2 → V) (u : LocalUnknowns 𝔤 V) {R : ℝ≥0∞}
    (hg : VanishesEarly T (1 / 16) D.ansatz.linear)
    (hD : enhancedDataSize S B ϰ T D < ⊤) (hdet : detBlockSize S B T ϰ Sd hd < ⊤)
    (hR : R < ⊤) (hu : u ∈ localBall S B T ϰ R (1 / 16))
    (hfix : localMap S B T ϰ χ q p ρ m D Sd hd u = u)
    (hQ : ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Ioc 0 T, ∀ x,
      localRemY D LocalUnknowns.zero j t x = dyadicDuhamel (yKernel q p) χ ((2 : ℝ) ^ j)
        (remainderPairProduct S B (fun _ => linSum T (m + 1) D.ansatz.linear) 0 0) t x) :
    let κ := kappaOf ϰ
    let sol := solNorm (yAct S) B T
    sol (-κ) 0 D.ansatz.linear < ⊤ ∧
      ∀ F ∈ [localW Sd hd D u, localDetY Sd hd, localDetSmoothY Sd hd u],
        sol κ (-1 / 8) F < ⊤ ∧ sol (1 + κ) (-11 / 8) F < ⊤ := by
  intro κ sol
  have hϰ₁ : ϰ ≤ 1 := by linarith
  have hκ : 0 < κ := pow_pos hϰ _
  have hκ₁ : κ ≤ ϰ := pow_le_of_le_one hϰ.le hϰ₁ (by decide)
  have hLambda : lambdaOf ϰ ≤ ϰ := pow_le_of_le_one hϰ.le hϰ₁ (by decide)
  have hκ₂ : κ ≤ reg2Of ϰ := pow_le_pow_of_le_one hϰ.le hϰ₁ (by decide)
  let Wd := localDetY Sd hd
  let Yr := localSmoothY u
  let Q := localRemY D LocalUnknowns.zero
  let X := localDetY (u.xWhite + u.xBlack) u.xHiggs
  have hsplit : localW Sd hd D u = Wd + (Q + X) + Yr := by
    funext j t x
    simp only [localW, localRemY, LocalUnknowns.zero, Pi.zero_apply, localDetY, Pi.add_apply,
      add_zero, X, Q, Yr, Wd, localSmoothY, map_add]
    abel
  have hdetSmall (α η : ℝ)
      (hmem : (α, η) ∈ [(2 * κ, -3 * κ), (1 - 3 * κ, -1 + 2 * κ),
        (1 + 2 * κ, -1 - 3 * κ), (lambdaOf ϰ - κ, -lambdaOf ϰ),
        (1 - reg1Of ϰ, -1 + reg1Of ϰ - κ), (reg1Of ϰ + κ, -reg1Of ϰ - 2 * κ),
        (5 * κ, -lambdaOf ϰ)]) :
      sol α η Wd < ⊤ := by
    refine (cutoff_solNorm_detPair_le S B T α η Sd hd).trans_lt (lt_of_le_of_lt ?_ hdet)
    unfold detBlockSize
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨(α, η), hmem, rfl⟩)
  have hvd : sol κ (-1 / 8) Wd < ⊤ := by
    apply (localFixedPoint_solNorm_le (yAct S) B hT₁
      (α' := 2 * κ) (η' := -3 * κ) (by linarith) (by linarith) Wd).trans_lt
    exact hdetSmall _ _ (by simp)
  have hdd : sol (1 + κ) (-11 / 8) Wd < ⊤ := by
    apply (localFixedPoint_solNorm_le (yAct S) B hT₁
      (α' := 1 + 2 * κ) (η' := -1 - 3 * κ) (by linarith) (by linarith) Wd).trans_lt
    exact hdetSmall _ _ (by simp)
  have hsmooth : sol (1 + reg2Of ϰ) (-lambdaOf ϰ) Yr < ⊤ := by
    refine (cutoff_solNorm_detPair_le S B T _ _ u.yConn u.yHiggs).trans_lt ?_
    change smoothNorm S B T ϰ u < ⊤
    exact (localFixedPoint_remainder_smooth_le S B hT₁ hϰ hsmall D u).2.trans_lt
      (ENNReal.mul_lt_top (by norm_num) (hu.1.trans_lt hR))
  have hvy : sol κ (-1 / 8) Yr < ⊤ :=
    (localFixedPoint_solNorm_le (yAct S) B hT₁ (by linarith) (by linarith) Yr).trans_lt hsmooth
  have hdy : sol (1 + κ) (-11 / 8) Yr < ⊤ :=
    (localFixedPoint_solNorm_le (yAct S) B hT₁ (by linarith) (by linarith) Yr).trans_lt hsmooth
  have hlin : sol (-κ) 0 D.ansatz.linear < ⊤ := by
    refine ((solNorm_le_iff (-κ) 0 _).2 fun j hj =>
      le_self_add.trans ((modSolNorm_le_iff ϰ (-κ) _).1 le_rfl j hj)).trans_lt ?_
    exact (enhancedDataSize_linear_and_para_le S B ϰ T D 0 0).1.trans_lt hD
  have hpar (F : ℕ → ℝ → Torus2 → Y) {α η : ℝ} (hF : sol α η F < ⊤)
      (j : ℕ) (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j) :
      IsParabolicC10On (yAct S) B T (F j) :=
    isParabolicC10On_of_solBlockNorm_ne_top
      (((solNorm_le_iff α η F).1 le_rfl j hj).trans_lt hF).ne
  have hrem : sol (1 - reg1Of ϰ) (-lambdaOf ϰ) (localRemY D u) < ⊤ := by
    refine (cutoff_solNorm_detPair_le S B T _ _ _ _).trans_lt ?_
    change remainderNorm S B T ϰ D u < ⊤
    exact (localFixedPoint_remainder_smooth_le S B hT₁ hϰ hsmall D u).1.trans_lt
      (ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top (by norm_num) (by finiteness),
          ENNReal.mul_lt_top (by norm_num) (hu.1.trans_lt hR)⟩)
  have hgPar (j : ℕ) (hj : j ∈ cappedScales T (m + 1)) :=
    hpar D.ansatz.linear hlin j (Finset.mem_filter.mp hj).2
  have hWPar (j : ℕ) (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j) :
      IsParabolicC10On (yAct S) B T (localW Sd hd D u j) :=
    (hpar Wd hvd j hj).add (hpar (localRemY D u) hrem j hj)
  obtain ⟨hq, hw, hb, hh⟩ := cutoffSolNorm_quadAndX_lt_top S hT hχ hC hc hB
    q p m hK hΛ₁ hΛ hrows D Sd hd u hg hgPar hWPar hfix hQ
  have hx : sol 2 0 X < ⊤ :=
    (cutoff_solNorm_detPair_le S B T 2 0 _ _).trans_lt
      (ENNReal.add_lt_top.mpr
        ⟨(solNorm_add_le 2 0 _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hw, hb⟩), hh⟩)
  have hqx : sol 2 0 (Q + X) < ⊤ :=
    (solNorm_add_le 2 0 Q X).trans_lt (ENNReal.add_lt_top.mpr ⟨hq, hx⟩)
  have hvqx : sol κ (-1 / 8) (Q + X) < ⊤ :=
    (localFixedPoint_solNorm_le (yAct S) B hT₁ (by linarith) (by norm_num) (Q + X)).trans_lt hqx
  have hdqx : sol (1 + κ) (-11 / 8) (Q + X) < ⊤ :=
    (localFixedPoint_solNorm_le (yAct S) B hT₁ (by linarith) (by norm_num) (Q + X)).trans_lt hqx
  have hadd {α η : ℝ} {f g : ℕ → ℝ → Torus2 → Y}
      (hf : sol α η f < ⊤) (hg : sol α η g < ⊤) : sol α η (f + g) < ⊤ :=
    (solNorm_add_le α η f g).trans_lt (ENNReal.add_lt_top.mpr ⟨hf, hg⟩)
  refine ⟨hlin, fun F hF => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · rw [hsplit]
    exact ⟨hadd (hadd hvd hvqx) hvy, hadd (hadd hdd hdqx) hdy⟩
  · exact ⟨hvd, hdd⟩
  · exact ⟨hadd hvd hvy, hadd hdd hdy⟩

/-- Internal. Extract a common summable coefficient for the value and the sum of the
two first covariant derivative norms. -/
theorem cutoff_block_majorant_of_solNorm (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T α η ζ : ℝ} (hα : 0 < α)
    (F : ℕ → ℝ → Torus2 → Y)
    (hv : solNorm (yAct S) B T α η F < ⊤)
    (hd : solNorm (yAct S) B T (1 + α) ζ F < ⊤) :
    ∃ a : ℕ → ℝ, Summable a ∧ (∀ j, 0 ≤ a j) ∧
      ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
        ‖F j t x‖ ≤ a j * t ^ (η / 2) ∧
        (∑ i : Fin 2, ‖covD (yAct S) (B t) i (F j t) x‖) ≤ a j * t ^ (ζ / 2) := by
  let A := (solNorm (yAct S) B T α η F).toReal
  let D := (solNorm (yAct S) B T (1 + α) ζ F).toReal
  let q (j : ℕ) := ((2 : ℝ) ^ (-α)) ^ j
  let a (j : ℕ) := (A + 2 * D) * q j
  have hs : Summable q := summable_geometric_of_lt_one (by positivity)
    (by simpa only [Real.rpow_zero] using
      (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).2 (neg_neg_of_pos hα))
  have hcoef (j : ℕ) : A * q j ≤ a j ∧ 2 * (D * q j) ≤ a j := by
    dsimp only [a]
    rw [← mul_assoc, add_mul]
    exact ⟨le_add_of_nonneg_right (by positivity), le_add_of_nonneg_left (by positivity)⟩
  refine ⟨a, hs.mul_left _, fun j => by dsimp [a, A, D, q]; positivity, ?_⟩
  intro j hj t ht x
  have hb := cutoffBlock_word_le (yAct S) B hv hj [] (by decide) ht x
  have hb' : ‖F j t x‖ ≤ A * q j * t ^ (η / 2) := by
    simpa only [spaceTimeDerivativeWord, show parabolicOrder [] = 0 from rfl,
      Nat.cast_zero, add_zero] using hb
  refine ⟨hb'.trans (mul_le_mul_of_nonneg_right (hcoef j).1 (Real.rpow_nonneg ht.1.le _)), ?_⟩
  have hi (i : Fin 2) : ‖covD (yAct S) (B t) i (F j t) x‖ ≤ D * q j * t ^ (ζ / 2) := by
    have he : -(1 + α) + (1 : ℝ) = -α := by ring
    simpa only [spaceTimeDerivativeWord, show parabolicOrder [some i] = 1 from rfl,
      Nat.cast_one, he] using
      cutoffBlock_word_le (yAct S) B hd hj [some i] (by simp [parabolicOrder]) ht x
  calc
    _ ≤ ∑ _ : Fin 2, D * q j * t ^ (ζ / 2) := Finset.sum_le_sum fun i _ => hi i
    _ = (2 * (D * q j)) * t ^ (ζ / 2) := by simp only [Fin.sum_univ_two]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hcoef j).2 (Real.rpow_nonneg ht.1.le _)

/-- Internal. At fixed cutoff, a finite linear-block solution norm gives a common
summable majorant for the values and first derivatives with no singular time weight. -/
theorem cutoff_linear_block_majorant (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T α : ℝ} (J : ℕ)
    (g : ℕ → ℝ → Torus2 → Y) (hcap : ∀ j > J, g j = 0)
    (hg : solNorm (yAct S) B T α 0 g < ⊤) :
    ∃ a : ℕ → ℝ, Summable a ∧ (∀ j, 0 ≤ a j) ∧
      ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
        ‖g j t x‖ ≤ a j ∧ (∑ i : Fin 2, ‖linDeriv S B g i j t x‖) ≤ a j := by
  let A := (solNorm (yAct S) B T α 0 g).toReal
  let a (j : ℕ) := if j ≤ J then
    A * ((2 : ℝ) ^ (-α)) ^ j + 2 * (A * ((2 : ℝ) ^ (-α + 1)) ^ j) else 0
  refine ⟨a, ?_, fun j => ?_, ?_⟩
  · refine summable_of_ne_finset_zero (s := Finset.range (J + 1)) fun j hj => ?_
    simp [a, show ¬ j ≤ J by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj]
  · dsimp [a, A]
    split <;> positivity
  intro j hj t ht x
  by_cases h : j ≤ J
  · have hb : ‖g j t x‖ ≤ A * ((2 : ℝ) ^ (-α)) ^ j := by
      simpa only [spaceTimeDerivativeWord, show parabolicOrder [] = 0 from rfl,
        Nat.cast_zero, add_zero, zero_div, Real.rpow_zero, mul_one] using
        cutoffBlock_word_le (yAct S) B hg hj [] (by decide) ht x
    have hi (i : Fin 2) : ‖linDeriv S B g i j t x‖ ≤ A * ((2 : ℝ) ^ (-α + 1)) ^ j := by
      simpa only [linDeriv, spaceTimeDerivativeWord, show parabolicOrder [some i] = 1 from rfl,
        Nat.cast_one, zero_div, Real.rpow_zero, mul_one] using
        cutoffBlock_word_le (yAct S) B hg hj [some i] (by simp [parabolicOrder]) ht x
    dsimp only [a]
    rw [ite_eq_left h]
    refine ⟨hb.trans (le_add_of_nonneg_right (by positivity)), ?_⟩
    calc
      _ ≤ ∑ _ : Fin 2, A * ((2 : ℝ) ^ (-α + 1)) ^ j := Finset.sum_le_sum fun i _ => hi i
      _ = 2 * (A * ((2 : ℝ) ^ (-α + 1)) ^ j) := by simp only [Fin.sum_univ_two]; ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · have he := hcap j (lt_of_not_ge h)
    simp [a, h, linDeriv, he, covD, torusPartial]

/-- Internal. The capped enhanced linear sequence is identically zero above the cutoff. -/
theorem cutoff_linear_zero_above (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (ϰ T : ℝ) (K : OperatorKernel Y) (χ ρ : ℝ → ℝ) (m : ℕ) (input : EnhancedAnsatz 𝔤 V)
    {j : ℕ} (hj : m + 1 < j) :
    (makeEnhancedData S B ϰ T K χ ρ m input).ansatz.linear j = 0 := by
  funext t x
  simp [makeEnhancedData, EnhancedAnsatz.linear, not_le.mpr hj]

local notation "AdmissibleScale" T => {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}

/-- Internal. Absolute convergence and the sums of one block sequence and its first jet. -/
@[expose] def CutoffBlockSeries (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T : ℝ) (F : ℕ → ℝ → Torus2 → Y) (f : ℝ → Torus2 → Y) : Prop :=
  ∀ t ∈ Ioc 0 T, ∀ x, let v := fun j : AdmissibleScale T => F j t x
    let d := fun (j : AdmissibleScale T) i => covD (yAct S) (B t) i (F j t) x
    Summable (fun j => ‖v j‖) ∧ Summable (fun j => ‖d j‖) ∧ HasSum v (f t x) ∧
      HasSum d (fun i => covD (yAct S) (B t) i (f t) x)

/-- Internal. Positive decay in the value and first-derivative norms yields absolute
convergence of the block series and identifies its sum with the covariant first jet. -/
theorem cutoff_blockSeries_of_solNorm (S : YMHSetting n 𝔤 V)
    {T α : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hα : 0 < α) {F : ℕ → ℝ → Torus2 → Y}
    (hv : solNorm (yAct S) B T α (-1 / 8) F < ⊤)
    (hd : solNorm (yAct S) B T (1 + α) (-11 / 8) F < ⊤) :
    CutoffBlockSeries S B T F (blockSum T F) := by
  obtain ⟨a, ha, h₀, hb⟩ := cutoff_block_majorant_of_solNorm S B hα F hv hd
  obtain ⟨_, hJet⟩ := cutoff_firstJet_blockSum_of_solNorm S hB hα (by linarith)
    (by norm_num) (by norm_num) hv hd
  intro t ht x v d
  have hval : Summable (fun j => ‖v j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => (hb j j.property t ht x).1)
      ((ha.subtype (fun j => lowDyadicScale T ≤ (2 : ℝ) ^ j)).mul_right _)
  have hDer (j : AdmissibleScale T) : ‖d j‖ ≤ a j * t ^ ((-11 / 8 : ℝ) / 2) :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg (h₀ j) (Real.rpow_nonneg ht.1.le _))).2
      (fun i => (Finset.single_le_sum (f := fun k => ‖d j k‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans (hb j j.property t ht x).2)
  exact ⟨hval, Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hDer
      ((ha.subtype _).mul_right _), hval.of_norm.hasSum,
    Pi.hasSum.mpr (hJet ⟨t, ht⟩ x).2⟩

private theorem cutoff_hasSum_cap {E : Type*} [NormedAddCommGroup E] {T : ℝ} {J : ℕ}
    (v : ℕ → E) (hv : ∀ j, J < j → v j = 0) :
    HasSum (fun j : AdmissibleScale T => v j) (∑ j ∈ cappedScales T J, v j) := by
  let cap := cappedScales T J
  let e : cap ↪ AdmissibleScale T :=
    ⟨fun j => ⟨j.1, (Finset.mem_filter.mp j.property).2⟩,
      fun _ _ h => Subtype.ext (congrArg (fun j : AdmissibleScale T => j.1) h)⟩
  let s := cap.attach.map e
  have hout (j : AdmissibleScale T) (hj : j ∉ s) : J < j.1 := by
    by_contra! h
    apply hj
    have hj' : j.1 ∈ cap :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h), j.property⟩
    exact Finset.mem_map.mpr ⟨⟨j.1, hj'⟩, Finset.mem_attach _ _, rfl⟩
  have h : HasSum (fun j : AdmissibleScale T => v j) (∑ j ∈ s, v j) :=
    hasSum_sum_of_ne_finset_zero (fun j hj => hv j (hout j hj))
  rw [Finset.sum_map] at h
  change HasSum (fun j : AdmissibleScale T => v j) (∑ j ∈ cap.attach, v j) at h
  exact (Finset.sum_attach cap v) ▸ h

/-- Internal. The capped value and derivative series reduce to finite sums. -/
theorem cutoff_cappedBlockSeries (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    {T : ℝ} (J : ℕ) (g : ℕ → ℝ → Torus2 → Y) (hcap : ∀ j, J < j → g j = 0)
    (hg : ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → IsParabolicC10On (yAct S) B T (g j)) :
    CutoffBlockSeries S B T g (linSum T J g) := by
  let cap := cappedScales T J
  intro t ht x v d
  have hv (j : ℕ) (hj : J < j) : g j t x = 0 := by rw [hcap j hj]; rfl
  have hd (j : ℕ) (hj : J < j) (i : Fin 2) : covD (yAct S) (B t) i (g j t) x = 0 := by
    rw [hcap j hj]
    simp [covD, torusPartial]
  have hvn (j : ℕ) (hj : J < j) : ‖g j t x‖ = 0 := by rw [hv j hj, norm_zero]
  have hdn (j : ℕ) (hj : J < j) : ‖fun i => covD (yAct S) (B t) i (g j t) x‖ = 0 := by
    rw [show (fun i => covD (yAct S) (B t) i (g j t) x) = 0 from funext (hd j hj), norm_zero]
  refine ⟨(cutoff_hasSum_cap (T := T) _ hvn).summable,
    (cutoff_hasSum_cap (T := T) _ hdn).summable, cutoff_hasSum_cap _ hv,
    Pi.hasSum.mpr fun i => ?_⟩
  have hL : linSum T J g = ∑ j ∈ cap, g j := by
    funext s y
    simp only [linSum, cap, Finset.sum_apply]
  have he : covD (yAct S) (B t) i (linSum T J g t) x =
      ∑ j ∈ cap, covD (yAct S) (B t) i (g j t) x := by
    rw [hL]
    simpa only [spaceTimeDerivativeWord, Finset.sum_apply] using congrFun
      (spaceTimeDerivativeWord_finset_sum cap (fun j hj => hg j (Finset.mem_filter.mp hj).2)
        (w := [some i]) (by simp [parabolicOrder]) t ht) x
  exact he.symm ▸ cutoff_hasSum_cap _ (fun j hj => hd j hj i)

/-- Internal. The capped linear sum and the reconstructed block field have a common
continuous first jet and satisfy the summed value and derivative bounds. -/
theorem cutoff_recombined_firstJet_majorant (S : YMHSetting n 𝔤 V)
    {T α γ : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (J₀ : ℕ) (g W : ℕ → ℝ → Torus2 → Y) (hα : 0 < α)
    (hg : solNorm (yAct S) B T γ 0 g < ⊤)
    (hv : solNorm (yAct S) B T α (-1 / 8) W < ⊤)
    (hd : solNorm (yAct S) B T (1 + α) (-11 / 8) W < ⊤)
    (a : ℕ → ℝ) (ha : Summable a) (ha₀ : ∀ j, 0 ≤ a j)
    (hcoeff : ∀ F ∈ [g, W], ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j →
      ∀ t ∈ Ioc 0 T, ∀ x : Torus2, ‖F j t x‖ ≤ a j * t ^ (-(1 / 16 : ℝ)) ∧
        (∑ i : Fin 2, ‖covD (yAct S) (B t) i (F j t) x‖) ≤ a j * t ^ (-(11 / 16 : ℝ))) :
    let U := fun t x => linSum T J₀ g t x + blockSum T W t x
    ∃ M : ℝ, 0 ≤ M ∧ ∀ F ∈ [linSum T J₀ g, blockSum T W, U],
      (∃ J : C(Ioc (0 : ℝ) T, torusC1Submodule Y),
        ∀ (t : Ioc (0 : ℝ) T) x, (J t).1.1 x = F t x) ∧
      ∀ t ∈ Ioc 0 T, ∀ x : Torus2, ‖F t x‖ ≤ M * t ^ (-(1 / 16 : ℝ)) ∧
        ∀ i : Fin 2, ‖covD (yAct S) (B t) i (F t) x‖ ≤ M * t ^ (-(11 / 16 : ℝ)) := by
  intro U
  let Scale := {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}
  let L := linSum T J₀ g
  let cap := cappedScales T J₀
  let A₀ := ∑ j ∈ cap, a j
  let A₁ := ∑' j : Scale, a j
  have ha₁ : Summable (fun j : Scale => a j) := ha.subtype _
  have hadm {j : ℕ} (hj : j ∈ cap) : lowDyadicScale T ≤ (2 : ℝ) ^ j :=
    (Finset.mem_filter.mp hj).2
  have hgPar (j : ℕ) (hj : j ∈ cap) : IsParabolicC10On (yAct S) B T (g j) :=
    isParabolicC10On_of_solBlockNorm_ne_top
      (((solNorm_le_iff γ 0 _).1 le_rfl j (hadm hj)).trans_lt hg).ne
  have hL : L = ∑ j ∈ cap, g j := by
    funext s x
    simp only [L, cap, linSum, Finset.sum_apply]
  obtain ⟨Jg, hJg⟩ := cutoff_firstJet_of_parabolic S hB
    (F := L) (by rw [hL]; exact IsParabolicC10On.finset_sum cap hgPar)
  obtain ⟨Jw, hJw⟩ := cutoff_firstJet_blockSum_of_solNorm S hB hα
    (by linarith) (by norm_num) (by norm_num) hv hd
  have hDer {t : ℝ} (ht : t ∈ Ioc 0 T) (i : Fin 2) (x : Torus2) :
      covD (yAct S) (B t) i (L t) x =
        ∑ j ∈ cap, covD (yAct S) (B t) i (g j t) x := by
    rw [hL]
    simpa only [spaceTimeDerivativeWord, Finset.sum_apply] using congrFun
      (spaceTimeDerivativeWord_finset_sum cap hgPar (w := [some i])
        (by simp [parabolicOrder]) t ht) x
  have hσ {f : Scale → Y} {x : Y} {r : ℝ} (hf : HasSum f x)
      (hb : ∀ j, ‖f j‖ ≤ a j * r) : ‖x‖ ≤ A₁ * r := by
    have hs := ha₁.mul_right r
    rw [← hf.tsum_eq, ← ha₁.tsum_mul_right r]
    exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hs)).trans
      (Summable.tsum_le_tsum hb (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hs) hs)
  have h₀ : 0 ≤ A₀ := Finset.sum_nonneg fun j _ => ha₀ j
  have h₁ : 0 ≤ A₁ := tsum_nonneg fun j => ha₀ j
  refine ⟨A₀ + A₁, add_nonneg h₀ h₁, fun F hF => ⟨?_, fun t ht x => ?_⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl
    · exact ⟨Jg, hJg⟩
    · exact ⟨Jw, fun t x => (hJw t x).1⟩
    · refine ⟨Jg + Jw, fun t x => ?_⟩
      change (Jg t).1.1 x + (Jw t).1.1 x = L t x + blockSum T W t x
      rw [hJg, (hJw t x).1]
  have hβ (F : ℕ → ℝ → Torus2 → Y) (hF : F ∈ [g, W]) (i : Fin 2) (j : ℕ)
      (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j) :
      ‖covD (yAct S) (B t) i (F j t) x‖ ≤ a j * t ^ (-(11 / 16 : ℝ)) :=
    (Finset.single_le_sum (f := fun k => ‖covD (yAct S) (B t) k (F j t) x‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans (hcoeff F hF j hj t ht x).2
  have hvL : ‖L t x‖ ≤ A₀ * t ^ (-(1 / 16 : ℝ)) := by
    change ‖∑ j ∈ cap, g j t x‖ ≤ _
    rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj =>
      (hcoeff g (by simp) j (hadm hj) t ht x).1)
  have hdL (i : Fin 2) : ‖covD (yAct S) (B t) i (L t) x‖ ≤ A₀ * t ^ (-(11 / 16 : ℝ)) := by
    rw [hDer ht, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => hβ g (by simp) i j (hadm hj))
  have hvW : ‖blockSum T W t x‖ ≤ A₁ * t ^ (-(1 / 16 : ℝ)) :=
    by
      have hF (j : Scale) := (hcoeff W (by simp) j j.property t ht x).1
      exact hσ ((ha₁.mul_right _).of_norm_bounded hF).hasSum hF
  have hdW (i : Fin 2) :
      ‖covD (yAct S) (B t) i (blockSum T W t) x‖ ≤ A₁ * t ^ (-(11 / 16 : ℝ)) :=
    hσ ((hJw ⟨t, ht⟩ x).2 i) (fun j => hβ W (by simp) i j j.property)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  have hA {β : ℝ} : A₀ * t ^ β ≤ (A₀ + A₁) * t ^ β :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h₁) (Real.rpow_nonneg ht.1.le _)
  have hB' {β : ℝ} : A₁ * t ^ β ≤ (A₀ + A₁) * t ^ β :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left h₀) (Real.rpow_nonneg ht.1.le _)
  rcases hF with rfl | rfl | rfl
  · exact ⟨hvL.trans hA, fun i => (hdL i).trans hA⟩
  · exact ⟨hvW.trans hB', fun i => (hdW i).trans hB'⟩
  · have hLval : (Jg ⟨t, ht⟩).1.1 = L t := funext (hJg ⟨t, ht⟩)
    have hWval : (Jw ⟨t, ht⟩).1.1 = blockSum T W t := funext fun y => (hJw ⟨t, ht⟩ y).1
    have hdiffL : Differentiable ℝ (L t ∘ torusProj) := by
      rw [← hLval]
      exact fun z => ((Jg ⟨t, ht⟩).2 z).differentiableAt
    have hdiffW : Differentiable ℝ (blockSum T W t ∘ torusProj) := by
      rw [← hWval]
      exact fun z => ((Jw ⟨t, ht⟩).2 z).differentiableAt
    refine ⟨(norm_add_le _ _).trans ((add_le_add hvL hvW).trans_eq (add_mul _ _ _).symm),
      fun i => ?_⟩
    change ‖covD (yAct S) (B t) i (fun y => L t y + blockSum T W t y) x‖ ≤ _
    rw [covD_add_of_differentiable _ _ hdiffL hdiffW]
    exact (norm_add_le _ _).trans ((add_le_add (hdL i) (hdW i)).trans_eq (add_mul _ _ _).symm)

/-- Internal. A continuous first jet supplies joint continuity of the field and its
covariant derivatives and differentiability along each torus coordinate. -/
theorem cutoff_firstJet_evaluation (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 T) B) {U : ℝ → Torus2 → Y}
    (J : C(Ioc (0 : ℝ) T, torusC1Submodule Y))
    (hJ : ∀ (t : Ioc (0 : ℝ) T) x, (J t).1.1 x = U t x) :
    ContinuousOn (Function.uncurry U) (Ioc 0 T ×ˢ univ) ∧
      (∀ i : Fin 2, ContinuousOn (fun z : ℝ × Torus2 => covD (yAct S) (B z.1) i (U z.1) z.2)
        (Ioc 0 T ×ˢ univ)) ∧
      ∀ t ∈ Ioc 0 T, ∀ (x : Torus2) (i : Fin 2), DifferentiableAt ℝ
        (fun r : ℝ => U t (x + Pi.single i (r : AddCircle (2 * Real.pi)))) 0 := by
  let I := Ioc (0 : ℝ) T
  let D := I ×ˢ (univ : Set Torus2)
  let time (z : D) : I := ⟨z.1.1, z.property.1⟩
  have htime : Continuous time :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hspace : Continuous (fun z : D => z.1.2) := continuous_snd.comp continuous_subtype_val
  have hJt := (continuous_subtype_val.comp J.continuous).comp htime
  have hv : ContinuousOn (Function.uncurry U) D := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_eval.comp (hJt.fst.prodMk hspace)).congr (fun z => hJ (time z) z.1.2)
  have hpart (i : Fin 2) :
      ContinuousOn (fun z : ℝ × Torus2 => torusPartial i (U z.1) z.2) D := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have he := (continuous_eval.comp (hJt.snd.prodMk hspace)).clm_apply
      (continuous_const (y := Pi.single i (1 : ℝ)))
    refine he.congr fun z => ?_
    change (J (time z)).1.2 z.1.2 (Pi.single i 1) = torusPartial i (U z.1.1) z.1.2
    rw [← torusPartial_eq_torusC1Submodule_snd, show (J (time z)).1.1 = U z.1.1 from
      funext (hJ (time z))]
  have hBc : ContinuousOn (Function.uncurry B) D :=
    continuousOn_torus_slab_of_lift hB.1.continuousOn
  refine ⟨hv, fun i => ?_, fun t ht x i => ?_⟩
  · have hBi := (PiLp.continuous_apply 2 (fun _ : Fin 2 => 𝔤) i).comp_continuousOn hBc
    have ha := ((yAct S).toContinuousBilinearMap.continuous.comp_continuousOn hBi).clm_apply hv
    simpa only [covD, Pi.add_def, Function.comp_apply, Function.uncurry,
      LinearMap.toContinuousBilinearMap_apply] using (hpart i).add ha
  · obtain ⟨y, rfl⟩ := torusProj_surjective x
    have hd : Differentiable ℝ (U t ∘ torusProj) := by
      rw [← show (J ⟨t, ht⟩).1.1 = U t from funext (hJ ⟨t, ht⟩)]
      exact fun z => ((J ⟨t, ht⟩).2 z).differentiableAt
    have he (r : ℝ) : torusProj (y + r • Pi.single i 1) =
        torusProj y + Pi.single i (r : AddCircle (2 * Real.pi)) := by
      ext j
      by_cases hij : j = i
      · subst j
        simp [torusProj]
      · simp [torusProj, hij]
    have hmap : Differentiable ℝ (fun r : ℝ => y + r • Pi.single i (1 : ℝ)) :=
      (differentiable_const y).add (differentiable_id.smul_const _)
    simpa only [Function.comp_def, he] using (hd.comp hmap).differentiableAt (x := 0)

end FixedPointBounds

end YangMillsGlobal.Proofs

end
