/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicDuhamel
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.YKernel
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Params.RoughDataWeightOf
public import YangMillsGlobal.Heat.KernelCurvatureDifference
public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel

import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CurvatureKernelWordEvolution
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.LocalTheory.ShortLagCurvature
import YangMillsGlobal.LocalTheory.WeightedSpaces
import YangMillsGlobal.YMFlow.Bracket

/-!
# Provider for the frozen anchor `duhamel_approximation_no_F_v1`

This module proves the anchor via `YangMillsGlobal.Proofs.Section8.duhamel_approximation_no_F`.
This provider is quarantined while the anchor is `DRAFT_SORRY`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace YangMillsGlobal.Proofs.Section8

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem continuousOn_fundamentalSol_source
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : ℝ → (Torus2 → E) → Torus2 → E} {T t : ℝ} (ht : t ≤ T)
    {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hK : IsFundamentalSolOn L T K)
    (x : Torus2) :
    ContinuousOn (fun z : ℝ × Torus2 => K z.1 z.2 t x) (Ioo 0 t ×ˢ univ) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have hLift : ContinuousOn
      (fun z : ℝ × (Fin 2 → ℝ) => K z.1 (torusProj z.2) t (torusProj ξ))
      (Ioo 0 t ×ˢ univ) :=
    hK.1.continuousOn.comp (continuous_fst.prodMk
      (continuous_snd.prodMk (continuous_const.prodMk continuous_const))).continuousOn
      (fun _ hz => ⟨hz.1.1, hz.1.2, ht⟩)
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_torusLift_slab (f := fun s y => K s y t (torusProj ξ)) hLift).comp
    (((continuous_fst.comp continuous_subtype_val).subtype_mk (fun z => z.property.1)).prodMk
      (continuous_snd.comp continuous_subtype_val))

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem continuousOn_yEndSum {X : Type*} [TopologicalSpace X] {D : Set X}
    {f : X → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤} {g : X → V →L[ℝ] V}
    (hf : ContinuousOn f D) (hg : ContinuousOn g D) :
    ContinuousOn (fun z => yEndSum (f z) (g z)) D := by
  let P := WithLp.prodContinuousLinearEquiv 2 ℝ (OneFormVal 𝔤) V
  change ContinuousOn (fun z => P.symm.toContinuousLinearMap.comp
    (((f z).prodMap (g z)).comp P.toContinuousLinearMap)) D
  exact continuousOn_const.clm_comp
    ((ContinuousOn.prod_mapL ℝ hf hg).clm_comp continuousOn_const)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem norm_yEndSum_le_max
    (a : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) (b : V →L[ℝ] V) :
    ‖yEndSum a b‖ ≤ max ‖a‖ ‖b‖ := by
  let M := max ‖a‖ ‖b‖
  have hM : 0 ≤ M := (norm_nonneg a).trans (le_max_left _ _)
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro z
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg z))).mp
  have hValue : ‖yEndSum a b z‖ ^ 2 = ‖a z.fst‖ ^ 2 + ‖b z.snd‖ ^ 2 := by
    change ‖WithLp.toLp 2 (a z.fst, b z.snd)‖ ^ 2 = _
    exact WithLp.prod_norm_sq_eq_of_L2 _
  rw [hValue, mul_pow, WithLp.prod_norm_sq_eq_of_L2 z, mul_add, ← mul_pow, ← mul_pow]
  refine add_le_add ?_ ?_ <;> apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  · exact (a.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact (b.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem yEndSum_sub_same
    (a a' : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) (b : V →L[ℝ] V) :
    yEndSum a b - yEndSum a' b = yEndSum (a - a') (0 : V →L[ℝ] V) := by
  apply ContinuousLinearMap.ext
  intro z
  change WithLp.toLp 2 (a z.fst, b z.snd) - WithLp.toLp 2 (a' z.fst, b z.snd) =
    WithLp.toLp 2 (a z.fst - a' z.fst, (0 : V))
  rw [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self]

/-- TeX L8221–8234 and L10295–10301. Identify the curvature-free one-form
kernel by uniqueness, apply the zeroth-order difference estimate, and cancel
the common matter block. Retain bounds for the two individual rows. -/
theorem duhamel_noF_kernel_rows_internal
    (S : YMHSetting n 𝔤 V) {C C₀ ϰ T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    {q p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hC₀ : 2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    (hB : IsYMFlowOn S (Ioc 0 T) B) (hq : IsCovHeatKernelCurv S S.bracket T B q)
    (hp' : IsCovHeatKernel (oneFormAct S.bracket) T B p')
    (hp : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p)
    {t : ℝ} (ht : t ≤ T) (x : Torus2) :
    let F := fun K z => K z.1 z.2 t x
    let D := Ioo (0 : ℝ) t ×ˢ (univ : Set Torus2)
    let a := (1 - roughDataWeightOf ϰ) / 2
    let Λ := lossFactor S C₀ ϰ T B
    let A := ENNReal.ofReal C * ENNReal.ofReal (T ^ (-a)) * Λ
    (∀ s ∈ Ioo 0 t,
      let I := ∫ r in s..t, curvatureKernelPotentialSup S S.bracket B r
      ENNReal.ofReal (I * Real.exp I) ≤ A * ENNReal.ofReal ((t - s) ^ a)) →
    ContinuousOn (F (yKernel q p)) D ∧ ContinuousOn (F (yKernel p' p)) D ∧
      ∀ z ∈ D,
        let H := torusHeatKernel (t - z.1) (x - z.2)
        ENNReal.ofReal ‖F (yKernel q p) z‖ ≤ Λ * ENNReal.ofReal H ∧
        ENNReal.ofReal ‖F (yKernel p' p) z‖ ≤ Λ * ENNReal.ofReal H ∧
        ENNReal.ofReal ‖F (yKernel q p) z - F (yKernel p' p) z‖ ≤
          A * ENNReal.ofReal ((t - z.1) ^ a * H) := by
  intro F D a Λ A hPotential
  have hpCont := continuousOn_fundamentalSol_source ht
    (show IsFundamentalSolOn _ T p from hp) x
  have hp'Cont := continuousOn_fundamentalSol_source ht
    (show IsFundamentalSolOn _ T p' from hp') x
  have hqCont := continuousOn_fundamentalSol_source ht
    (show IsFundamentalSolOn _ T q from hq) x
  refine ⟨continuousOn_yEndSum hqCont hpCont, continuousOn_yEndSum hp'Cont hpCont, ?_⟩
  -- The loss bounds the Gronwall factor on the full window.
  have hc : 0 ≤ 2 * ‖S.bracket.toContinuousBilinearMap‖ :=
    mul_nonneg zero_le_two (ContinuousLinearMap.opNorm_nonneg _)
  let G := fun r => curvature S (B r)
  have hGr : gronwallFactor C₀ G 0 T ≤ Λ := by
    dsimp only [Λ]
    rw [lossFactor, add_assoc]
    exact le_mul_of_one_le_right zero_le (one_le_pow₀ le_self_add)
  have hΛ : 1 ≤ Λ := (one_le_gronwallFactor (hc.trans hC₀) G 0 T).trans hGr
  have hSkew := Proofs.oneFormAct_skew S.bracket S.inner_bracket_left
  obtain ⟨⟨b, hb⟩, -⟩ := exists_isCovHeatKernel_bracket_and_unique_on S hB
  have hDiag := isCovHeatKernel_oneFormAct_oneFormDiagonalKernel S hb
  have hUnique := (exists_isCovHeatKernel_and_unique_on_of_smooth_skewAction
    (oneFormAct S.bracket) hSkew hB.1).2
  rintro ⟨s, y⟩ hz
  intro H
  have hs : s ∈ Ioo (0 : ℝ) t := hz.1
  have hH : 0 < H := torusHeatKernel_pos (sub_pos.mpr hs.2) _
  have hSmooth : ∀ r ∈ Ioo s t, ContDiff ℝ 1 (B r ∘ torusProj) :=
    fun r hr => contDiff_torusLift_slice (hB.1.of_le (by simp))
      ⟨hs.1.trans hr.1, hr.2.le.trans ht⟩
  have hFlat : ENNReal.ofReal H ≤ Λ * ENNReal.ofReal H := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hΛ (show 0 ≤ ENNReal.ofReal H from zero_le)
  have hpBound : ENNReal.ofReal ‖p s y t x‖ ≤ Λ * ENNReal.ofReal H :=
    (ENNReal.ofReal_le_ofReal (norm_isCovHeatKernel_le_torusHeatKernel_of_skew
      _ S.inner_rhoStar_left hp hs.1 hs.2 ht hSmooth y x)).trans hFlat
  have hp'Bound : ENNReal.ofReal ‖p' s y t x‖ ≤ Λ * ENNReal.ofReal H :=
    (ENNReal.ofReal_le_ofReal (norm_isCovHeatKernel_le_torusHeatKernel_of_skew
      _ hSkew hp' hs.1 hs.2 ht hSmooth y x)).trans hFlat
  have hExp := (ofReal_exp_curvature01_le_gronwallFactor S B hc hs.2.le).trans
    ((gronwallFactor_mono_const hC₀ G s t).trans
      ((gronwallFactor_mono_interval (hc.trans hC₀) G hs.1.le ht).trans hGr))
  have hqBound : ENNReal.ofReal ‖q s y t x‖ ≤ Λ * ENNReal.ofReal H := by
    calc
      _ ≤ ENNReal.ofReal (Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
          (∫ r in s..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖)) * H) :=
        ENNReal.ofReal_le_ofReal
          (norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel S hB hq hs.1 hs.2 ht y x)
      _ ≤ Λ * ENNReal.ofReal H := by
        rw [ENNReal.ofReal_mul' hH.le]
        exact mul_le_mul_of_nonneg_right hExp zero_le
  refine ⟨?_, ?_, ?_⟩
  · refine (ENNReal.ofReal_le_ofReal (norm_yEndSum_le_max _ _)).trans ?_
    rw [ENNReal.ofReal_max]
    exact max_le hqBound hpBound
  · refine (ENNReal.ofReal_le_ofReal (norm_yEndSum_le_max _ _)).trans ?_
    rw [ENNReal.ofReal_max]
    exact max_le hp'Bound hpBound
  -- Only the one-form block survives subtraction.
  have hIdentify : p' s y t x = oneFormHeatKernel (b s y t x) := by
    rw [hUnique _ _ hp' hDiag s y t x hs.1 hs.2 ht]
    rfl
  let I := ∫ r in s..t, curvatureKernelPotentialSup S S.bracket B r
  have hDifference : ‖q s y t x - p' s y t x‖ ≤ I * Real.exp I * H := by
    rw [hIdentify]
    exact norm_isCovHeatKernelCurv_sub_oneFormHeatKernel_le S S.bracket S.inner_bracket_left
      hs.1 hs.2 ht hB hb hq y x
  change ENNReal.ofReal ‖yEndSum (q s y t x) (p s y t x) -
    yEndSum (p' s y t x) (p s y t x)‖ ≤ A * ENNReal.ofReal ((t - s) ^ a * H)
  rw [yEndSum_sub_same]
  calc
    _ ≤ ENNReal.ofReal ‖q s y t x - p' s y t x‖ := by
      apply ENNReal.ofReal_le_ofReal
      have hNorm := norm_yEndSum_le_max (q s y t x - p' s y t x) (0 : V →L[ℝ] V)
      rwa [norm_zero, max_eq_left (ContinuousLinearMap.opNorm_nonneg _)] at hNorm
    _ ≤ ENNReal.ofReal (I * Real.exp I * H) := ENNReal.ofReal_le_ofReal hDifference
    _ = ENNReal.ofReal (I * Real.exp I) * ENNReal.ofReal H := ENNReal.ofReal_mul' hH.le
    _ ≤ (A * ENNReal.ofReal ((t - s) ^ a)) * ENNReal.ofReal H :=
      mul_le_mul_of_nonneg_right (hPotential s hs) zero_le
    _ = A * ENNReal.ofReal ((t - s) ^ a * H) := by
      rw [mul_assoc, ← ENNReal.ofReal_mul' hH.le]

/-- TeX L7887–7893 and L10303–10307. For a finite weighted input norm, dominate
each row at exponent zero before taking the difference of the integrals. Use
the weighted scalar integral to estimate the difference. -/
theorem weighted_dyadicDuhamel_sub_of_row_bounds_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {η a N t T W : ℝ} (ht : t ∈ Ioc 0 T)
    {K₀ K₁ : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (φ : ℝ → Torus2 → E) (x : Torus2) {A M : ℝ≥0∞} (hA : A < ⊤) (hM : M < ⊤) :
    let D := Ioo (0 : ℝ) t ×ˢ (univ : Set Torus2)
    let F := fun K (z : ℝ × Torus2) => K z.1 z.2 t x
    let g := fun a (z : ℝ × Torus2) =>
      dyadicCutoffN χ N (t - z.1) * z.1 ^ (η / 2) *
        (t - z.1) ^ a * torusHeatKernel (t - z.1) (x - z.2)
    let U := eLpNorm (fun z : ℝ × Torus2 => z.1 ^ (-η / 2) • φ z.1 z.2) ⊤
      ((volume.restrict (Ioc (0 : ℝ) T)).prod volume)
    U < ⊤ →
    IntegrableOn (g 0) D →
    IntegrableOn (g a) D →
    t ^ (-η / 2) * (∫ z in D, g a z) ≤ W →
    ContinuousOn (F K₀) D → ContinuousOn (F K₁) D →
    (∀ z ∈ D,
      let H := torusHeatKernel (t - z.1) (x - z.2)
      ENNReal.ofReal ‖F K₀ z‖ ≤ M * ENNReal.ofReal H ∧
      ENNReal.ofReal ‖F K₁ z‖ ≤ M * ENNReal.ofReal H ∧
      ENNReal.ofReal ‖F K₀ z - F K₁ z‖ ≤ A * ENNReal.ofReal ((t - z.1) ^ a * H)) →
    ENNReal.ofReal (t ^ (-η / 2)) *
      ‖dyadicDuhamel K₀ χ N φ t x - dyadicDuhamel K₁ χ N φ t x‖ₑ ≤
      A * ENNReal.ofReal W * U := by
  intro D F g U hU hg₀ hga hWindow hK₀ hK₁ hRows
  let μ := (volume : Measure (ℝ × Torus2)).restrict D
  let μT := ((volume : Measure ℝ).restrict (Ioc 0 T)).prod (volume : Measure Torus2)
  let ψ (z : ℝ × Torus2) := z.1 ^ (-η / 2) • φ z.1 z.2
  let c (z : ℝ × Torus2) := dyadicCutoffN χ N (t - z.1)
  let J (L : ℝ × Torus2 → E →L[ℝ] E) (z : ℝ × Torus2) := c z • L z (φ z.1 z.2)
  have hD : MeasurableSet D := measurableSet_Ioo.prod MeasurableSet.univ
  have hμ : μ ≤ μT := by
    have hSubset : D ⊆ Ioc (0 : ℝ) T ×ˢ (univ : Set Torus2) :=
      fun _ hz => ⟨⟨hz.1.1, hz.1.2.le.trans ht.2⟩, hz.2⟩
    dsimp only [μ, μT]
    rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
    exact Measure.restrict_mono hSubset le_rfl
  have hψT : AEStronglyMeasurable ψ μT := aestronglyMeasurable_of_eLpNorm_ne_top hU.ne
  have hψBound : ∀ᵐ z ∂μ, ‖ψ z‖ ≤ U.toReal := by
    have hSup : eLpNormEssSup ψ μT = U := (eLpNorm_exponent_top hψT).symm
    filter_upwards [ae_mono hμ (enorm_ae_le_eLpNormEssSup ψ μT)] with z hz
    rw [hSup, ← ofReal_norm] at hz
    exact (ENNReal.ofReal_le_iff_le_toReal hU.ne).mp hz
  have hUnweight (z : ℝ × Torus2) (hz : z ∈ D) :
      z.1 ^ (η / 2) • ψ z = φ z.1 z.2 := by
    have hs : 0 < z.1 := hz.1.1
    dsimp only [ψ]
    rw [smul_smul, ← Real.rpow_add hs, show η / 2 + -η / 2 = 0 by ring,
      Real.rpow_zero, one_smul]
  have hφ : AEStronglyMeasurable (fun z : ℝ × Torus2 => φ z.1 z.2) μ := by
    have hWeight : ContinuousOn (fun z : ℝ × Torus2 => z.1 ^ (η / 2)) D :=
      continuous_fst.continuousOn.rpow_const
        (fun z hz => Or.inl (show 0 < z.1 from hz.1.1).ne')
    exact ((hWeight.aestronglyMeasurable hD).smul (hψT.mono_measure hμ)).congr
      ((ae_restrict_mem hD).mono fun z hz => hUnweight z hz)
  have hJMeas {L : ℝ × Torus2 → E →L[ℝ] E} (hL : ContinuousOn L D) :
      AEStronglyMeasurable (J L) μ := by
    have hc : Continuous c :=
      hχ.1.continuous.comp (continuous_const.mul (continuous_const.sub continuous_fst))
    have hEval := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E)).continuous
    exact hc.aestronglyMeasurable.smul
      (hEval.comp_aestronglyMeasurable ((hL.aestronglyMeasurable hD).prodMk hφ))
  -- Both the original rows and their difference use the same weighted input bound.
  have hDominate {L : ℝ × Torus2 → E →L[ℝ] E} {B : ℝ≥0∞} (hB : B < ⊤) (b : ℝ)
      (hL : ∀ z ∈ D, ENNReal.ofReal ‖L z‖ ≤ B *
        ENNReal.ofReal ((t - z.1) ^ b * torusHeatKernel (t - z.1) (x - z.2))) :
      ∀ᵐ z ∂μ, ‖J L z‖ ≤ (B.toReal * U.toReal) * g b z := by
    filter_upwards [ae_restrict_mem hD, hψBound] with z hz hψz
    have hs : 0 < z.1 := hz.1.1
    have hLag : 0 < t - z.1 := sub_pos.mpr hz.1.2
    have hc : 0 ≤ c z := (hχ.2.1 _ (mul_nonneg (sq_nonneg N) hLag.le)).1
    have hHeat : 0 ≤ (t - z.1) ^ b * torusHeatKernel (t - z.1) (x - z.2) :=
      mul_nonneg (Real.rpow_nonneg hLag.le _) (torusHeatKernel_pos hLag _).le
    have hNorm := (ENNReal.ofReal_le_iff_le_toReal
      (ENNReal.mul_ne_top hB.ne ENNReal.ofReal_ne_top)).mp (hL z hz)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hHeat] at hNorm
    calc
      ‖J L z‖ ≤ c z * (‖L z‖ * ‖φ z.1 z.2‖) := by
        dsimp only [J]
        rw [norm_smul, Real.norm_of_nonneg hc]
        exact mul_le_mul_of_nonneg_left ((L z).le_opNorm _) hc
      _ = c z * (‖L z‖ * (z.1 ^ (η / 2) * ‖ψ z‖)) := by
        rw [← hUnweight z hz, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.le _)]
      _ ≤ c z * ((B.toReal * ((t - z.1) ^ b * torusHeatKernel (t - z.1) (x - z.2))) *
          (z.1 ^ (η / 2) * U.toReal)) := by
        gcongr
      _ = _ := by
        change _ = (B.toReal * U.toReal) * (c z * z.1 ^ (η / 2) * (t - z.1) ^ b *
          torusHeatKernel (t - z.1) (x - z.2))
        ac_rfl
  have hIntegrable {L : ℝ × Torus2 → E →L[ℝ] E} (hL : ContinuousOn L D)
      (hBound : ∀ z ∈ D, ENNReal.ofReal ‖L z‖ ≤
        M * ENNReal.ofReal (torusHeatKernel (t - z.1) (x - z.2))) :
      Integrable (J L) μ :=
    (hg₀.const_mul (M.toReal * U.toReal)).mono' (hJMeas hL)
      (hDominate hM 0 fun z hz => by simpa only [Real.rpow_zero, one_mul] using hBound z hz)
  have hI₀ := hIntegrable hK₀ fun z hz => (hRows z hz).1
  have hI₁ := hIntegrable hK₁ fun z hz => (hRows z hz).2.1
  have hSub : J (F K₀ - F K₁) = (fun z => J (F K₀) z - J (F K₁) z) := by
    funext z
    simp only [J, Pi.sub_apply, sub_apply, smul_sub]
  have hInt := norm_integral_le_of_norm_le (hga.const_mul (A.toReal * U.toReal))
    (hDominate (L := F K₀ - F K₁) hA a fun z hz => (hRows z hz).2.2)
  rw [integral_const_mul] at hInt
  have hWeight : 0 ≤ t ^ (-η / 2) := Real.rpow_nonneg ht.1.le _
  have hWeighted : t ^ (-η / 2) * ‖∫ z, J (F K₀ - F K₁) z ∂μ‖ ≤
      (A.toReal * U.toReal) * W := calc
    _ ≤ t ^ (-η / 2) * ((A.toReal * U.toReal) * ∫ z, g a z ∂μ) :=
      mul_le_mul_of_nonneg_left hInt hWeight
    _ = (A.toReal * U.toReal) * (t ^ (-η / 2) * ∫ z, g a z ∂μ) := by ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left hWindow (mul_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg)
  change ENNReal.ofReal (t ^ (-η / 2)) *
    ‖(∫ z, J (F K₀) z ∂μ) - (∫ z, J (F K₁) z ∂μ)‖ₑ ≤ A * ENNReal.ofReal W * U
  rw [← integral_sub hI₀ hI₁, ← hSub, ← ofReal_norm, ← ENNReal.ofReal_mul hWeight]
  refine (ENNReal.ofReal_le_ofReal hWeighted).trans_eq ?_
  rw [ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hA.ne,
    ENNReal.ofReal_toReal hU.ne, mul_right_comm]

open Filter
open scoped NNReal Topology

/-- TeX L10288–10308. Combine the short-lag potential bound with scalar
kernel integration, then apply the assumed loss bound and take suprema. -/
theorem duhamel_approximation_no_F (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass, ∃ T₀ : ℝ, 0 < T₀ ∧
      ∀ η : ℝ, -2 < η → η ≤ 0 → ∃ C : ℝ,
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {q p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {j : ℕ}
          {φ : ℝ → Torus2 → NoiseSpace 𝔤 V},
          0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
          IsCovHeatKernelCurv S S.bracket T B q →
          IsCovHeatKernel (oneFormAct S.bracket) T B p' →
          IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
          lowDyadicScale T ≤ (2 : ℝ) ^ j →
          (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ENNReal.ofReal (t ^ (-η / 2)) *
              ‖dyadicDuhamel (yKernel q p) χ ((2 : ℝ) ^ j) φ t x -
                dyadicDuhamel (yKernel p' p) χ ((2 : ℝ) ^ j) φ t x‖ₑ) ≤
            ENNReal.ofReal C *
              ENNReal.ofReal (T ^ (-(1 - roughDataWeightOf ϰ) / 2 - deltaLossOf ϰ)) *
              ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-3 + roughDataWeightOf ϰ)) *
              eLpNorm (fun z : ℝ × Torus2 => z.1 ^ (-η / 2) • φ z.1 z.2) ⊤
                ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) := by
  let c := 2 * ‖S.bracket.toContinuousBilinearMap‖
  have hc : 0 ≤ c := by dsimp [c]; positivity
  filter_upwards [eventually_ge_atTop c] with C₀ hC₀
  have hsmall : ∀ᶠ v in 𝓝[>] (0 : ℝ), v < 1 / 2 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsmall, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ϰ hϰ hϰpos
  have hw : roughDataWeightOf ϰ ∈ Icc (0 : ℝ) 1 := by
    change 0 < ϰ at hϰpos
    unfold roughDataWeightOf kappaOf
    exact ⟨by positivity, (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hϰpos.le hϰ.le 64) (by norm_num)).trans (by norm_num)⟩
  let a := (1 - roughDataWeightOf ϰ) / 2
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hw.2) (by norm_num)
  intro χ hχ
  refine ⟨1 / 128, by norm_num, ?_⟩
  intro η hη _
  obtain ⟨C₁, hC₁, hlag⟩ := exists_shortLag_twoFormL1Linf_le_internal S
  obtain ⟨_, _, hwin₀⟩ := exists_integrableOn_weighted_dyadic_torusHeatKernel hη (a := 0) le_rfl
  obtain ⟨C₂, hC₂, hwin⟩ := exists_integrableOn_weighted_dyadic_torusHeatKernel hη ha
  let C₃ := C₁ * (1 + c)
  have hC₃ : 0 < C₃ := mul_pos hC₁ (add_pos_of_pos_of_nonneg one_pos hc)
  refine ⟨C₃ * C₂, ?_⟩
  intro T A₀ B q p' p j φ hT _ hFlow hΛ hq hp' hp _
  let N : ℝ := (2 : ℝ) ^ j
  have hN : 0 < N := by dsimp [N]; positivity
  let U := eLpNorm (fun z : ℝ × Torus2 => z.1 ^ (-η / 2) • φ z.1 z.2) ⊤
    ((volume.restrict (Ioc (0 : ℝ) T)).prod volume)
  change _ ≤ ENNReal.ofReal (C₃ * C₂) *
    ENNReal.ofReal (T ^ (-(1 - roughDataWeightOf ϰ) / 2 - deltaLossOf ϰ)) *
    ENNReal.ofReal (N ^ (-3 + roughDataWeightOf ϰ)) * U
  by_cases hU : U = ⊤
  · have hn : ENNReal.ofReal (C₃ * C₂) *
        ENNReal.ofReal (T ^ (-(1 - roughDataWeightOf ϰ) / 2 - deltaLossOf ϰ)) *
        ENNReal.ofReal (N ^ (-3 + roughDataWeightOf ϰ)) ≠ 0 := by
      positivity
    rw [hU, ENNReal.mul_top hn]
    exact le_top
  let Λ := lossFactor S C₀ ϰ T B
  have hΛfin : Λ < ⊤ := hΛ.trans_lt ENNReal.ofReal_lt_top
  let A := ENNReal.ofReal C₃ * ENNReal.ofReal (T ^ (-a)) * Λ
  have hAfin : A < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ENNReal.ofReal_lt_top) hΛfin
  refine iSup_le fun t => iSup_le fun ht => iSup_le fun x => ?_
  have hrows := duhamel_noF_kernel_rows_internal S (C := C₃) (ϰ := ϰ)
    hC₀ hFlow.2.1 hq hp' hp ht.2 x (fun s hs =>
      shortLag_curvaturePotential_loss_le_internal S hC₁ hC₀ hs.1 hs.2 ht.2
        (hlag hs.1.le hs.2 ht.2 hw hFlow.2.1))
  have hwin' := hwin hχ hN ht.1 x
  have hpoint := weighted_dyadicDuhamel_sub_of_row_bounds_internal hχ ht φ x
    (K₀ := yKernel q p) (K₁ := yKernel p' p) hAfin hΛfin
    (lt_top_iff_ne_top.mpr hU) (hwin₀ hχ hN ht.1 x).1 hwin'.1 hwin'.2
    hrows.1 hrows.2.1 hrows.2.2
  refine hpoint.trans ?_
  have he₁ : -a + -deltaLossOf ϰ = -(1 - roughDataWeightOf ϰ) / 2 - deltaLossOf ϰ := by
    dsimp [a]
    ring
  have he₂ : -2 - 2 * a = -3 + roughDataWeightOf ϰ := by dsimp [a]; ring
  calc
    A * ENNReal.ofReal (C₂ * N ^ (-2 - 2 * a)) * U ≤
        ENNReal.ofReal C₃ * ENNReal.ofReal (T ^ (-a)) *
          ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) *
          ENNReal.ofReal (C₂ * N ^ (-2 - 2 * a)) * U := by
      dsimp only [A, Λ]
      gcongr
    _ = _ := by
      rw [ENNReal.ofReal_mul hC₂.le, ENNReal.ofReal_mul hC₃.le, ← he₁, ← he₂,
        Real.rpow_add hT, ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _)]
      ac_rfl

end YangMillsGlobal.Proofs.Section8

end
