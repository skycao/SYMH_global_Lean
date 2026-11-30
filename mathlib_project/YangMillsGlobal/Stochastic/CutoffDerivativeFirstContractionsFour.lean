/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffDerivativeFirstContractionsThree

import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.ProjIcc
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.TimeReflectionCurvatureNorm
import YangMillsGlobal.LocalTheory.CurvaturePointwise
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.SpaceTimeWordCalculus
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.Stochastic.CylindricalKernelMeasurability
import YangMillsGlobal.Stochastic.CutoffLinearModSolNormTwo
import YangMillsGlobal.Stochastic.CutoffParaMeanDefectRate
import YangMillsGlobal.YMFlow.RoughComparison

/-! # The original copy order for the first–third contraction -/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace TensorProduct Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

variable {n : ℕ} {𝔤 V Ω : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y
local notation "Z" => ℝ × Torus2

/-- Internal. One tuple of the actual cubic tensor, before integrating in the copy variable. -/
@[expose] noncomputable def cutoffCrossBandTensor
    (I : Inputs S χ Ω) (ϰ : ℝ) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (k l : Fin 2) (m jK jL jM jN : ℕ) (v : Z) (ω η : Ω) : Y₂ :=
  dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ jK)
    (fun s y => Q ((I.D ϰ η m).ansatz.linear jM s y)
      (covD (yAct S) (I.B s) k ((I.D ϰ ω m).ansatz.linear jN s) y)) v.1 v.2 ⊗ₜ[ℝ]
    covD (yAct S) (I.B v.1) l ((I.D ϰ η m).ansatz.linear jL v.1) v.2

/-- Internal. The actual source integrand for a first–third band tuple, extended by zero
outside the positive Duhamel source interval. -/
@[expose] noncomputable def cutoffCrossBandSource
    (I : Inputs S χ Ω) (ϰ : ℝ) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (k l : Fin 2) (m jK jL jM jN : ℕ) (v a : Z) (ω η : Ω) : Y₂ :=
  cutoffCrossOuterKernel I jK v a
    (Q ((I.D ϰ η m).ansatz.linear jM a.1 a.2)
      (covD (yAct S) (I.B a.1) k ((I.D ϰ ω m).ansatz.linear jN a.1) a.2)) ⊗ₜ[ℝ]
    covD (yAct S) (I.B v.1) l ((I.D ϰ η m).ansatz.linear jL v.1) v.2

private theorem cutoffCrossBand_value_zero_early (I : Inputs S χ Ω)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : I.ρ ∈ mollifierClass) (ϰ : ℝ)
    (η : Ω) (m j : ℕ) {s : ℝ} (hs : s ≤ (((2 : ℝ) ^ m)⁻¹) ^ 2) (y : Torus2) :
    (I.D ϰ η m).ansatz.linear j s y = 0 := by
  rw [cutoffLinear_eq_raw I hχ hρ]
  simp only [cutoffLinearConn, cutoffLinearHiggs,
    cutoffLinearBlock_eq_zero_of_early _ _ hρ m j hs y, map_zero, add_zero]

private theorem cutoffCrossBandSource_eq_zero_off_compact
    (I : Inputs S χ Ω) (hχ : χ ∈ dyadicCutoffClass) (hρ : I.ρ ∈ mollifierClass)
    (ϰ : ℝ) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2)
    (m jK jL jM jN : ℕ) (v a : Z) (ω η : Ω)
    (ha : a ∉ Icc ((((2 : ℝ) ^ m)⁻¹) ^ 2) (v.1 - (1 / 16) / ((2 : ℝ) ^ jK) ^ 2)
      ×ˢ (univ : Set Torus2)) :
    cutoffCrossBandSource I ϰ Q k l m jK jL jM jN v a ω η = 0 := by
  let δ := (((2 : ℝ) ^ m)⁻¹) ^ 2
  let K := (2 : ℝ) ^ jK
  by_cases hwin : a.1 ∈ Ioo 0 v.1
  · by_cases hδ : a.1 ≤ δ
    · have h0 (z : Y) : Q 0 z = 0 := by rw [map_zero]; rfl
      unfold cutoffCrossBandSource
      rw [cutoffCrossBand_value_zero_early I hχ hρ ϰ η m jM hδ, h0, map_zero,
        TensorProduct.zero_tmul]
    · have hhi : v.1 - (1 / 16 : ℝ) / K ^ 2 < a.1 := by
        by_contra! h
        exact ha ⟨⟨(lt_of_not_ge hδ).le, h⟩, mem_univ _⟩
      have hlag : K ^ 2 * (v.1 - a.1) < 1 / 16 := by
        rw [mul_comm]
        exact (lt_div_iff₀ (by positivity : 0 < K ^ 2)).1 (by linarith)
      have hc : χ (K ^ 2 * (v.1 - a.1)) = 0 := by
        by_contra h
        exact (not_le_of_gt hlag) (hχ.2.2.1 h).1
      have hc' : dyadicCutoffN χ ((2 : ℝ) ^ jK) (v.1 - a.1) = 0 := hc
      simp [cutoffCrossBandSource, cutoffCrossOuterKernel, indicator_of_mem hwin, dyadicKernel, hc']
  · simp [cutoffCrossBandSource, cutoffCrossOuterKernel, indicator_of_notMem hwin]

/-- Internal. The copy integral of each Duhamel-first tuple exists almost surely. Every
scalar test can exchange this copy integral with the actual source integral. -/
theorem cutoffCrossBand_exchange (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    UniformBound S χ (fun I ϰ _ =>
      ∀ (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m jK jL jM jN : ℕ),
        ∀ᵐ ω ∂I.P, ∀ (v : Z), v.1 ∈ Ioc 0 I.T →
          Integrable (cutoffCrossBandTensor I ϰ Q k l m jK jL jM jN v ω) I.P ∧
          (∀ ℓ : Y₂ →L[ℝ] ℝ,
            ℓ (∫ η, cutoffCrossBandTensor I ϰ Q k l m jK jL jM jN v ω η ∂I.P) =
              ∫ a : Z, ∫ η,
                ℓ (cutoffCrossBandSource I ϰ Q k l m jK jL jM jN v a ω η) ∂I.P) ∧
          let D := Icc ((((2 : ℝ) ^ m)⁻¹) ^ 2) (v.1 - (1 / 16) / ((2 : ℝ) ^ jK) ^ 2)
            ×ˢ (univ : Set Torus2)
          ∀ᵐ η ∂I.P, Integrable (fun a : D =>
            dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ jK) v.1 v.2 a.1.1 a.1.2
              (Q ((I.D ϰ η m).ansatz.linear jM a.1.1 a.1.2)
                (covD (yAct S) (I.B a.1.1) k ((I.D ϰ ω m).ansatz.linear jN a.1.1) a.1.2)))
            (volume.comap Subtype.val)) := by
  unfold UniformBound
  filter_upwards [cutoffLinearWord_moments S hχ] with C₀ hWord
  have hsmall : ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), ϰ ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
      with ϰ h₁ h₂
    exact ⟨h₁, h₂⟩
  filter_upwards [hWord, hsmall] with ϰ hWord hϰ
  obtain ⟨T₀, hT₀, C, hC, hMoment⟩ := hWord
  refine ⟨T₀, hT₀, C, hC, ?_⟩
  intro Ω _ I hI Q k l m jK jL jM jN
  let : IsProbabilityMeasure I.P := hI.1
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκ₁ : kappaOf ϰ < 1 := pow_lt_one₀ hϰ.1.le hϰ.2 (by decide)
  obtain ⟨X, hX, hXc, hXe⟩ := exists_joint_cutoffLinearWord I hχ hT₀.2 hκ hκ₁ hI m jM []
  obtain ⟨Z₀, _, hZc, hZe⟩ :=
    exists_joint_cutoffLinearWord I hχ hT₀.2 hκ hκ₁ hI m jN [some k]
  obtain ⟨U, hU, _, hUe⟩ :=
    exists_joint_cutoffLinearWord I hχ hT₀.2 hκ hκ₁ hI m jL [some l]
  filter_upwards [hZe] with ω hω v hv
  let δ := (((2 : ℝ) ^ m)⁻¹) ^ 2
  let K := (2 : ℝ) ^ jK
  let D := Icc δ (v.1 - (1 / 16) / K ^ 2) ×ˢ (univ : Set Torus2)
  let J (a : Z) := dyadicKernel (yKernel I.q I.p) χ K v.1 v.2 a.1 a.2
  obtain ⟨hSub, hJ, hDuh⟩ := cutoffCopy_compactDuhamel I hI hχ m jK hv v.2
  have hD : MeasurableSet D := measurableSet_Icc.prod MeasurableSet.univ
  have hDc : IsCompact D := isCompact_Icc.prod isCompact_univ
  let : CompactSpace D := isCompact_iff_compactSpace.mp hDc
  let ν : Measure D := volume.comap Subtype.val
  let : IsFiniteMeasure ν := ⟨by
    change (volume : Measure Z).comap Subtype.val (univ : Set D) < ⊤
    rw [Measure.comap_apply _ Subtype.val_injective
      (MeasurableEmbedding.subtype_coe hD).measurableSet_image' _ MeasurableSet.univ,
      image_univ, Subtype.range_coe]
    exact hDc.measure_lt_top⟩
  let T := Icc (0 : ℝ) I.T × Torus2
  let i (a : D) : T :=
    (⟨a.1.1, (hSub a.2).1.1.le, (hSub a.2).1.2.le.trans hv.2⟩, a.1.2)
  have hi : Continuous i :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)
  let v₀ : T := (⟨v.1, hv.1.le, hv.2⟩, v.2)
  let L := Q.toContinuousBilinearMap
  obtain ⟨CQ, hCQ, hQ⟩ := L.isBoundedBilinearMap.bound
  let H (ω η : Ω) (a : D) := J a.1 (L (X (η, i a)) (Z₀ (ω, i a)))
  have hJc : Continuous (fun a : D => J a.1) := continuousOn_iff_continuous_domRestrict.1 hJ
  obtain ⟨A, hA⟩ := hDc.exists_bound_of_continuousOn hJ
  have hAe : ∀ᵐ η ∂I.P, ∀ a : D, X (η, i a) = (I.D ϰ η m).ansatz.linear jM a.1.1 a.1.2 :=
    hXe.mono fun η hη a => hη (i a)
  have hxMom : ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ a : D, eLpNorm (fun η => X (η, i a)) 2 I.P ≤ B := by
    refine ⟨ENNReal.ofReal (C * I.T ^ (-deltaLossOf ϰ) *
      ((2 : ℝ) ^ jM) ^ parabolicOrder [] * Real.sqrt 2), ENNReal.ofReal_lt_top, fun a => ?_⟩
    rw [eLpNorm_congr_ae (hXe.mono fun η hη => hη (i a))]
    simpa only [ENNReal.ofReal_ofNat] using
      (hMoment I hI m jM [] (by decide)).1 a.1.2 a.1.1 (i a).1.2 2 le_rfl
  have huMom : ∃ B : ℝ≥0∞, B < ⊤ ∧ eLpNorm (fun η => U (η, v₀)) 2 I.P ≤ B := by
    refine ⟨ENNReal.ofReal (C * I.T ^ (-deltaLossOf ϰ) *
      ((2 : ℝ) ^ jL) ^ parabolicOrder [some l] * Real.sqrt 2), ENNReal.ofReal_lt_top, ?_⟩
    rw [eLpNorm_congr_ae (hUe.mono fun η hη => hη v₀)]
    simpa only [ENNReal.ofReal_ofNat] using
      (hMoment I hI m jL [some l] (by simp [parabolicOrder])).1 v.2 v.1 v₀.1.2 2 le_rfl
  obtain ⟨BX, hBX, hxMom⟩ := hxMom
  obtain ⟨BU, hBU, huMom⟩ := huMom
  let G (p : D × Ω) := H ω p.2 p.1 ⊗ₜ[ℝ] U (p.2, v₀)
  let X₀ (p : D × Ω) := X (p.2, i p.1)
  let U₀ (p : D × Ω) := U (p.2, v₀)
  have hXm : StronglyMeasurable X₀ := hX.comp_measurable
    (measurable_snd.prodMk (hi.measurable.comp measurable_fst))
  have hUm : StronglyMeasurable U₀ :=
    hU.comp_measurable (measurable_snd.prodMk measurable_const)
  have hZm : StronglyMeasurable (fun p : D × Ω => Z₀ (ω, i p.1)) :=
    ((hZc ω).comp hi).stronglyMeasurable.comp_measurable measurable_fst
  have hEval : Continuous (fun p : (Y →L[ℝ] Y) × Y => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hJm : StronglyMeasurable (fun p : D × Ω => J p.1.1) :=
    hJc.stronglyMeasurable.comp_measurable measurable_fst
  have hG : StronglyMeasurable G :=
    TensorProduct.continuous_tmul.comp_stronglyMeasurable
      ((hEval.comp_stronglyMeasurable
        (hJm.prodMk (L.continuous₂.comp_stronglyMeasurable (hXm.prodMk hZm)))).prodMk hUm)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (hZc ω).continuousOn
  have hInt : Integrable G (ν.prod I.P) := by
    refine integrable_copyIntegral_of_L2 hG hXm hUm (D := max A 0 * CQ * max B 0)
      (by positivity) hBX hBU hxMom (fun _ => huMom) ?_
    intro a η
    change ‖H ω η a ⊗ₜ[ℝ] U (η, v₀)‖ ≤ _
    rw [TensorProduct.norm_tmul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc
      ‖H ω η a‖ ≤ ‖J a.1‖ * (CQ * ‖X (η, i a)‖ * ‖Z₀ (ω, i a)‖) :=
        ((J a.1).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hQ _ _) (norm_nonneg _))
      _ ≤ max A 0 * (CQ * ‖X (η, i a)‖ * max B 0) := by
        gcongr
        · exact (hA _ a.2).trans (le_max_left _ _)
        · exact (hB _ (mem_univ _)).trans (le_max_left _ _)
      _ = _ := by dsimp [X₀]; ring
  have hEq : ∀ᵐ η ∂I.P, ∀ a : D,
      G (a, η) = cutoffCrossBandSource I ϰ Q k l m jK jL jM jN v a.1 ω η := by
    filter_upwards [hAe, hUe] with η hη hu a
    have ha : a.1.1 ∈ Ioo 0 v.1 := (hSub a.2).1
    have hz := hω (i a)
    change Z₀ (ω, i a) = covD (yAct S) (I.B a.1.1) k
      ((I.D ϰ ω m).ansatz.linear jN a.1.1) a.1.2 at hz
    change G (a, η) = _
    simp only [G, H, hη a, hz, hu v₀, cutoffCrossBandSource, cutoffCrossOuterKernel,
      indicator_of_mem ha]
    rfl
  have hTensor : (fun η => ∫ a, G (a, η) ∂ν) =ᵐ[I.P]
      cutoffCrossBandTensor I ϰ Q k l m jK jL jM jN v ω := by
    filter_upwards [hAe, hUe] with η hη hu
    let map := ((TensorProduct.mk ℝ Y Y).flip (U (η, v₀))).toContinuousLinearMap
    have hc : Continuous (H ω η) :=
      hJc.clm_apply (L.continuous₂.comp (((hXc η).comp hi).prodMk ((hZc ω).comp hi)))
    change (∫ a, map (H ω η a) ∂ν) = _
    rw [map.integral_comp_comm (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
    have hDuh_eq : (∫ a, H ω η a ∂ν) =
        dyadicDuhamel (yKernel I.q I.p) χ K
          (fun s y => Q ((I.D ϰ η m).ansatz.linear jM s y)
            (covD (yAct S) (I.B s) k ((I.D ϰ ω m).ansatz.linear jN s) y)) v.1 v.2 := by
      rw [hDuh _ (fun s hs y => by
        rw [cutoffCrossBand_value_zero_early I hχ hI.2.2.2.1 ϰ η m jM hs y, map_zero]
        rfl), ← integral_subtype_comap hD]
      refine integral_congr_ae (ae_of_all _ fun a => ?_)
      have hz := hω (i a)
      change Z₀ (ω, i a) = covD (yAct S) (I.B a.1.1) k
        ((I.D ϰ ω m).ansatz.linear jN a.1.1) a.1.2 at hz
      simp only [H, hη a, hz]
      rfl
    rw [hDuh_eq]
    dsimp only [map, LinearMap.coe_toContinuousLinearMap', LinearMap.flip_apply,
      TensorProduct.mk_apply]
    rw [hu v₀]
    rfl
  have hIraw := hInt.integral_prod_right.congr hTensor
  refine ⟨hIraw, fun ℓ => ?_, ?_⟩
  swap
  · filter_upwards [hAe] with η hη
    have hc : Continuous (H ω η) :=
      hJc.clm_apply (L.continuous₂.comp (((hXc η).comp hi).prodMk ((hZc ω).comp hi)))
    apply (hc.integrable_of_hasCompactSupport (.of_compactSpace _)).congr
    apply ae_of_all
    intro a
    have hz := hω (i a)
    change Z₀ (ω, i a) = covD (yAct S) (I.B a.1.1) k
      ((I.D ϰ ω m).ansatz.linear jN a.1.1) a.1.2 at hz
    simp only [H, hη a, hz]
    rfl
  let F (a : Z) (η : Ω) := ℓ (cutoffCrossBandSource I ϰ Q k l m jK jL jM jN v a ω η)
  let G' (p : D × Ω) := ℓ (G p)
  have hInt' : Integrable G' (ν.prod I.P) := ℓ.integrable_comp hInt
  have hsec : (fun η => ∫ a, G' (a, η) ∂ν) =ᵐ[I.P]
      fun η => ℓ (cutoffCrossBandTensor I ϰ Q k l m jK jL jM jN v ω η) := by
    filter_upwards [hInt.prod_left_ae, hTensor] with η hi he
    exact (ℓ.integral_comp_comm hi).trans (congrArg ℓ he)
  rw [← ℓ.integral_comp_comm hIraw, integral_congr_ae hsec.symm,
    ← integral_integral_swap (f := fun a η => G' (a, η)) hInt']
  have hF (a : D) : (∫ η, G' (a, η) ∂I.P) = ∫ η, F a.1 η ∂I.P :=
    integral_congr_ae (hEq.mono fun η hη => congrArg ℓ (hη a))
  rw [integral_congr_ae (ae_of_all _ hF)]
  calc
    _ = ∫ a in D, ∫ η, F a η ∂I.P :=
      integral_subtype_comap hD (fun a : Z => ∫ η, F a η ∂I.P)
    _ = _ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro a ha
      simp only [F, cutoffCrossBandSource_eq_zero_off_compact I hχ hI.2.2.2.1
        ϰ Q k l m jK jL jM jN v a ω _ ha, map_zero, integral_zero]

/-- Internal. The actual first–third contraction is a finite sum of Duhamel-first
tuples, simultaneously on the positive terminal cylinder. -/
theorem cutoffCross_eq_finset_sum (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    UniformBound S χ (fun I ϰ _ =>
      ∀ (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m : ℕ),
        let B := cappedScales I.T (m + 1) ×ˢ cappedScales I.T (m + 1)
        ∀ᵐ ω ∂I.P, ∀ v : Z, v.1 ∈ Ioc 0 I.T →
          contraction13 I ϰ Q k l ω m v.1 v.2 =
            ∑ j ∈ resonances I.T (thetaOf ϰ) m, ∑ p ∈ B,
              ∫ η, cutoffCrossBandTensor I ϰ Q k l m j.1.1 j.1.2 p.1 p.2 v ω η ∂I.P) := by
  unfold UniformBound
  filter_upwards [cutoffCrossBand_exchange S hχ] with C₀ hEx
  filter_upwards [hEx, eventually_small_contraction_parameters] with ϰ hEx hParameters
  obtain ⟨hκ, hκ₁, hθ⟩ := hParameters
  obtain ⟨T₀, hT₀, C, hC, hEx⟩ := hEx
  refine ⟨T₀, hT₀, C, hC, ?_⟩
  intro Ω _ I hI Q k l m B
  let s := cappedScales I.T (m + 1)
  have hLin : ∀ᵐ ω ∂I.P, ∀ a : Z, a.1 ∈ Ioc 0 I.T →
      I.L ω m a.1 a.2 = ∑ j ∈ s, (I.D ϰ ω m).ansatz.linear j a.1 a.2 ∧
      covD (yAct S) (I.B a.1) k (I.L ω m a.1) a.2 =
        ∑ j ∈ s, covD (yAct S) (I.B a.1) k ((I.D ϰ ω m).ansatz.linear j a.1) a.2 := by
    obtain ⟨_, _, hReal⟩ := ae_cutoffLinearRealizations I hχ hT₀.2 hκ hκ₁ hI
    filter_upwards [hReal] with ω hω a ha
    have hL : I.L ω m = ∑ j ∈ s, (I.D ϰ ω m).ansatz.linear j := by
      funext r y
      unfold Inputs.L cutoffLinearSum linSum
      simp only [Finset.sum_apply, s]
      exact Finset.sum_congr rfl fun j _ =>
        (cutoffLinear_eq_raw I hχ hI.2.2.2.1 ϰ ω m j r y).symm
    rw [hL]
    refine ⟨by simp only [Finset.sum_apply], ?_⟩
    simpa only [spaceTimeDerivativeWord, Finset.sum_apply] using congrFun
      (spaceTimeDerivativeWord_finset_sum s
        (fun j _ => isParabolicC10On_of_contDiffOn (yAct S) hI.2.2.2.2.1.1.2.1.1
          (hω m j).1) (w := [some k]) (by simp [parabolicOrder]) a.1 ha) a.2
  filter_upwards [hLin, ae_all_iff.2 (fun jK => ae_all_iff.2 (fun jL =>
    ae_all_iff.2 (fun jM => ae_all_iff.2 (hEx I hI Q k l m jK jL jM))))] with
    ω hω hBand v hv
  have hρ := hI.2.2.2.1
  let A := resonances I.T (thetaOf ϰ) m
  let U (j : Resonance I.T (thetaOf ϰ)) (p : ℕ × ℕ) (η : Ω) :=
    cutoffCrossBandTensor I ϰ Q k l m j.1.1 j.1.2 p.1 p.2 v ω η
  have hEq (j : Resonance I.T (thetaOf ϰ)) :
      ∀ᵐ η ∂I.P,
        dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ j.1.1)
          (fun t x => Q (I.L η m t x) (covD (yAct S) (I.B t) k (I.L ω m t) x)) v.1 v.2 ⊗ₜ[ℝ]
          covD (yAct S) (I.B v.1) l ((I.D ϰ η m).ansatz.linear j.1.2 v.1) v.2 =
            ∑ p ∈ B, U j p η := by
    let δ := (((2 : ℝ) ^ m)⁻¹) ^ 2
    let K := (2 : ℝ) ^ j.1.1
    let D := Icc δ (v.1 - (1 / 16) / K ^ 2) ×ˢ (univ : Set Torus2)
    let J (a : Z) := dyadicKernel (yKernel I.q I.p) χ K v.1 v.2 a.1 a.2
    let ν : Measure D := volume.comap Subtype.val
    let f (p : ℕ × ℕ) (η : Ω) (r : ℝ) (y : Torus2) :=
      Q ((I.D ϰ η m).ansatz.linear p.1 r y)
        (covD (yAct S) (I.B r) k ((I.D ϰ ω m).ansatz.linear p.2 r) y)
    obtain ⟨hSub, _, hDuh⟩ := cutoffCopy_compactDuhamel I hI hχ m j.1.1 hv v.2
    have hD : MeasurableSet D := measurableSet_Icc.prod MeasurableSet.univ
    have hInt : ∀ᵐ η ∂I.P, ∀ p : ℕ × ℕ,
        Integrable (fun a : D => J a.1 (f p η a.1.1 a.1.2)) ν :=
      ae_all_iff.2 fun p => (hBand j.1.1 j.1.2 p.1 p.2 v hv).2.2
    filter_upwards [hLin, hInt] with η hη hi
    have hExpand (a : D) :
        J a.1 (Q (I.L η m a.1.1 a.1.2)
          (covD (yAct S) (I.B a.1.1) k (I.L ω m a.1.1) a.1.2)) =
          ∑ p ∈ B, J a.1 (f p η a.1.1 a.1.2) := by
      have ha : a.1.1 ∈ Ioc 0 I.T := ⟨(hSub a.2).1.1, (hSub a.2).1.2.le.trans hv.2⟩
      rw [(hη a.1 ha).1, (hω a.1 ha).2]
      rw [show B = s ×ˢ s by rfl, Finset.sum_product]
      simp only [f, map_sum, LinearMap.sum_apply]
      exact Finset.sum_comm
    have hSum (p : ℕ × ℕ) :
        (∫ a : D, J a.1 (f p η a.1.1 a.1.2) ∂ν) =
          dyadicDuhamel (yKernel I.q I.p) χ K (f p η) v.1 v.2 := by
      calc
        _ = ∫ a in D, J a (f p η a.1 a.2) :=
          integral_subtype_comap hD (fun a : Z => J a (f p η a.1 a.2))
        _ = _ := (hDuh (f p η) (fun r hr y => by
          unfold f
          rw [cutoffCrossBand_value_zero_early I hχ hρ ϰ η m p.1 hr y, map_zero]
          rfl)).symm
    let g (r : ℝ) (y : Torus2) := Q (I.L η m r y) (covD (yAct S) (I.B r) k (I.L ω m r) y)
    have hz (r : ℝ) (hr : r ≤ δ) (y : Torus2) : g r y = 0 := by
      dsimp only [g]
      rw [cutoffCopy_early_zero I hρ η m hr, Pi.zero_apply, map_zero]
      rfl
    change dyadicDuhamel (yKernel I.q I.p) χ K g v.1 v.2 ⊗ₜ[ℝ] _ = _
    rw [hDuh g hz, ← integral_subtype_comap hD (fun a : Z => J a (g a.1 a.2))]
    rw [integral_congr_ae (ae_of_all _ hExpand), integral_finsetSum _ (fun p _ => hi p),
      TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun p _ => by rw [hSum]; rfl
  unfold contraction13
  simp_rw [derivativeTriple_eq_cutoffSum I hχ hρ hθ]
  have hEq' : ∀ᵐ η ∂I.P, ∀ j, _ := ae_all_iff.2 hEq
  have hIntegrable (j : Resonance I.T (thetaOf ϰ)) (p : ℕ × ℕ) : Integrable (U j p) I.P :=
    (hBand j.1.1 j.1.2 p.1 p.2 v hv).1
  rw [integral_congr_ae (hEq'.mono fun η hη => Finset.sum_congr rfl (fun j _ => hη j))]
  rw [integral_finsetSum A (fun j _ => integrable_finsetSum B (fun p _ => hIntegrable j p))]
  exact Finset.sum_congr rfl fun j _ => integral_finsetSum B (fun p _ => hIntegrable j p)

/-- Internal. Scalar tests of a Duhamel-first band tuple use the closed rows of the
original cylindrical Wiener process. The original copy integral is a Bochner integral. -/
theorem cutoffCrossBand_duhamelFirst (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128), ∀ {Ω : Type*} [MeasurableSpace Ω]
        (I : Inputs S χ Ω) (hI : I.Admissible C₀ ϰ T₀),
        letI : IsProbabilityMeasure I.P := hI.1
        ∀ (ℓ : Y₂ →L[ℝ] ℝ) (k l : Fin 2) (m jK jL jM jN : ℕ) (v : Z),
          v.1 ∈ Ioc 0 I.T →
          (∀ᵐ ω ∂I.P, Integrable (cutoffCrossBandTensor I ϰ Q k l m jK jL jM jN v ω) I.P) ∧
          ∃ F : cylindricalIntervalClosure Y,
            (F : Lp Y 2 (volume : Measure Z)) =ᵐ[volume]
              cutoffCrossTestKernel I Q ℓ k l m jK jL jM jN v ∧
            (fun ω => ℓ (∫ η, cutoffCrossBandTensor I ϰ Q k l m jK jL jM jN v ω η ∂I.P))
              =ᵐ[I.P] hI.2.1.cylindricalIntegration F := by
  filter_upwards [cutoffCrossBand_exchange S hχ,
    eventually_cutoffCross_copyFirst_eq_cylindricalIntegration S hχ Q] with C₀ hEx hRow
  have hsmall : ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), ϰ ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
      with ϰ h₁ h₂
    exact ⟨h₁, h₂⟩
  filter_upwards [hEx, hsmall] with ϰ hEx hϰ
  obtain ⟨T₀, hT₀, _, _, hEx⟩ := hEx
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκ₁ : kappaOf ϰ < 1 := pow_lt_one₀ hϰ.1.le hϰ.2 (by decide)
  refine ⟨T₀, hT₀, ?_⟩
  intro Ω _ I hI
  let : IsProbabilityMeasure I.P := hI.1
  intro ℓ k l m jK jL jM jN v hv
  have h := (hEx I hI Q k l m jK jL jM jN).mono fun _ h => h v hv
  obtain ⟨F, hF, hW⟩ := hRow I hT₀.2 hκ hκ₁ hI ℓ k l m jK jL jM jN v hv
  refine ⟨h.mono (fun _ hω => hω.1), F, hF, ?_⟩
  exact EventuallyEq.trans (h.mono fun _ hω => hω.2.1 ℓ) hW

private theorem cutoffCross_admissible_mono_horizon (I : Inputs S χ Ω)
    {C₀ ϰ T₀ T₁ : ℝ} (hI : I.Admissible C₀ ϰ T₀) (h : T₀ ≤ T₁) :
    I.Admissible C₀ ϰ T₁ :=
  ⟨hI.1, hI.2.1, ⟨hI.2.2.1.1, hI.2.2.1.2.trans h⟩, hI.2.2.2⟩

/-- Internal. Every scalar test of the actual first–third contraction is a
closed first-chaos integral at each fixed cutoff and positive terminal point. -/
theorem cutoffDerivativeContraction13_firstChaos (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128), ∀ {Ω : Type*} [MeasurableSpace Ω]
        (I : Inputs S χ Ω) (hI : I.Admissible C₀ ϰ T₀),
        letI : IsProbabilityMeasure I.P := hI.1
        ∀ (k l : Fin 2) (m : ℕ) (v : Z), v.1 ∈ Ioc 0 I.T → ∀ (ℓ : Y₂ →L[ℝ] ℝ),
          ∃ F : cylindricalIntervalClosure Y,
            (fun ω => ℓ (contraction13 I ϰ Q k l ω m v.1 v.2)) =ᵐ[I.P]
              hI.2.1.cylindricalIntegration F := by
  classical
  have hFin := cutoffCross_eq_finset_sum S hχ
  unfold UniformBound at hFin
  filter_upwards [hFin, cutoffCrossBand_duhamelFirst S hχ Q] with C₀ hEq hRows
  filter_upwards [hEq, hRows] with ϰ hEq hRows
  obtain ⟨T₁, hT₁, _, _, hEq⟩ := hEq
  obtain ⟨T₂, hT₂, hRows⟩ := hRows
  refine ⟨min T₁ T₂, ⟨lt_min hT₁.1 hT₂.1, (min_le_left _ _).trans hT₁.2⟩, ?_⟩
  intro Ω _ I hI k l m v hv ℓ
  let : IsProbabilityMeasure I.P := hI.1
  let W := hI.2.1
  let A := resonances I.T (thetaOf ϰ) m
  let B := cappedScales I.T (m + 1) ×ˢ cappedScales I.T (m + 1)
  let J := A ×ˢ B
  choose _ F _ hF using fun j : Resonance I.T (thetaOf ϰ) × (ℕ × ℕ) =>
    hRows I (cutoffCross_admissible_mono_horizon I hI (min_le_right _ _))
      ℓ k l m j.1.1.1 j.1.1.2 j.2.1 j.2.2 v hv
  refine ⟨∑ j ∈ J, F j, ?_⟩
  rw [map_sum]
  filter_upwards [hEq I (cutoffCross_admissible_mono_horizon I hI (min_le_left _ _)) Q k l m,
    ae_all_iff.2 hF,
    Lp.coeFn_fun_finsetSum J (fun j => W.cylindricalIntegration (F j))] with ω hω hFω hSum
  rw [hω v hv, map_sum, hSum, Finset.sum_product]
  simp only [map_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => hFω (j, p)

/-- Internal. A measurable scalar version of an actual Duhamel-first tuple agrees
with its copy integral simultaneously at every positive terminal point. -/
theorem cutoffCrossBand_exists_jointTest (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    UniformBound S χ (fun {Ω} [MeasurableSpace Ω] I ϰ _ =>
      ∀ (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (ℓ : Y₂ →L[ℝ] ℝ)
        (k l : Fin 2) (m jK jL jM jN : ℕ),
        ∃ Z₁ : Z × Ω → ℝ, Measurable Z₁ ∧
          ∀ᵐ ω ∂I.P, ∀ v : Z, v.1 ∈ Ioc 0 I.T →
            Z₁ (v, ω) = ℓ (∫ η, cutoffCrossBandTensor I ϰ Q k l m jK jL jM jN v ω η ∂I.P)) := by
  unfold UniformBound
  filter_upwards [cutoffCrossBand_exchange S hχ] with C₀ hEx
  have hsmall : ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), ϰ ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
      with ϰ h₁ h₂
    exact ⟨h₁, h₂⟩
  filter_upwards [hEx, hsmall] with ϰ hEx hϰ
  obtain ⟨T₀, hT₀, C, hC, hEx⟩ := hEx
  refine ⟨T₀, hT₀, C, hC, ?_⟩
  intro Ω _ I hI Q ℓ k l m jK jL jM jN
  let : IsProbabilityMeasure I.P := hI.1
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκ₁ : kappaOf ϰ < 1 := pow_lt_one₀ hϰ.1.le hϰ.2 (by decide)
  obtain ⟨X, hX, _, hXe⟩ := exists_joint_cutoffLinearWord I hχ hT₀.2 hκ hκ₁ hI m jM []
  obtain ⟨U, hU, _, hUe⟩ :=
    exists_joint_cutoffLinearWord I hχ hT₀.2 hκ hκ₁ hI m jL [some l]
  obtain ⟨N, hN, _, hNe⟩ :=
    exists_joint_cutoffLinearWord I hχ hT₀.2 hκ hκ₁ hI m jN [some k]
  let c (p : Z) := (projIcc 0 I.T hI.2.2.1.1.le p.1, p.2)
  have hc : Continuous c := (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
  have hcp (p : Z) (hp : p.1 ∈ Icc 0 I.T) : ((c p).1 : ℝ) = p.1 := by
    change ↑(projIcc 0 I.T hI.2.2.1.1.le p.1) = p.1
    rw [coe_projIcc, min_eq_right hp.2, max_eq_right hp.1]
  have hc₂ (p : Z) : (c p).2 = p.2 := rfl
  let J := {p : Z × Z | p.1.1 ≤ I.T}.indicator (fun p => cutoffCrossOuterKernel I jK p.1 p.2)
  have hJ : StronglyMeasurable J := stronglyMeasurable_cutoffCrossOuterKernel I hχ hI jK
  let L := Q.toContinuousBilinearMap
  let A := ((Z × Ω) × Z) × Ω
  let v (p : A) := p.1.1.1
  let a (p : A) := p.1.2
  let ω₀ (p : A) := p.1.1.2
  let B (p : A) := ℓ (J (v p, a p)
    (L (X (p.2, c (a p))) (N (ω₀ p, c (a p)))) ⊗ₜ[ℝ] U (p.2, c (v p)))
  have hv : Measurable v := measurable_fst.comp (measurable_fst.comp measurable_fst)
  have ha : Measurable a := measurable_snd.comp measurable_fst
  have hω : Measurable ω₀ := measurable_snd.comp (measurable_fst.comp measurable_fst)
  have hJ' : StronglyMeasurable (fun p : A => J (v p, a p)) :=
    hJ.comp_measurable (hv.prodMk ha)
  have hX' : StronglyMeasurable (fun p : A => X (p.2, c (a p))) :=
    hX.comp_measurable (measurable_snd.prodMk (hc.measurable.comp ha))
  have hN' : StronglyMeasurable (fun p : A => N (ω₀ p, c (a p))) :=
    hN.comp_measurable (hω.prodMk (hc.measurable.comp ha))
  have hU' : StronglyMeasurable (fun p : A => U (p.2, c (v p))) :=
    hU.comp_measurable (measurable_snd.prodMk (hc.measurable.comp hv))
  have hEval : Continuous (fun p : (Y →L[ℝ] Y) × Y => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hB : StronglyMeasurable B := ℓ.continuous.comp_stronglyMeasurable
    (TensorProduct.continuous_tmul.comp_stronglyMeasurable
      ((hEval.comp_stronglyMeasurable
        (hJ'.prodMk (L.continuous₂.comp_stronglyMeasurable (hX'.prodMk hN')))).prodMk hU'))
  let Z₁ (p : Z × Ω) := ∫ q : Z, ∫ η, B ((p, q), η) ∂I.P
  have hm : Measurable Z₁ := hB.integral_prod_right'.integral_prod_right'.measurable
  refine ⟨Z₁, hm, ?_⟩
  filter_upwards [hEx I hI Q k l m jK jL jM jN, hNe] with ω hExω hNω u hu
  rw [(hExω u hu).2.1 ℓ]
  apply integral_congr_ae (ae_of_all _ fun q => ?_)
  apply integral_congr_ae
  filter_upwards [hXe, hUe] with η hXη hUη
  have hJt : J (u, q) = cutoffCrossOuterKernel I jK u q :=
    indicator_of_mem (show (u, q) ∈ {p : Z × Z | p.1.1 ≤ I.T} from hu.2) _
  change B (((u, ω), q), η) = _
  by_cases hq : q.1 ∈ Ioo 0 u.1
  · have hq₀ : q.1 ∈ Icc 0 I.T := ⟨hq.1.le, hq.2.le.trans hu.2⟩
    have hu₀ : u.1 ∈ Icc 0 I.T := ⟨hu.1.le, hu.2⟩
    simp only [B, v, a, ω₀, hJt, hXη (c q), hNω (c q), hUη (c u), hcp q hq₀, hcp u hu₀,
      hc₂, spaceTimeDerivativeWord, cutoffCrossBandSource, L,
      LinearMap.toContinuousBilinearMap_apply]
  · have h0 : cutoffCrossOuterKernel I jK u q = 0 := indicator_of_notMem hq _
    simp only [B, v, a, ω₀, hJt, h0, zero_apply, TensorProduct.zero_tmul, map_zero,
      cutoffCrossBandSource]

/-- Internal. The actual Duhamel-first tuple, tested against a scalar functional,
has the Gaussian primitive moments of its closed row. -/
theorem cutoffCrossBand_interval_moments (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
        ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128), ∀ {Ω : Type*} [MeasurableSpace Ω]
          (I : Inputs S χ Ω) (hI : I.Admissible C₀ ϰ T₀),
          ∀ (ℓ : Y₂ →L[ℝ] ℝ) (k l : Fin 2) (jK jL jM jN : ℕ),
            let K := (2 : ℝ) ^ jK
            let L := (2 : ℝ) ^ jL
            let M := (2 : ℝ) ^ jM
            let N := (2 : ℝ) ^ jN
            let G := C * ‖ℓ‖ * (I.T ^ (-deltaLossOf ϰ)) ^ 4
            let A := (32 * Real.pi / c) ^ 5 * (G * L ^ 3 * N / (max M L ^ 2 * max K N ^ 2)) ^ 2
            let R := 16 / K ^ 2 + 16 / N ^ 2
            let U (m : ℕ) (ω : Ω) (v : Z) :=
              ℓ (∫ η, cutoffCrossBandTensor I ϰ Q k l m jK jL jM jN v ω η ∂I.P)
            let _ : IsProbabilityMeasure I.P := hI.1
            ∃ F : ℕ → Z → cylindricalIntervalClosure Y,
              (∀ m m', max jL (max jM jN) + 3 ≤ min m m' → F m = F m') ∧
              ∀ (m : ℕ) (x : Torus2) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ I.T →
                (∀ᵐ ω ∂I.P, IntervalIntegrable (fun t => U m ω (t, x)) volume a b) ∧
                ((fun ω => ∫ t in a..b, U m ω (t, x)) =ᵐ[I.P]
                  hI.2.1.cylindricalIntegration (∫ t in Ioc a b, F m (t, x))) ∧
                ∀ p : ℝ, 2 ≤ p →
                  eLpNorm (fun ω => ∫ t in a..b, U m ω (t, x)) (ENNReal.ofReal p) I.P ≤
                    ENNReal.ofReal (Real.sqrt (p + 2) *
                      Real.sqrt ((b - a) * min (b - a) (2 * R) * A)) := by
  filter_upwards [cutoffCrossBand_duhamelFirst S hχ Q, cutoffCrossBand_exists_jointTest S hχ,
    eventually_cutoffCross_closedRows_interval S hχ Q] with C₀ hRaw hJoint hRows
  obtain ⟨C, c, hC, hc, hRows⟩ := hRows
  refine ⟨C, c, hC, hc, ?_⟩
  filter_upwards [hRaw, hJoint] with ϰ hRaw hJoint
  obtain ⟨T₁, hT₁, hRaw⟩ := hRaw
  obtain ⟨T₂, hT₂, _, _, hJoint⟩ := hJoint
  let T₀ := min T₁ T₂
  have hT₀ : T₀ ∈ Ioc (0 : ℝ) (1 / 128) := ⟨lt_min hT₁.1 hT₂.1,
    (min_le_left T₁ T₂).trans hT₁.2⟩
  refine ⟨T₀, hT₀, ?_⟩
  intro Ω _ I hI ℓ k l jK jL jM jN K L M N G A R U
  let : IsProbabilityMeasure I.P := hI.1
  let W := hI.2.1
  obtain ⟨F, hFc, hFrep, hFplateau, _, hInt⟩ := hRows I hT₀.2 hI ℓ k l jK jL jM jN
  refine ⟨F, fun m m' h => hFplateau m m' (h.trans (min_le_left _ _))
    (h.trans (min_le_right _ _)), ?_⟩
  intro m x a b ha hab hb
  let η : Measure ℝ := volume.restrict (Ioc a b)
  obtain ⟨Z₁, hZm, hZ⟩ :=
    hJoint I (cutoffCross_admissible_mono_horizon I hI (min_le_right _ _)) Q ℓ k l m jK jL jM jN
  let H (t : ℝ) := F m (t, x)
  have hH : Continuous H := (hFc m).comp (continuous_id.prodMk continuous_const)
  obtain ⟨X, hXm, hX, hInterval⟩ := exists_crossPrimitive_version W hH
  have hZm' : Measurable (fun p : ℝ × Ω => Z₁ ((p.1, x), p.2)) :=
    hZm.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hPt (t : ℝ) (ht : t ∈ Ioc a b) :
      (fun ω => Z₁ ((t, x), ω)) =ᵐ[I.P] fun ω => X (t, ω) := by
    have ht' : t ∈ Ioc 0 I.T := ⟨ha.trans_lt ht.1, ht.2.trans hb⟩
    obtain ⟨_, F', hF', hW⟩ :=
      hRaw I (cutoffCross_admissible_mono_horizon I hI (min_le_left _ _))
        ℓ k l m jK jL jM jN (t, x) ht'
    have hEq : F' = H t :=
      Subtype.ext (Lp.ext (hF'.trans (hFrep m (t, x) ⟨ht'.1.le, ht'.2⟩).symm))
    rw [hEq] at hW
    exact EventuallyEq.trans (hZ.mono fun ω hω => hω (t, x) ht')
      (hW.trans (hX t).symm)
  have hPt' : ∀ᵐ ω ∂I.P, (fun t => Z₁ ((t, x), ω)) =ᵐ[η] fun t => X (t, ω) := by
    apply (Measure.ae_ae_comm (μ := η) (ν := I.P) (measurableSet_eq_fun hZm' hXm)).1
    exact (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono hPt
  obtain ⟨hProd, hPrimitive, hMom⟩ := hInterval hab
  have hAe : ∀ᵐ ω ∂I.P, (fun t => U m ω (t, x)) =ᵐ[η] fun t => X (t, ω) := by
    filter_upwards [hPt', hZ] with ω hω hZω
    refine (EventuallyEq.trans ?_ hω)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact (hZω (t, x) ⟨ha.trans_lt ht.1, ht.2.trans hb⟩).symm
  have hEq : (fun ω => ∫ t in a..b, U m ω (t, x)) =ᵐ[I.P]
      fun ω => ∫ t in a..b, X (t, ω) := by
    filter_upwards [hAe] with ω hω
    simp only [intervalIntegral.integral_of_le hab]
    exact integral_congr_ae hω
  refine ⟨?_, hEq.trans hPrimitive, fun p hp => ?_⟩
  · filter_upwards [hAe, hProd.prod_left_ae] with ω hω hi
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 (hi.congr hω.symm)
  · rw [eLpNorm_congr_ae hEq]
    exact hMom hp (hInt m x a b ha hab hb)

section ShortSlabCurvature

private theorem lintegral_le_of_Ioc_pointwise_bound {f : ℝ → ℝ≥0∞} {s t B : ℝ}
    (hB : 0 ≤ B) (h : ∀ r ∈ Ioc s t, f r ≤ ENNReal.ofReal B) :
    (∫⁻ r in Ioc s t, f r) ≤ ENNReal.ofReal ((t - s) * B) := by
  refine (lintegral_mono_ae ((ae_restrict_mem (μ := volume) measurableSet_Ioc).mono h)).trans_eq ?_
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc,
    ENNReal.ofReal_mul' hB, mul_comm]

private theorem curvWord_shortSlab_le
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (F : ℝ → Torus2 → Fin 2 → Fin 2 → 𝔤) (w : List (Fin 2)) {s t c D : ℝ}
    (hst : s < t) (hc : 0 ≤ c) (hD : 0 ≤ D)
    (h : ∀ r ∈ Ioc s t, ∀ x, twoFormNorm (twoFormDerivativeWord S B F w r x) ≤ D) :
    (∫⁻ r in Ioc s t, weightedTwoFormSup S B F w (c + 1 / 2) s r ^ (2 : ℝ)) ^
          (1 / 2 : ℝ) +
        ∫⁻ r in Ioc s t, weightedTwoFormSup S B F w c s r ≤
      ENNReal.ofReal (2 * ((t - s) ^ (c + 1) * D)) := by
  let τ := t - s
  have hτ : 0 < τ := sub_pos.mpr hst
  have hPt (a : ℝ) (ha : 0 ≤ a) (r : ℝ) (hr : r ∈ Ioc s t) :
      weightedTwoFormSup S B F w a s r ≤ ENNReal.ofReal (τ ^ a * D) := by
    rw [weightedTwoFormSup, ENNReal.ofReal_mul (Real.rpow_nonneg hτ.le _)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (sub_nonneg.mpr hr.1.le) (sub_le_sub_right hr.2 s) ha))
      (iSup_le fun x => ENNReal.ofReal_le_ofReal (h r hr x))
  let K := τ ^ (c + 1 / 2) * D
  have hK : 0 ≤ K := mul_nonneg (Real.rpow_nonneg hτ.le _) hD
  have hSq : (∫⁻ r in Ioc s t, weightedTwoFormSup S B F w (c + 1 / 2) s r ^ (2 : ℝ)) ≤
      ENNReal.ofReal (τ * K ^ 2) := by
    apply lintegral_le_of_Ioc_pointwise_bound (sq_nonneg K)
    intro r hr
    rw [ENNReal.ofReal_pow hK, ← ENNReal.rpow_two]
    exact ENNReal.rpow_le_rpow (hPt _ (by positivity) r hr) (by norm_num)
  have hL1 : (∫⁻ r in Ioc s t, weightedTwoFormSup S B F w c s r) ≤
      ENNReal.ofReal (τ ^ (c + 1) * D) := by
    refine (lintegral_le_of_Ioc_pointwise_bound (by positivity) (hPt c hc)).trans_eq ?_
    congr 1
    rw [show τ * (τ ^ c * D) = (τ ^ c * τ ^ (1 : ℝ)) * D by rw [Real.rpow_one]; ring,
      ← Real.rpow_add hτ]
  have hRoot : (ENNReal.ofReal (τ * K ^ 2)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (τ ^ (c + 1) * D) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul hτ.le, Real.sqrt_sq hK, Real.sqrt_eq_rpow]
    congr 1
    dsimp only [K]
    rw [← mul_assoc, ← Real.rpow_add hτ]
    congr 2
    ring
  exact (add_le_add ((ENNReal.rpow_le_rpow hSq (by norm_num)).trans_eq hRoot) hL1).trans_eq
    (by rw [← two_mul, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat])

/-- Internal. Pointwise curvature and first-derivative bounds give the corresponding
lag gains in the order-one curvature norm on a positive subslab. -/
theorem curvNorm_one_shortSlab_le
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (F : ℝ → Torus2 → Fin 2 → Fin 2 → 𝔤) {s t D₀ D₁ : ℝ}
    (hst : s < t) (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    (h₀ : ∀ r ∈ Ioc s t, ∀ x, twoFormNorm (twoFormDerivativeWord S B F [] r x) ≤ D₀)
    (h₁ : ∀ j : Fin 2, ∀ r ∈ Ioc s t, ∀ x,
      twoFormNorm (twoFormDerivativeWord S B F [j] r x) ≤ D₁) :
    curvNorm S B F s t 1 ≤
      ENNReal.ofReal (2 * ((t - s) * D₀) + 4 * ((t - s) ^ (3 / 2 : ℝ) * D₁)) := by
  have hZero := curvWord_shortSlab_le S B F [] (c := 0) hst le_rfl hD₀ h₀
  have hOne (j : Fin 2) := curvWord_shortSlab_le S B F [j] (c := 1 / 2) hst
    (by norm_num) hD₁ (h₁ j)
  have h0 : covariantDerivativeWords 0 = [[]] := rfl
  have h1 : covariantDerivativeWords 1 = [[0], [1]] := rfl
  have hCast1 : (((1 : ℕ) : ℝ) + 1) / 2 = 1 := by norm_num
  have hCast2 : ((1 : ℕ) : ℝ) / 2 = 1 / 2 := by norm_num
  have h11 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have h12 : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
  simp only [zero_add, Real.rpow_one] at hZero
  simp only [h11, h12] at hOne
  rw [curvNorm_eq_Ioc, Finset.sum_range_succ, Finset.sum_range_one, h0, h1]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Nat.cast_zero, zero_add, zero_div, hCast1, hCast2]
  refine (add_le_add hZero (add_le_add (hOne 0) (hOne 1))).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

private theorem cutoffQuadraticShortSlab_pointwise (S : YMHSetting n 𝔤 V) :
    ∃ C > (0 : ℝ), ∀ {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω]
      (I : Inputs S χ Ω) {C₀ ϰ T₀ s t : ℝ}, 0 ≤ C₀ →
        T₀ ≤ 1 / 128 → I.Admissible C₀ ϰ T₀ → 0 < s → s < t → t ≤ I.T →
        let F := fun r => curvature S (I.B r)
        let G := I.T ^ (-deltaLossOf ϰ)
        (∀ r ∈ Ioc s t, ∀ x, twoFormNorm (F r x) ≤ s⁻¹ * G) ∧
        ∀ (j : Fin 2) r, r ∈ Ioc s t → ∀ x,
          twoFormNorm (twoFormDerivativeWord S I.B F [j] r x) ≤ C * G * s ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨A, hA⟩ := curvature_pointwise_in_time_bound_succ S 0
  let D := max A 1
  have hD : 1 ≤ D := le_max_right _ _
  refine ⟨D, by linarith, ?_⟩
  intro χ Ω _ I C₀ ϰ T₀ s t hC₀ hT₀ hI hs _ ht F G
  let P := 1 + curvNorm S I.B F 0 I.T 0
  let P₁ := 1 + curvNorm S I.B F 0 I.T 100 +
    ENNReal.ofReal (I.T ^ ((1 - roughDataWeightOf ϰ) / 2)) *
      curvNorm S I.B (fun r x i j =>
        r ^ (-(1 - roughDataWeightOf ϰ) / 2) • F r x i j) 0 I.T 1
  have hP₁ : 1 ≤ P₁ := le_self_add.trans le_self_add
  have hP : P ≤ P₁ :=
    (add_le_add_right (curvNorm_mono_k S I.B F 0 I.T (by decide : 0 ≤ 100)) 1).trans le_self_add
  have hAd : gronwallFactor C₀ F 0 I.T * P₁ ^ (100 : ℕ) ≤ ENNReal.ofReal G :=
    hI.2.2.2.2.2.1
  have hGron := one_le_gronwallFactor hC₀ F 0 I.T
  have hP₂ : P ^ (2 : ℕ) ≤ ENNReal.ofReal G :=
    (pow_le_pow_left' hP _).trans ((pow_le_pow_right' hP₁ (by decide : 2 ≤ (100 : ℕ))).trans
      ((le_mul_of_one_le_left zero_le hGron).trans hAd))
  have hG₀ : curvNorm S I.B F 0 I.T 0 ≤ ENNReal.ofReal G := calc
    _ ≤ P := le_add_self
    _ ≤ P ^ (2 : ℕ) := by
      rw [pow_two]
      exact le_mul_of_one_le_left zero_le le_self_add
    _ ≤ _ := hP₂
  have hG₁ : curvNorm S I.B F 0 I.T 0 * P ≤ ENNReal.ofReal G :=
    (mul_le_mul_left (show curvNorm S I.B F 0 I.T 0 ≤ P from le_add_self) P).trans
      (by rw [← pow_two]; exact hP₂)
  let D₀ := s⁻¹ * G
  let D₁ := D * G * s ^ (-(3 / 2 : ℝ))
  have hG : 0 ≤ G := Real.rpow_nonneg hI.2.2.1.1.le _
  have hD₀ : 0 ≤ D₀ := by dsimp [D₀]; positivity
  have hD₁ : 0 ≤ D₁ := by dsimp [D₁, D]; positivity
  have hFlow := hI.2.2.2.2.1.1.2.1
  have hF₀ (r : ℝ) (hr : r ∈ Ioc s t) (x : Torus2) :
      twoFormNorm (twoFormDerivativeWord S I.B F [] r x) ≤ D₀ := by
    have hr₀ := hs.trans hr.1
    apply (ENNReal.ofReal_le_ofReal_iff hD₀).mp
    change ENNReal.ofReal (twoFormNorm (curvature S (I.B r) x)) ≤ _
    rw [show ENNReal.ofReal D₀ = ENNReal.ofReal s⁻¹ * ENNReal.ofReal G from
      ENNReal.ofReal_mul (inv_nonneg.mpr hs.le)]
    exact (le_iSup (fun x => ENNReal.ofReal (twoFormNorm (curvature S (I.B r) x))) x).trans
      ((iSup_twoFormNorm_curvature_le_inv_mul_curvNorm S hFlow ⟨hr₀, hr.2.trans ht⟩).trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (inv_anti₀ hs hr.1.le)) hG₀))
  have hF₁ (j : Fin 2) (r : ℝ) (hr : r ∈ Ioc s t) (x : Torus2) :
      twoFormNorm (twoFormDerivativeWord S I.B F [j] r x) ≤ D₁ := by
    have hr₀ := hs.trans hr.1
    have hA' := hA hI.2.2.1.1 (hI.2.2.1.2.trans hT₀) hFlow ⟨hr₀, hr.2.trans ht⟩
    have hWord : covariantDerivativeWords 1 = [[0], [1]] := rfl
    simp only [zero_add, hWord, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Nat.cast_one, Nat.add_one_sub_one, pow_one, one_div] at hA'
    apply (ENNReal.ofReal_le_ofReal_iff hD₁).mp
    let f (i : Fin 2) (y : Torus2) :=
      ENNReal.ofReal (twoFormNorm (twoFormDerivativeWord S I.B F [i] r y))
    have hh : ENNReal.ofReal (twoFormNorm (twoFormDerivativeWord S I.B F [j] r x)) ≤
        ENNReal.ofReal A * curvNorm S I.B F 0 I.T 0 * P * ENNReal.ofReal (r ^ (-(3 / 2 : ℝ))) :=
      calc
        _ ≤ (⨆ y, f 0 y) + (⨆ y, f 1 y) :=
          (Fin.forall_fin_two (p := fun i => f i x ≤ (⨆ y, f 0 y) + (⨆ y, f 1 y))).2
            ⟨(le_iSup (f 0) x).trans le_self_add, (le_iSup (f 1) x).trans le_add_self⟩ j
        _ ≤ _ := by
          simpa only [f, F, P, show -(1 + (2 : ℝ)⁻¹) = -(3 / 2 : ℝ) by norm_num] using hA'
    rw [show ENNReal.ofReal D₁ = ENNReal.ofReal D * ENNReal.ofReal G *
      ENNReal.ofReal (s ^ (-(3 / 2 : ℝ))) by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]]
    refine hh.trans ?_
    rw [mul_assoc (ENNReal.ofReal A)]
    exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) hG₁)
      (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hs hr.1.le (by norm_num)))
  exact ⟨hF₀, hF₁⟩

/-- Internal. For admissible data, the short curvature subslab has linear lag gain.
The first-derivative term has an additional half-power of lag. -/
theorem cutoffQuadraticShortSlab_curvNorm_le (S : YMHSetting n 𝔤 V) :
    ∃ C > (0 : ℝ), ∀ {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω]
      (I : Inputs S χ Ω) {C₀ ϰ T₀ s t : ℝ}, 0 ≤ C₀ →
        T₀ ≤ 1 / 128 → I.Admissible C₀ ϰ T₀ → 0 < s → s < t → t ≤ I.T →
        let τ := t - s
        curvNorm S I.B (fun r => curvature S (I.B r)) s t 1 ≤ ENNReal.ofReal
          (C * I.T ^ (-deltaLossOf ϰ) * (s⁻¹ * τ + s ^ (-(3 / 2 : ℝ)) * τ ^ (3 / 2 : ℝ))) := by
  obtain ⟨D, hD, h⟩ := cutoffQuadraticShortSlab_pointwise S
  let C := max 2 (4 * D)
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro χ Ω _ I C₀ ϰ T₀ s t hC₀ hT₀ hI hs hst ht τ
  let G := I.T ^ (-deltaLossOf ϰ)
  let D₀ := s⁻¹ * G
  let D₁ := D * G * s ^ (-(3 / 2 : ℝ))
  have hG : 0 ≤ G := Real.rpow_nonneg hI.2.2.1.1.le _
  have hD₀ : 0 ≤ D₀ := by dsimp [D₀]; positivity
  have hD₁ : 0 ≤ D₁ := by dsimp [D₁]; positivity
  obtain ⟨hF₀, hF₁⟩ := h I hC₀ hT₀ hI hs hst ht
  refine (curvNorm_one_shortSlab_le S I.B (fun r => curvature S (I.B r))
    hst hD₀ hD₁ hF₀ hF₁).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hτ : 0 ≤ τ := sub_nonneg.mpr hst.le
  calc
    _ = 2 * (G * (s⁻¹ * τ)) + (4 * D) * (G * (s ^ (-(3 / 2 : ℝ)) * τ ^ (3 / 2 : ℝ))) := by
      dsimp only [D₀, D₁]
      ring
    _ ≤ C * (G * (s⁻¹ * τ)) + C * (G * (s ^ (-(3 / 2 : ℝ)) * τ ^ (3 / 2 : ℝ))) := by
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    _ = _ := by dsimp only [G]; ring

private theorem cross_intervalIntegral_le_const {f : ℝ → ℝ} {s t B : ℝ}
    (hst : s ≤ t) (hB : 0 ≤ B) (h : ∀ r ∈ Ioc s t, 0 ≤ f r ∧ f r ≤ B) :
    (∫ r in s..t, f r) ≤ (t - s) * B := by
  have hL := ofReal_intervalIntegral_le_lintegral hst (fun r hr => (h r hr).1)
  rw [← restrict_Ioc_eq_restrict_Icc] at hL
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.mpr hst) hB)).mp
    (hL.trans (lintegral_le_of_Ioc_pointwise_bound hB
      (fun r hr => ENNReal.ofReal_le_ofReal (h r hr).2)))

/-- Internal. The two integrated coefficients in the leading parametrix error retain
their linear and square-root lag gains on a positive subslab. -/
theorem cutoffQuadraticShortSlab_timeConnection_and_curvatureL2_le
    (S : YMHSetting n 𝔤 V) :
    ∃ C > (0 : ℝ), ∀ {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω]
      (I : Inputs S χ Ω) {C₀ ϰ T₀ s t : ℝ}, 0 ≤ C₀ →
        T₀ ≤ 1 / 128 → I.Admissible C₀ ϰ T₀ → 0 < s → s < t → t ≤ I.T →
        let τ := t - s
        let G := I.T ^ (-deltaLossOf ϰ)
        let A := ∫ r in s..t, ⨆ z : Torus2, ‖covDivCurvature S (I.B r) z‖
        let V := Real.sqrt (∫ r in s..t, (⨆ z : Torus2, ‖curvature S (I.B r) z 0 1‖) ^ 2)
        A ≤ C * G * s ^ (-(3 / 2 : ℝ)) * τ ∧ V ≤ G * s⁻¹ * Real.sqrt τ := by
  obtain ⟨C, hC, h⟩ := cutoffQuadraticShortSlab_pointwise S
  refine ⟨2 * C, by positivity, ?_⟩
  intro χ Ω _ I C₀ ϰ T₀ s t hC₀ hT₀ hI hs hst ht τ G A V
  obtain ⟨hF₀, hF₁⟩ := h I hC₀ hT₀ hI hs hst ht
  let D := C * G * s ^ (-(3 / 2 : ℝ))
  have hG₀ : 0 ≤ G := Real.rpow_nonneg hI.2.2.1.1.le _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hG : 0 ≤ G * s⁻¹ := by positivity
  have hτ : 0 ≤ τ := sub_nonneg.mpr hst.le
  have hA : A ≤ τ * (2 * D) := by
    apply cross_intervalIntegral_le_const hst.le (by positivity)
    intro r hr
    refine ⟨Real.iSup_nonneg (fun _ => norm_nonneg _), ciSup_le fun x => ?_⟩
    let g (j : Fin 2) := ‖covD S.bracket (I.B r) j (fun z => curvature S (I.B r) z 0 1) x‖
    have hg (j : Fin 2) : g j ≤ D := by
      rw [show g j = twoFormNorm (twoFormDerivativeWord S I.B
        (fun u => curvature S (I.B u)) [j] r x) from
          (twoFormNorm_covDTwoForm_curvature_eq_norm S (I.B r) j x).symm]
      exact hF₁ j r hr x
    have hnorm : ‖covDivCurvature S (I.B r) x‖ ≤ g 0 + g 1 := by
      apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp
      rw [norm_covDivCurvature_sq]
      change g 0 ^ 2 + g 1 ^ 2 ≤ (g 0 + g 1) ^ 2
      nlinarith only [mul_nonneg (show 0 ≤ g 0 from norm_nonneg _)
        (show 0 ≤ g 1 from norm_nonneg _)]
    exact hnorm.trans ((add_le_add (hg 0) (hg 1)).trans_eq (by ring))
  refine ⟨hA.trans_eq (by dsimp only [D]; ring), ?_⟩
  have hV : (∫ r in s..t, (⨆ z : Torus2, ‖curvature S (I.B r) z 0 1‖) ^ 2) ≤
      τ * (G * s⁻¹) ^ 2 := by
    apply cross_intervalIntegral_le_const hst.le (sq_nonneg _)
    intro r hr
    refine ⟨sq_nonneg _, pow_le_pow_left₀ (Real.iSup_nonneg fun _ => norm_nonneg _) ?_ 2⟩
    apply ciSup_le
    intro x
    rw [← twoFormNorm_curvature_eq_norm S (I.B r) x, mul_comm G]
    exact hF₀ r hr x
  exact (Real.sqrt_le_sqrt hV).trans_eq (by rw [Real.sqrt_mul hτ, Real.sqrt_sq hG, mul_comm])

private theorem cross_slab_lintegral_scale_le {f g : ℝ → ℝ≥0∞} {s t T : ℝ} {K : ℝ≥0∞}
    (hs : 0 ≤ s) (ht : t ≤ T) (hK : K ≠ ⊤)
    (h : ∀ r ∈ Ioc s t, f r ≤ K * g r) :
    (∫⁻ r in Ioc s t, f r) ≤ K * ∫⁻ r in Ioc 0 T, g r := by
  rw [← lintegral_const_mul' _ _ hK]
  exact (setLIntegral_mono' measurableSet_Ioc h).trans
    (lintegral_mono_set fun _ hr => ⟨hs.trans_lt hr.1, hr.2.trans ht⟩)

private theorem cross_slab_lintegral_L2_scale_le {f g : ℝ → ℝ≥0∞} {s t T : ℝ} {K : ℝ≥0∞}
    (hs : 0 ≤ s) (ht : t ≤ T) (hK : K ≠ ⊤)
    (h : ∀ r ∈ Ioc s t, f r ≤ K * g r) :
    (∫⁻ r in Ioc s t, f r ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      K * (∫⁻ r in Ioc 0 T, g r ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have h₂ (r : ℝ) (hr : r ∈ Ioc s t) : f r ^ (2 : ℝ) ≤ K ^ (2 : ℝ) * g r ^ (2 : ℝ) := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    exact ENNReal.rpow_le_rpow (h r hr) (by norm_num)
  have hi := cross_slab_lintegral_scale_le hs ht (K := K ^ (2 : ℝ)) (by simpa using hK) h₂
  refine (ENNReal.rpow_le_rpow hi (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
  norm_num

private theorem cross_slab_lintegral_L1_le_L2 (f : ℝ → ℝ≥0∞) (s t : ℝ) :
    (∫⁻ r in Ioc s t, f r) ≤ ENNReal.ofReal (t - s) ^ (1 / 2 : ℝ) *
      (∫⁻ r in Ioc s t, f r ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [← iSup_lintegral_measurable_le_eq_lintegral f]
  refine iSup_le fun g => iSup_le fun hg => iSup_le fun hgf => ?_
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc s t))
    Real.HolderConjugate.two_two (f := fun _ => 1) measurable_const.aemeasurable hg.aemeasurable
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const,
    Measure.restrict_apply_univ, Real.volume_Ioc] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow
    (lintegral_mono fun r => ENNReal.rpow_le_rpow (hgf r) (by norm_num)) (by norm_num)) zero_le)

private theorem cross_weightedTwoFormSup_timeScale
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (G : ℝ → Torus2 → Fin 2 → Fin 2 → 𝔤)
    (w : List (Fin 2)) (c β r : ℝ) (hr : 0 < r) :
    weightedTwoFormSup S B (fun t x i j => t ^ (-β) • G t x i j) w c 0 r =
      ENNReal.ofReal (r ^ (c - β)) * weightedTwoFormSup S B G w 0 0 r := by
  have hword (i j : Fin 2) :
      covariantDerivativeWord S.bracket (B r) (fun x => r ^ (-β) • G r x i j) w =
        fun x => r ^ (-β) • covariantDerivativeWord S.bracket (B r) (fun x => G r x i j) w x := by
    induction w with
    | nil => rfl
    | cons d w ih =>
      funext x
      simp only [covariantDerivativeWord, ih, covD, torusPartial,
        deriv_fun_const_smul_field, map_smul, smul_add]
  have hc := Real.rpow_nonneg hr.le (-β)
  have hnorm (x : Torus2) :
      twoFormNorm (twoFormDerivativeWord S B (fun t x i j => t ^ (-β) • G t x i j) w r x) =
        r ^ (-β) * twoFormNorm (twoFormDerivativeWord S B G w r x) := by
    unfold twoFormNorm twoFormDerivativeWord
    simp_rw [hword, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, mul_pow, ← Finset.mul_sum]
    rw [mul_left_comm (1 / 2 : ℝ), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
  simp only [weightedTwoFormSup, sub_zero, hnorm, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  simp_rw [ENNReal.ofReal_mul hc]
  rw [← ENNReal.mul_iSup, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le c),
    ← Real.rpow_add hr, sub_eq_add_neg]

/-- Internal. On a positive subslab the weighted order-one norm gains the
square root of the lag while retaining the source-time power. -/
theorem curvNorm_one_subslab_le_weighted_sqrtLag
    (S : YMHSetting n 𝔤 V) {B : ℝ → Torus2 → OneFormVal 𝔤} {s t T α : ℝ}
    (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (hα : α ∈ Icc 0 1) :
    let F (r : ℝ) := curvature S (B r)
    curvNorm S B F s t 1 ≤ ENNReal.ofReal (2 * Real.sqrt (t - s) * s ^ (-α / 2)) *
      curvNorm S B (fun r x i j => r ^ (-(1 - α) / 2) • F r x i j) 0 T 1 := by
  intro F
  let β := (1 - α) / 2
  let δ := t - s
  let F' (r : ℝ) (x : Torus2) (i j : Fin 2) := r ^ (-β) • F r x i j
  let K := ENNReal.ofReal (Real.sqrt δ * s ^ (-α / 2))
  let L₁ (G : ℝ → Torus2 → Fin 2 → Fin 2 → 𝔤) (w : List (Fin 2)) (c a b : ℝ) :=
    ∫⁻ r in Ioc a b, weightedTwoFormSup S B G w c a r
  let L₂ (G : ℝ → Torus2 → Fin 2 → Fin 2 → 𝔤) (w : List (Fin 2)) (c a b : ℝ) :=
    (∫⁻ r in Ioc a b, weightedTwoFormSup S B G w c a r ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
  let M := curvNorm S B F' 0 T 1
  have hδ : 0 < δ := sub_pos.mpr hst
  have hK : K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hRatio (w : List (Fin 2)) (c : ℝ) (hc : 1 / 2 ≤ c) (r : ℝ) (hr : r ∈ Ioc s t) :
      weightedTwoFormSup S B F w c s r ≤ K * weightedTwoFormSup S B F' w c 0 r := by
    have hsr := sub_pos.mpr hr.1
    have hr₀ := hs.trans hr.1
    have h₀ : 0 ≤ Real.sqrt δ * s ^ (-α / 2) := by positivity
    have h₁ : (r - s) ^ c ≤ (Real.sqrt δ * s ^ (-α / 2)) * r ^ (c - β) := calc
      _ = Real.sqrt (r - s) * (r - s) ^ (c - 1 / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hsr]
        congr 1
        ring
      _ ≤ Real.sqrt δ * r ^ (c - 1 / 2) :=
        mul_le_mul (Real.sqrt_le_sqrt (sub_le_sub_right hr.2 s))
          (Real.rpow_le_rpow hsr.le (sub_le_self _ hs.le) (sub_nonneg.mpr hc))
          (Real.rpow_nonneg hsr.le _) (Real.sqrt_nonneg _)
      _ = Real.sqrt δ * (r ^ (-α / 2) * r ^ (c - β)) := by
        rw [← Real.rpow_add hr₀]
        congr 2
        dsimp [β]
        ring
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hs hr.1.le (show -α / 2 ≤ 0 by linarith [hα.1]))
          (Real.sqrt_nonneg δ)) (Real.rpow_nonneg hr₀.le _)
    rw [show weightedTwoFormSup S B F' w c 0 r =
      ENNReal.ofReal (r ^ (c - β)) * weightedTwoFormSup S B F w 0 0 r from
        cross_weightedTwoFormSup_timeScale S B F w c β r hr₀, ← mul_assoc,
      show K = ENNReal.ofReal (Real.sqrt δ * s ^ (-α / 2)) from rfl, ← ENNReal.ofReal_mul h₀]
    simpa only [weightedTwoFormSup, Real.rpow_zero, ENNReal.ofReal_one, one_mul] using
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal h₁)
        (weightedTwoFormSup S B F w 0 0 r))
  have hl₁ (w : List (Fin 2)) (c : ℝ) (hc : 1 / 2 ≤ c) :
      L₁ F w c s t ≤ K * L₁ F' w c 0 T :=
    cross_slab_lintegral_scale_le hs.le ht hK (hRatio w c hc)
  have hl₂ (w : List (Fin 2)) (c : ℝ) (hc : 1 / 2 ≤ c) :
      L₂ F w c s t ≤ K * L₂ F' w c 0 T :=
    cross_slab_lintegral_L2_scale_le hs.le ht hK (hRatio w c hc)
  have hnorm (G : ℝ → Torus2 → Fin 2 → Fin 2 → 𝔤) (a b : ℝ) :
      curvNorm S B G a b 1 =
        (L₂ G [] (1 / 2) a b + L₁ G [] 0 a b) +
        ((L₂ G [0] 1 a b + L₁ G [0] (1 / 2) a b) +
          (L₂ G [1] 1 a b + L₁ G [1] (1 / 2) a b)) := by
    rw [curvNorm_eq_Ioc, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : covariantDerivativeWords 0 = [[]] := rfl
    have h1 : covariantDerivativeWords 1 = [[0], [1]] := rfl
    norm_num [L₁, L₂, h0, h1]
  have hZero : L₁ F [] 0 s t ≤ K * M := by
    let f (r : ℝ) := ⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (F r x))
    have hRaw := curvature_L2_le_strongerCurvNorm_internal S hs hst.le ht hα B
    have hSq : (∫⁻ r in Ioc s t, f r ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (s ^ (-α / 2)) * M := by
      rw [restrict_Ioc_eq_restrict_Icc]
      simpa only [f, F, M, F', β, neg_div] using hRaw
    have hL : L₁ F [] 0 s t = ∫⁻ r in Ioc s t, f r := by
      simp only [L₁, f, weightedTwoFormSup, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
      rfl
    rw [hL]
    refine ((cross_slab_lintegral_L1_le_L2 f s t).trans
      (mul_le_mul_of_nonneg_left hSq zero_le)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_pos hδ, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _), ← Real.sqrt_eq_rpow]
  let A := L₂ F [] (1 / 2) s t +
    ((L₂ F [0] 1 s t + L₁ F [0] (1 / 2) s t) + (L₂ F [1] 1 s t + L₁ F [1] (1 / 2) s t))
  have hA : A ≤ K * M := by
    dsimp only [A, M]
    rw [hnorm]
    simp only [mul_add]
    exact add_le_add ((hl₂ [] _ le_rfl).trans le_self_add)
      (add_le_add (add_le_add (hl₂ [0] _ (by norm_num)) (hl₁ [0] _ le_rfl))
        (add_le_add (hl₂ [1] _ (by norm_num)) (hl₁ [1] _ le_rfl)))
  rw [show -(1 - α) / 2 = -β by dsimp [β]; ring]
  change curvNorm S B F s t 1 ≤ ENNReal.ofReal (2 * Real.sqrt δ * s ^ (-α / 2)) * M
  rw [show (2 * Real.sqrt δ * s ^ (-α / 2)) =
    2 * (Real.sqrt δ * s ^ (-α / 2)) by ring, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat, mul_assoc, two_mul]
  have hEq : curvNorm S B F s t 1 = A + L₁ F [] 0 s t := by
    rw [hnorm]
    dsimp only [A]
    ac_rfl
  rw [hEq]
  exact add_le_add hA hZero

end ShortSlabCurvature

section CommonChartTrace

private theorem cross_paraGaussian_mono {a b τ : ℝ} (hab : a ≤ b) (hτ : 0 < τ)
    (k : ℕ) (x y : Torus2) : paraGaussian b τ k x y ≤ paraGaussian a τ k x y := by
  unfold paraGaussian
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hτ.le _)
  exact Real.exp_le_exp.mpr (neg_le_neg
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hab (sq_nonneg _)) hτ.le))

private theorem cross_paraGaussian_mul_le {c τ : ℝ} (hc : 0 ≤ c) (hτ : 0 < τ) (x y : Torus2) :
    paraGaussian c τ 0 x y * paraGaussian c τ 1 x y ≤ paraGaussian c τ 3 x y := by
  let e := Real.exp (-(c * dist x y ^ 2 / τ))
  have he : 0 ≤ e := Real.exp_nonneg _
  have he₁ : e ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.mpr (by positivity))
  simp only [paraGaussian, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  change (τ ^ (-((0 : ℝ) + 2) / 2) * e) * (τ ^ (-((1 : ℝ) + 2) / 2) * e) ≤
    τ ^ (-((3 : ℝ) + 2) / 2) * e
  calc
    _ = τ ^ (-((3 : ℝ) + 2) / 2) * (e * e) := by
      rw [mul_mul_mul_comm, ← Real.rpow_add hτ]
      congr 2
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right he he₁)
      (Real.rpow_nonneg hτ.le _)

/-- Internal. On the common chart the trace-zero quadratic density is bounded
using the two value and gradient parametrix errors. -/
theorem cutoffQuadraticRawTrace_norm_le_commonChart
    (S : YMHSetting n 𝔤 V) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hTrace : ∑ i, Q (stdOrthonormalBasis ℝ Y i) (stdOrthonormalBasis ℝ Y i) = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ C₀ : ℝ in atTop, ∃ D > (0 : ℝ),
      ∀ {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω)
        {ϰ T₀ s t : ℝ}, T₀ ≤ 1 → kappaOf ϰ ∈ Icc 0 (1 / 2) → I.Admissible C₀ ϰ T₀ →
          0 < s → s < t → t ≤ I.T → ∀ (k : Fin 2) (x y : Torus2),
          dist x y < 1 / 20 →
          let τ := t - s
          let β := 1 / 2 - kappaOf ϰ
          ‖cutoffQuadraticRawTrace I Q k (t, x) (s, y)‖ ≤
            D * (I.T ^ (-deltaLossOf ϰ)) ^ 2 *
              (τ ^ (-(5 / 2 : ℝ)) * Real.exp (-(c * dist x y ^ 2 / τ))) *
              (I.T ^ (-β) * s ^ (-kappaOf ϰ) * Real.sqrt τ + I.T ^ (-β) * τ ^ β) := by
  obtain ⟨c₁, hc₁, hGrad⟩ := exists_paraNoiseGradient_near_le S
  obtain ⟨c₂, hc₂, _, hRaw⟩ := exists_paraNoiseRows_le_gaussian S
  obtain ⟨F, hF, hFlat⟩ := exists_abs_paraFlatGradient_le_gaussian S
  obtain ⟨A, hA, hTraceBound⟩ := cutoffQuadraticRawTrace_norm_le_of_traceZero
    (S := S) Q hTrace
  let c := min c₁ (min c₂ (1 / 64))
  have hc : 0 < c := lt_min hc₁ (lt_min hc₂ (by norm_num))
  refine ⟨c, hc, ?_⟩
  filter_upwards [hGrad, hRaw, exists_paraNoiseValue_near_le S] with C₀ hGrad hRaw hVal
  obtain ⟨G₁, hG₁, hGrad⟩ := hGrad
  obtain ⟨G₂, hG₂, hRaw⟩ := hRaw
  obtain ⟨G₀, hG₀, hVal⟩ := hVal
  refine ⟨A * (G₂ * G₁ + G₀ * F), by positivity, ?_⟩
  intro χ Ω _ I ϰ T₀ s t hT₀ hκ hI hs hst ht k x y hNear τ β
  obtain ⟨z, rfl⟩ := torusProj_surjective y
  let hB := hI.2.2.2.2.1.1.2.1.1.continuousOn.mono
    (prod_mono (show Icc s I.T ⊆ Ioc 0 I.T from fun _ h => ⟨hs.trans_le h.1, h.2⟩) Subset.rfl)
  let U := paraRayTransport (yAct S) (yAct_bracket_and_skew S).2
    hB z (centredCellLift z x) hst.le ht
  let K := yKernel I.q I.p s (torusProj z) t x
  let L := covDTerminalKernel (kernelConnection (yAct S) (I.B t) k) k
    (yKernel I.q I.p s (torusProj z) t) x
  let a := torusHeatKernel τ (x - torusProj z)
  let b := torusPartial k (torusHeatKernel τ) (x - torusProj z)
  let G := I.T ^ (-deltaLossOf ϰ)
  let V₀ := paraGaussian c τ 0 x (torusProj z)
  let V₁ := paraGaussian c τ 1 x (torusProj z)
  let J := I.T ^ (-β) * s ^ (-kappaOf ϰ) * Real.sqrt τ + I.T ^ (-β) * τ ^ β
  have hτ : 0 < τ := sub_pos.mpr hst
  have hτ₁ : τ ≤ 1 := (sub_le_self t hs.le).trans (ht.trans (hI.2.2.1.2.trans hT₀))
  have hG : 0 ≤ G := Real.rpow_nonneg hI.2.2.1.1.le _
  have hGone : 1 ≤ G :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hI.2.2.1.1 (hI.2.2.1.2.trans hT₀)
      (neg_nonpos.mpr (by unfold deltaLossOf; positivity))
  have hJ : 0 ≤ J := add_nonneg
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg hI.2.2.1.1.le _) (Real.rpow_nonneg hs.le _))
      (Real.sqrt_nonneg τ))
    (mul_nonneg (Real.rpow_nonneg hI.2.2.1.1.le _) (Real.rpow_nonneg hτ.le _))
  have hU : U.toContinuousLinearMap =
      transportAlongRay (yAct S) (yAct_bracket_and_skew S).2
        hB z τ (centredCellLift z x - z) 1 :=
    paraRayTransport_toContinuousLinearMap (yAct S) (yAct_bracket_and_skew S).2
      hB z (centredCellLift z x) hst.le ht
  have hK : ‖K‖ ≤ G₂ * G * V₀ :=
    (hRaw I hI hT₀ hκ hs hst ht [] (by simp) x (torusProj z)).2.trans
      (mul_le_mul_of_nonneg_left (cross_paraGaussian_mono
        ((min_le_right _ _).trans (min_le_left _ _)) hτ 0 x (torusProj z)) (by positivity))
  have hE₀ : ‖K - a • U.toContinuousLinearMap‖ ≤ G₀ * G * V₀ * J := by
    rw [hU]
    apply (hVal I hI hT₀ hκ hs hst ht z x hNear).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cross_paraGaussian_mono
      ((min_le_right _ _).trans (min_le_right _ _)) hτ 0 x (torusProj z)) (by positivity)) hJ
  have hE₁ : ‖L - b • U.toContinuousLinearMap‖ ≤ G₁ * G * V₁ * J := by
    rw [hU]
    apply (hGrad I hI hT₀ hκ hs hst ht k z x hNear).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (cross_paraGaussian_mono (min_le_left _ _) hτ 1 x (torusProj z)) (by positivity)) hJ
  have hb : |b| ≤ F * G * V₁ := by
    refine (hFlat hτ hτ₁ k x (torusProj z)).trans ?_
    have hflat : F * τ ^ (-(3 / 2 : ℝ)) * Real.exp (-(dist x (torusProj z) ^ 2 / (16 * τ))) =
        F * paraGaussian (1 / 16) τ 1 x (torusProj z) := by
      unfold paraGaussian
      rw [Nat.cast_one, show -((1 : ℝ) + 2) / 2 = -(3 / 2 : ℝ) by norm_num, mul_assoc]
      congr 3
      field_simp
    rw [hflat]
    exact mul_le_mul (le_mul_of_one_le_right hF.le hGone)
      (cross_paraGaussian_mono
        (((min_le_right _ _).trans (min_le_right _ _)).trans (by norm_num)) hτ 1 x (torusProj z))
      (by unfold paraGaussian; positivity) (by positivity)
  have hL : covD (kernelTerminalAction (yAct S)) (I.B t) k
      (yKernel I.q I.p s (torusProj z) t) x = L := rfl
  have hT := hTraceBound I k (t, x) (s, torusProj z) U a b
  dsimp only at hT
  rw [hL] at hT
  refine hT.trans ?_
  calc
    _ ≤ A * ((G₂ * G * V₀) * (G₁ * G * V₁ * J) + (G₀ * G * V₀ * J) * (F * G * V₁)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul hK hE₁ (norm_nonneg _) (by dsimp [V₀, paraGaussian]; positivity))
        (mul_le_mul hE₀ hb (abs_nonneg _) (by dsimp [V₀, paraGaussian]; positivity))) hA.le
    _ = (A * (G₂ * G₁ + G₀ * F) * G ^ 2 * J) * (V₀ * V₁) := by ring
    _ ≤ (A * (G₂ * G₁ + G₀ * F) * G ^ 2 * J) * paraGaussian c τ 3 x (torusProj z) :=
      mul_le_mul_of_nonneg_left (cross_paraGaussian_mul_le hc.le hτ _ _) (by positivity)
    _ = _ := by
      simp only [paraGaussian, Nat.cast_ofNat, show -((3 : ℝ) + 2) / 2 = -(5 / 2 : ℝ) by norm_num]
      dsimp only [G, J]
      ring

private theorem cross_farGaussian_le_sqrt {c τ r : ℝ} (hc : 0 < c) (hτ : 0 < τ)
    (hr : 0 < r) (x y : Torus2) (hfar : r ≤ dist x y) :
    paraGaussian c τ 3 x y ≤ (6 / (c * r ^ 2) ^ 3) * Real.sqrt τ := by
  let a := c * r ^ 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hE : Real.exp (-(a / τ)) ≤ (6 / a ^ 3) * τ ^ 3 := by
    have hcub := Real.pow_div_factorial_le_exp (x := a / τ) (by positivity) 3
    have hw : ((6 / a ^ 3) * τ ^ 3)⁻¹ ≤ Real.exp (a / τ) := by
      convert hcub using 1
      norm_num
      field_simp
    rw [Real.exp_neg]
    simpa only [inv_inv] using (inv_le_inv₀ (Real.exp_pos _) (by positivity)).2 hw
  have hExp : Real.exp (-(c * dist x y ^ 2 / τ)) ≤ Real.exp (-(a / τ)) := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr.le hfar _) hc.le) hτ.le
  have hexp : -((3 : ℝ) + 2) / 2 = -(5 / 2) := by norm_num
  rw [paraGaussian, Nat.cast_ofNat, hexp]
  calc
    _ ≤ τ ^ (-(5 / 2 : ℝ)) * ((6 / a ^ 3) * τ ^ 3) :=
      mul_le_mul_of_nonneg_left (hExp.trans hE) (Real.rpow_nonneg hτ.le _)
    _ = (6 / a ^ 3) * Real.sqrt τ := by
      rw [Real.sqrt_eq_rpow, mul_left_comm, ← Real.rpow_natCast (x := τ), ← Real.rpow_add hτ]
      norm_num

/-- Internal. Away from the common chart the raw quadratic density gains a half-power
of lag directly from the Gaussian rows. -/
theorem cutoffQuadraticRawTrace_norm_le_offChart
    (S : YMHSetting n 𝔤 V) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hTrace : ∑ i, Q (stdOrthonormalBasis ℝ Y i) (stdOrthonormalBasis ℝ Y i) = 0) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ D > (0 : ℝ),
      ∀ {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω)
        {ϰ T₀ s t : ℝ}, T₀ ≤ 1 → kappaOf ϰ ∈ Icc 0 (1 / 2) → I.Admissible C₀ ϰ T₀ →
          0 < s → s < t → t ≤ I.T → ∀ (k : Fin 2) (x y : Torus2),
          1 / 20 ≤ dist x y → ‖cutoffQuadraticRawTrace I Q k (t, x) (s, y)‖ ≤
            D * (I.T ^ (-deltaLossOf ϰ)) ^ 2 * Real.sqrt (t - s) := by
  obtain ⟨c, hc, _, hRaw⟩ := exists_paraNoiseRows_le_gaussian S
  obtain ⟨A, hA, hTraceBound⟩ := cutoffQuadraticRawTrace_norm_le_of_traceZero
    (S := S) Q hTrace
  filter_upwards [hRaw] with C₀ hRaw
  obtain ⟨G, hG, hRaw⟩ := hRaw
  let E := 6 / (c * (1 / 20 : ℝ) ^ 2) ^ 3
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨A * G ^ 2 * E, by positivity, ?_⟩
  intro χ Ω _ I ϰ T₀ s t hT₀ hκ hI hs hst ht k x y hfar
  let τ := t - s
  let F := I.T ^ (-deltaLossOf ϰ)
  let K := yKernel I.q I.p s y t x
  let L := covD (kernelTerminalAction (yAct S)) (I.B t) k (yKernel I.q I.p s y t) x
  have hτ : 0 < τ := sub_pos.mpr hst
  have hF : 0 ≤ F := Real.rpow_nonneg hI.2.2.1.1.le _
  have hK : ‖K‖ ≤ G * F * paraGaussian c τ 0 x y :=
    (hRaw I hI hT₀ hκ hs hst ht [] (by simp) x y).2
  have hL : ‖L‖ ≤ G * F * paraGaussian c τ 1 x y :=
    (hRaw I hI hT₀ hκ hs hst ht [k] (by simp) x y).2
  have hT := hTraceBound I k (t, x) (s, y) (LinearIsometryEquiv.refl ℝ Y) 0 0
  change ‖cutoffQuadraticRawTrace I Q k (t, x) (s, y)‖ ≤
    A * (‖K‖ * ‖L - (0 : ℝ) • _‖ + ‖K - (0 : ℝ) • _‖ * |(0 : ℝ)|) at hT
  simp only [zero_smul, sub_zero, abs_zero, mul_zero, add_zero] at hT
  refine hT.trans ?_
  calc
    _ ≤ A * ((G * F * paraGaussian c τ 0 x y) * (G * F * paraGaussian c τ 1 x y)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hK hL (norm_nonneg _) (by
        unfold paraGaussian; positivity)) hA.le
    _ = A * G ^ 2 * F ^ 2 * (paraGaussian c τ 0 x y * paraGaussian c τ 1 x y) := by ring
    _ ≤ A * G ^ 2 * F ^ 2 * (E * Real.sqrt τ) :=
      mul_le_mul_of_nonneg_left ((cross_paraGaussian_mul_le hc.le hτ x y).trans
        (cross_farGaussian_le_sqrt hc hτ (by norm_num) x y hfar)) (by positivity)
    _ = _ := by ring

end CommonChartTrace

section TupleDecay

private theorem sqrt_crossLagWidth_le {d R α : ℝ} (hd : 0 ≤ d) (hR : 0 < R)
    (hα : α ∈ Icc 0 (1 / 2)) : Real.sqrt (d * min d R) ≤ d ^ (1 - α) * R ^ α := by
  rcases hd.eq_or_lt with h | hd
  · subst d
    have h₀ : 1 - α ≠ 0 := by linarith [hα.2]
    simp [Real.zero_rpow h₀]
  have hm := lt_min hd hR
  have hmin : min d R ≤ d ^ (1 - 2 * α) * R ^ (2 * α) := by
    calc
      _ = (min d R) ^ ((1 - 2 * α) + 2 * α) := by
        rw [show (1 - 2 * α) + 2 * α = 1 by ring, Real.rpow_one]
      _ = _ := Real.rpow_add hm _ _
      _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hm.le (min_le_left _ _) (by linarith [hα.2]))
        (Real.rpow_le_rpow hm.le (min_le_right _ _) (by linarith [hα.1]))
        (Real.rpow_nonneg hm.le _) (Real.rpow_nonneg hd.le _)
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hmin hd.le)).trans_eq ?_
  rw [show d * (d ^ (1 - 2 * α) * R ^ (2 * α)) =
      (d ^ (1 : ℝ) * d ^ (1 - 2 * α)) * R ^ (2 * α) by rw [Real.rpow_one]; ring,
    ← Real.rpow_add hd, Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hd.le, ← Real.rpow_mul hR.le]
  congr 2 <;> ring

/-- Internal. The primitive interval bound has geometric decay at the
largest band after using the compatible-band condition. -/
theorem cutoffCross_interval_scale_decay
    {K L M N d α : ℝ} (hK : 0 < K) (hL : 0 < L) (hN : 0 < N)
    (hLK : L ≤ 16 * K) (hd : 0 ≤ d) (hα : α ∈ Icc 0 (1 / 2)) :
    let R := 16 / K ^ 2 + 16 / N ^ 2
    let H := max (max M L) (max K N)
    Real.sqrt (d * min d (2 * R)) * (L ^ 3 * N / (max M L ^ 2 * max K N ^ 2)) ≤
      32768 * (d ^ (1 - α) * H ^ (-2 * α)) := by
  intro R H
  let s := min K N
  let U := L ^ 3 * N / (max M L ^ 2 * max K N ^ 2)
  have hs : 0 < s := lt_min hK hN
  have hR : 0 < R := by dsimp [R]; positivity
  have hH : 0 < H := hK.trans_le ((le_max_left K N).trans (le_max_right _ _))
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hr : 2 * R ≤ 64 * s ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hs.le, Real.rpow_two]
    have h₁ : 16 / K ^ 2 ≤ 16 / s ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hs)
        (pow_le_pow_left₀ hs.le (min_le_left _ _) 2)
    have h₂ : 16 / N ^ 2 ≤ 16 / s ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hs)
        (pow_le_pow_left₀ hs.le (min_le_right _ _) 2)
    dsimp only [R]
    rw [show 64 * (s ^ 2)⁻¹ = 2 * (16 / s ^ 2 + 16 / s ^ 2) by ring]
    linarith
  have hrα : (2 * R) ^ α ≤ 8 * s ^ (-2 * α) := by
    refine (Real.rpow_le_rpow (by positivity) hr hα.1).trans ?_
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hs.le _), ← Real.rpow_mul hs.le]
    have hpow : (64 : ℝ) ^ α ≤ 8 := by
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) hα.2).trans_eq ?_
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).2 (by norm_num)
    exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hs.le _)
  have hU' : U ≤ 256 * min L N / H := cutoffCross_rowScale_le hK hL hN hLK
  have hGain : min L N / H * s ^ (-2 * α) ≤ 16 * H ^ (-2 * α) :=
    cutoffCross_primitiveScale_le hK hN hLK hα.2
  change Real.sqrt (d * min d (2 * R)) * U ≤ _
  calc
    _ ≤ d ^ (1 - α) * ((2 * R) ^ α) * U :=
      mul_le_mul_of_nonneg_right (sqrt_crossLagWidth_le hd (by positivity) hα) hU
    _ ≤ d ^ (1 - α) * (8 * s ^ (-2 * α)) * (256 * min L N / H) := by gcongr
    _ = 2048 * (d ^ (1 - α) * (min L N / H * s ^ (-2 * α))) := by ring
    _ ≤ 2048 * (d ^ (1 - α) * (16 * H ^ (-2 * α))) := by gcongr
    _ = _ := by ring

/-- Internal. Actual tested Duhamel-first tuples have primitive moment decay
at the largest scale on the compatible band region. -/
theorem cutoffCrossBand_interval_decay (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    UniformBound S χ (fun I ϰ C =>
      ∀ (ℓ : Y₂ →L[ℝ] ℝ) (k l : Fin 2) (m jK jL jM jN : ℕ),
        let K := (2 : ℝ) ^ jK
        let L := (2 : ℝ) ^ jL
        let M := (2 : ℝ) ^ jM
        let N := (2 : ℝ) ^ jN
        let H := max (max M L) (max K N)
        L ≤ 16 * K →
        ∀ (x : Torus2) (a b α p : ℝ), 0 ≤ a → a ≤ b → b ≤ I.T →
          α ∈ Icc 0 (1 / 2) → 2 ≤ p →
          eLpNorm (fun ω => ∫ t in a..b,
            ℓ (∫ η, cutoffCrossBandTensor I ϰ Q k l m jK jL jM jN (t, x) ω η ∂I.P))
            (ENNReal.ofReal p) I.P ≤ ENNReal.ofReal
              (C * ‖ℓ‖ * (I.T ^ (-deltaLossOf ϰ)) ^ 4 *
                Real.sqrt (p + 2) * (b - a) ^ (1 - α) * H ^ (-2 * α))) := by
  unfold UniformBound
  filter_upwards [cutoffCrossBand_interval_moments S hχ Q] with C₀ h
  obtain ⟨C, c, hC, hc, h⟩ := h
  let C' := 32768 * C * Real.sqrt ((32 * Real.pi / c) ^ 5)
  have hC' : 0 < C' := by dsimp [C']; positivity
  filter_upwards [h] with ϰ h
  obtain ⟨T₀, hT₀, h⟩ := h
  refine ⟨T₀, hT₀, C', hC', ?_⟩
  intro Ω _ I hI ℓ k l m jK jL jM jN K L M N H hLK x a b α p ha hab hb hα hp
  obtain ⟨_, _, hPrimitive⟩ := h I hI ℓ k l jK jL jM jN
  refine ((hPrimitive m x a b ha hab hb).2.2 p hp).trans ?_
  apply ENNReal.ofReal_le_ofReal
  let G := C * ‖ℓ‖ * (I.T ^ (-deltaLossOf ϰ)) ^ 4
  let R := 16 / K ^ 2 + 16 / N ^ 2
  let U := L ^ 3 * N / (max M L ^ 2 * max K N ^ 2)
  let V := Real.sqrt ((32 * Real.pi / c) ^ 5)
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hU : 0 ≤ U := by dsimp [U, K, L, M, N]; positivity
  have hS := cutoffCross_interval_scale_decay (K := K) (L := L) (M := M) (N := N)
    (d := b - a)
    (by dsimp [K]; positivity) (by dsimp [L]; positivity) (by dsimp [N]; positivity)
    hLK (sub_nonneg.mpr hab) hα
  change Real.sqrt (p + 2) * Real.sqrt (((b - a) * min (b - a) (2 * R)) *
      ((32 * Real.pi / c) ^ 5 * (G * L ^ 3 * N / (max M L ^ 2 * max K N ^ 2)) ^ 2)) ≤ _
  rw [show G * L ^ 3 * N / (max M L ^ 2 * max K N ^ 2) = G * U by dsimp only [U]; ring]
  rw [Real.sqrt_mul (mul_nonneg (sub_nonneg.mpr hab) (le_min (sub_nonneg.mpr hab)
    (by dsimp [R, K, N]; positivity))),
    Real.sqrt_mul (by positivity : 0 ≤ (32 * Real.pi / c) ^ 5),
    Real.sqrt_sq (mul_nonneg hG hU)]
  calc
    _ = (Real.sqrt (p + 2) * V * G) * (Real.sqrt ((b - a) * min (b - a) (2 * R)) * U) := by
      dsimp only [V]
      ring
    _ ≤ (Real.sqrt (p + 2) * V * G) * (32768 * ((b - a) ^ (1 - α) * H ^ (-2 * α))) :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    _ = _ := by dsimp only [V, G, C']; ring

private theorem cross_tupleDecay_eq_geometric
    (K L M N : ℕ) (α : ℝ) :
    ENNReal.ofReal ((max (max ((2 : ℝ) ^ M) ((2 : ℝ) ^ L))
      (max ((2 : ℝ) ^ K) ((2 : ℝ) ^ N))) ^ (-2 * α)) =
      (ENNReal.ofReal ((2 : ℝ) ^ (-α / 2)) ^ 4) ^ max (max K L) (max M N) := by
  have hm : Monotone (fun i : ℕ => (2 : ℝ) ^ i) := pow_right_mono₀ (by norm_num)
  simp_rw [← hm.map_max]
  rw [show max (max M L) (max K N) = max (max K L) (max M N) by ac_rfl, ← pow_mul,
    ← ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) _),
    ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_natCast_mul (by norm_num)]
  push_cast
  congr 2
  ring

/-- Internal. The sum of primitive moments of the actual scalar-tested tuples
over the compatible region has a finite geometric bound. -/
theorem cutoffCrossBand_tsum_interval_moments (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    UniformBound S χ (fun I ϰ C =>
      ∀ (ℓ : Y₂ →L[ℝ] ℝ) (k l : Fin 2) (m : ℕ) (x : Torus2) (a b α p : ℝ),
        0 ≤ a → a ≤ b → b ≤ I.T → α ∈ Ioc 0 (1 / 2) → 2 ≤ p →
        let D := {j : (ℕ × ℕ) × (ℕ × ℕ) //
          (2 : ℝ) ^ j.1.2 ≤ 16 * (2 : ℝ) ^ j.1.1}
        let q := ENNReal.ofReal ((2 : ℝ) ^ (-α / 2))
        let A := ENNReal.ofReal (C * ‖ℓ‖ * (I.T ^ (-deltaLossOf ϰ)) ^ 4 *
          Real.sqrt (p + 2) * (b - a) ^ (1 - α))
        (∑' j : D, eLpNorm (fun ω => ∫ t in a..b,
          ℓ (∫ η, cutoffCrossBandTensor I ϰ Q k l m
            j.1.1.1 j.1.1.2 j.1.2.1 j.1.2.2 (t, x) ω η ∂I.P))
          (ENNReal.ofReal p) I.P) ≤ A * ((1 - q)⁻¹) ^ 4 ∧ A * ((1 - q)⁻¹) ^ 4 ≠ ⊤) := by
  unfold UniformBound
  filter_upwards [cutoffCrossBand_interval_decay S hχ Q] with C₀ h
  filter_upwards [h] with ϰ h
  obtain ⟨T₀, hT₀, C, hC, h⟩ := h
  refine ⟨T₀, hT₀, C, hC, ?_⟩
  intro Ω _ I hI ℓ k l m x a b α p ha hab hb hα hp D q A
  have hq : q < 1 := (ENNReal.ofReal_lt_one).2
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [hα.1]))
  have hSum := tsum_pow_four_max_le hq
  let f (j : (ℕ × ℕ) × (ℕ × ℕ)) := (q ^ 4) ^ max (max j.1.1 j.1.2) (max j.2.1 j.2.2)
  refine ⟨?_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSum.2⟩
  calc
    _ ≤ ∑' j : D, A * f j.1 := by
      apply tsum_le_tsum
      intro j
      have hj := h I hI ℓ k l m j.1.1.1 j.1.1.2 j.1.2.1 j.1.2.2 j.2
        x a b α p ha hab hb ⟨hα.1.le, hα.2⟩ hp
      refine hj.trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity), cross_tupleDecay_eq_geometric]
    _ ≤ ∑' j : (ℕ × ℕ) × (ℕ × ℕ), A * f j :=
      tsum_comp_le_tsum_of_injective Subtype.val_injective (fun j => A * f j)
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right hSum.1 A

/-- Internal. The sum of the compatible tuple primitive differences tends to zero
as both cutoffs pass the Wiener plateaux. -/
theorem cutoffCrossBand_tsum_interval_differences (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    UniformBound S χ (fun I ϰ _ =>
      ∀ (ℓ : Y₂ →L[ℝ] ℝ) (k l : Fin 2) (x : Torus2) (a b α p : ℝ),
        0 ≤ a → a ≤ b → b ≤ I.T → α ∈ Ioc 0 (1 / 2) → 2 ≤ p →
        let J := (ℕ × ℕ) × (ℕ × ℕ)
        let U (m : ℕ) (j : J) (ω : _) := ∫ t in a..b,
          ℓ (∫ η, cutoffCrossBandTensor I ϰ Q k l m
            j.1.1 j.1.2 j.2.1 j.2.2 (t, x) ω η ∂I.P)
        Tendsto (fun mm : ℕ × ℕ => ∑' j : J,
          if (2 : ℝ) ^ j.1.2 ≤ 16 * (2 : ℝ) ^ j.1.1 then
            eLpNorm (U mm.1 j - U mm.2 j) (ENNReal.ofReal p) I.P else 0) atTop (𝓝 0)) := by
  unfold UniformBound
  filter_upwards [cutoffCrossBand_interval_decay S hχ Q,
    cutoffCrossBand_interval_moments S hχ Q] with C₀ hDecay hRows
  obtain ⟨_, _, _, _, hRows⟩ := hRows
  filter_upwards [hDecay, hRows] with ϰ hDecay hRows
  obtain ⟨T₁, hT₁, C, hC, hDecay⟩ := hDecay
  obtain ⟨T₂, hT₂, hRows⟩ := hRows
  refine ⟨min T₁ T₂, ⟨lt_min hT₁.1 hT₂.1, (min_le_left _ _).trans hT₁.2⟩, C, hC, ?_⟩
  intro Ω _ I hI ℓ k l x a b α p ha hab hb hα hp J U
  let q := ENNReal.ofReal ((2 : ℝ) ^ (-α / 2))
  let B := ENNReal.ofReal (C * ‖ℓ‖ * (I.T ^ (-deltaLossOf ϰ)) ^ 4 *
    Real.sqrt (p + 2) * (b - a) ^ (1 - α))
  have hq : q < 1 := ENNReal.ofReal_lt_one.2
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [hα.1]))
  apply tendsto_tsum_crossTupleDifferences_of_geometricPlateau hq
    (C := B + B) (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
  · intro mm j
    split_ifs with hj
    · let g := (q ^ 4) ^ max (max j.1.1 j.1.2) (max j.2.1 j.2.2)
      have h (m : ℕ) : eLpNorm (U m j) (ENNReal.ofReal p) I.P ≤ B * g := by
        refine (hDecay I (cutoffCross_admissible_mono_horizon I hI (min_le_left _ _))
          ℓ k l m j.1.1 j.1.2 j.2.1 j.2.2 hj x a b α p ha hab hb ⟨hα.1.le, hα.2⟩ hp).trans_eq ?_
        rw [ENNReal.ofReal_mul (by positivity), cross_tupleDecay_eq_geometric]
      exact (eLpNorm_sub_le (ENNReal.one_le_ofReal.2 (by linarith))).trans
        ((add_le_add (h mm.1) (h mm.2)).trans_eq (add_mul B B g).symm)
    · exact zero_le
  · intro mm j hm
    split_ifs
    · obtain ⟨F, hF, h⟩ := hRows I (cutoffCross_admissible_mono_horizon I hI (min_le_right _ _))
        ℓ k l j.1.1 j.1.2 j.2.1 j.2.2
      have h₁ := (h mm.1 x a b ha hab hb).2.1
      have h₂ := (h mm.2 x a b ha hab hb).2.1
      rw [hF _ _ hm] at h₁
      have he : U mm.1 j - U mm.2 j =ᵐ[I.P] (0 : Ω → ℝ) := by
        filter_upwards [h₁.trans h₂.symm] with ω hω
        exact sub_eq_zero.mpr hω
      rw [eLpNorm_congr_ae he, eLpNorm_zero]
    · rfl

end TupleDecay

end YangMillsGlobal.Proofs.CutoffEnhancement
