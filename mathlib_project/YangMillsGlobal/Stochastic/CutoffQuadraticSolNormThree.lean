/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffQuadraticSolNormTwo

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Order.ProjIcc
import YangMillsGlobal.Frozen.Params.Lambda1Of
import YangMillsGlobal.LocalTheory.SchauderKernelRows
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.SpaceTimeWordCalculus
import YangMillsGlobal.LocalTheory.WeightedSchauderAssembly
import YangMillsGlobal.Stochastic.CutoffLinearModSolNormTwo
import YangMillsGlobal.Stochastic.CylindricalLagBandSlabBoxes
import YangMillsGlobal.Stochastic.WickBandSum
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Spacetime supremum estimates for the centered cutoff quadratic fields -/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

universe u

variable {n : ℕ} {𝔤 V : Type*} {Ω : Type u} [MeasurableSpace Ω]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

local notation "Y" => NoiseSpace 𝔤 V

/-- Internal. The band forcing has a joint integrable realization with continuous
sample paths and integrable probability slices at every point. -/
theorem eventually_cutoffQuadratic_bandForcing_version (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    UniformBound S χ (fun I ϰ _ =>
      ∀ m N₁ N₂ : ℕ, ∀ k : Fin 2, ∀ Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y,
      let D := Icc (0 : ℝ) I.T × Torus2
      let μ := ((volume : Measure ℝ).comap (Subtype.val : Icc (0 : ℝ) I.T → ℝ)).prod volume
      ∃ f : D × _ → Y, StronglyMeasurable f ∧ Integrable f (μ.prod I.P) ∧
        (∀ ω, Continuous (fun z => f (z, ω))) ∧
        (∀ z : D, Integrable (fun ω => f (z, ω)) I.P) ∧
        ∀ᵐ ω ∂I.P, ∀ z : D,
          f (z, ω) = Q ((I.D ϰ ω m).ansatz.linear N₁ z.1 z.2)
            (covD (yAct S) (I.B z.1) k ((I.D ϰ ω m).ansatz.linear N₂ z.1) z.2)) := by
  classical
  unfold UniformBound
  filter_upwards [cutoffLinearWord_moments S hχ] with C₀ hmom
  have hpos : ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), 0 < ϰ := eventually_mem_nhdsWithin
  have hsmall : ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ϰ < 1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hmom, hpos, hsmall] with ϰ h hϰ hϰ₁
  obtain ⟨T₀, hT₀, C, hC, h⟩ := h
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ _
  have hκ₁ : kappaOf ϰ < 1 := pow_lt_one₀ hϰ.le hϰ₁ (by decide)
  refine ⟨T₀, hT₀, C, hC, ?_⟩
  intro Ω _ I hI m N₁ N₂ k Q D μ
  let : IsProbabilityMeasure I.P := hI.1
  let : IsFiniteMeasure ((volume : Measure ℝ).comap (Subtype.val : Icc (0 : ℝ) I.T → ℝ)) :=
    ⟨by
      rw [Measure.comap_apply _ Subtype.val_injective
        (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image'
        _ MeasurableSet.univ,
        image_univ, Subtype.range_coe]
      exact isCompact_Icc.measure_lt_top⟩
  obtain ⟨X, hX, hXc, hXe⟩ := exists_joint_cutoffLinearWord I hχ hT₀.2 hκ hκ₁ hI m N₁ []
  obtain ⟨Z, hZ, hZc, hZe⟩ := exists_joint_cutoffLinearWord I hχ hT₀.2 hκ hκ₁ hI m N₂ [some k]
  let f (p : D × Ω) := Q (X (p.2, p.1)) (Z (p.2, p.1))
  let Qc := Q.toContinuousBilinearMap
  obtain ⟨A, hA, hQ⟩ := Qc.isBoundedBilinearMap.bound
  have hf : StronglyMeasurable f :=
    Qc.continuous₂.comp_stronglyMeasurable
      ((hX.comp_measurable measurable_swap).prodMk (hZ.comp_measurable measurable_swap))
  have hfc (ω : Ω) : Continuous (fun z => f (z, ω)) :=
    Qc.continuous₂.comp ((hXc ω).prodMk (hZc ω))
  let B (j : ℕ) (w : List (Option (Fin 2))) :=
    C * I.T ^ (-deltaLossOf ϰ) * ((2 : ℝ) ^ j) ^ parabolicOrder w * Real.sqrt 2
  have h₁ (z : D) : eLpNorm (fun ω => X (ω, z)) 2 I.P ≤ ENNReal.ofReal (B N₁ []) := by
    rw [eLpNorm_congr_ae (hXe.mono fun ω hω => hω z)]
    simpa only [B, ENNReal.ofReal_ofNat] using (h I hI m N₁ [] (by decide)).1 z.2 z.1 z.1.2 2 le_rfl
  have h₂ (z : D) : eLpNorm (fun ω => Z (ω, z)) 2 I.P ≤ ENNReal.ofReal (B N₂ [some k]) := by
    rw [eLpNorm_congr_ae (hZe.mono fun ω hω => hω z)]
    have hw : parabolicOrder [some k] ≤ 13 := by simp [parabolicOrder]
    simpa only [B, ENNReal.ofReal_ofNat] using (h I hI m N₂ [some k] hw).1 z.2 z.1 z.1.2 2 le_rfl
  let b := ENNReal.ofReal A * (ENNReal.ofReal (B N₁ []) * ENNReal.ofReal (B N₂ [some k]))
  have hb : b < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hfω (z : D) : StronglyMeasurable (fun ω => f (z, ω)) :=
    hf.comp_measurable (measurable_const.prodMk measurable_id)
  have hLp (z : D) : eLpNorm (fun ω => f (z, ω)) 1 I.P ≤ b := by
    have hXz := hX.comp_measurable (measurable_id.prodMk (measurable_const (a := z)))
    have hZz := hZ.comp_measurable (measurable_id.prodMk (measurable_const (a := z)))
    have hprod := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 2) (q := 2) (r := 1)
      (fun x y => Qc x y) A.toNNReal Qc.continuous₂
      hXz.aestronglyMeasurable hZz.aestronglyMeasurable
      (ae_of_all I.P fun ω => by rw [Real.coe_toNNReal _ hA.le]; exact hQ _ _)
    calc
      _ ≤ ENNReal.ofReal A * eLpNorm (fun ω => X (ω, z)) 2 I.P *
          eLpNorm (fun ω => Z (ω, z)) 2 I.P := by
        simpa only [ENNReal.ofReal, Function.comp_def, id_eq, f, Qc,
          LinearMap.toContinuousBilinearMap_apply] using hprod
      _ ≤ b := by rw [mul_assoc]; exact mul_le_mul_right (mul_le_mul' (h₁ z) (h₂ z)) _
  refine ⟨f, hf, ?_, hfc, fun z => ?_, ?_⟩
  · refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hf.enorm.aemeasurable]
    refine (lintegral_mono (g := fun _ => b) (fun z => ?_)).trans_lt ?_
    · rw [← eLpNorm_one_eq_lintegral_enorm (hfω z).aestronglyMeasurable]
      exact hLp z
    · rw [lintegral_const]
      exact ENNReal.mul_lt_top hb (measure_lt_top μ univ)
  · exact memLp_one_iff_integrable.mp (memLp_iff.mpr ((hLp z).trans_lt hb))
  · filter_upwards [hXe, hZe] with ω he₁ he₂ z
    change Q (X (ω, z)) (Z (ω, z)) = _
    rw [he₁ z, he₂ z]
    rfl

private abbrev ClosedSlab (T : ℝ) := Icc (0 : ℝ) T × Torus2

private noncomputable abbrev closedSlabMeasure (T : ℝ) : Measure (ClosedSlab T) :=
  ((volume : Measure ℝ).comap (Subtype.val : Icc (0 : ℝ) T → ℝ)).prod volume

private theorem isFiniteMeasure_closedSlab (T : ℝ) : IsFiniteMeasure (closedSlabMeasure T) := by
  let : IsFiniteMeasure ((volume : Measure ℝ).comap (Subtype.val : Icc (0 : ℝ) T → ℝ)) :=
    ⟨by
      rw [Measure.comap_apply _ Subtype.val_injective
        (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image'
        _ MeasurableSet.univ, image_univ, Subtype.range_coe]
      exact isCompact_Icc.measure_lt_top⟩
  infer_instance

private theorem measurePreserving_closedSlab (T : ℝ) :
    MeasurePreserving (fun z : ClosedSlab T => ((z.1 : ℝ), z.2))
      (closedSlabMeasure T) (schauderCylinder T) := by
  refine ⟨measurable_subtype_coe.prodMap measurable_id, ?_⟩
  change Measure.map (Prod.map Subtype.val id) (closedSlabMeasure T) = schauderCylinder T
  rw [← Measure.map_prod_map _ _ measurable_subtype_coe measurable_id,
    map_comap_subtype_coe measurableSet_Icc, Measure.map_id,
    ← Measure.restrict_congr_set (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := T) (μ := volume))]

private noncomputable def closedQuadraticRow (I : Inputs S χ Ω) (M : ℕ)
    (w : List (Option (Fin 2))) (p : ClosedSlab I.T × ClosedSlab I.T) : Y →L[ℝ] Y :=
  if 0 < (p.1.1 : ℝ) ∧ 0 < (p.2.1 : ℝ) then
    schauderTerminalRow (yAct S) I.B (yKernel I.q I.p) χ I.T ((2 : ℝ) ^ M) w
      p.2.1 p.2.2 p.1.1 p.1.2 else 0

private theorem stronglyMeasurable_closedQuadraticRow (I : Inputs S χ Ω)
    (hχ : χ ∈ dyadicCutoffClass) (hB : LiftSmooth I.T I.B)
    (hK : IsPositiveGapSmooth (yKernel I.q I.p) I.T) (M : ℕ) (w : List (Option (Fin 2))) :
    StronglyMeasurable (closedQuadraticRow I M w) := by
  let A := ClosedSlab I.T × ClosedSlab I.T
  let E : Set A := {p | 0 < (p.1.1 : ℝ) ∧ 0 < (p.2.1 : ℝ)}
  have hE : MeasurableSet E :=
    (measurableSet_lt measurable_const (measurable_subtype_coe.comp measurable_fst.fst)).inter
      (measurableSet_lt measurable_const (measurable_subtype_coe.comp measurable_snd.fst))
  let f (p : A) := ((p.1.1.val, p.1.2), (p.2.1.val, p.2.2))
  have hfc : Continuous f :=
    ((continuous_subtype_val.comp continuous_fst.fst).prodMk continuous_fst.snd).prodMk
      ((continuous_subtype_val.comp continuous_snd.fst).prodMk continuous_snd.snd)
  have hfm : MapsTo f E ((Ioi 0 ×ˢ (univ : Set Torus2)) ×ˢ (Ioc 0 I.T ×ˢ univ)) :=
    fun p hp => ⟨⟨hp.1, mem_univ _⟩, ⟨hp.2, p.2.1.2.2⟩, mem_univ _⟩
  have hc := (continuousOn_cutoffQuadraticTerminalRow (N := (2 : ℝ) ^ M) (yAct S)
    I.B (yKernel I.q I.p) hχ hK hB w).comp hfc.continuousOn hfm
  exact (hc.measurable_piecewise (continuousOn_const (c := (0 : Y →L[ℝ] Y))) hE).stronglyMeasurable

private theorem integrable_closedQuadraticRow_apply (I : Inputs S χ Ω)
    (hχ : χ ∈ dyadicCutoffClass) (hB : LiftSmooth I.T I.B)
    (hK : IsPositiveGapSmooth (yKernel I.q I.p) I.T) (M : ℕ)
    (w : List (Option (Fin 2))) (z : ClosedSlab I.T) (f : ClosedSlab I.T → Y)
    (hf : Integrable f (closedSlabMeasure I.T)) {C : ℝ}
    (hC : ∀ a, ‖closedQuadraticRow I M w (a, z)‖ ≤ C) :
    Integrable (fun a => closedQuadraticRow I M w (a, z) (f a)) (closedSlabMeasure I.T) := by
  refine (hf.norm.const_mul C).mono' ?_ (ae_of_all _ fun a =>
    ((closedQuadraticRow I M w (a, z)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hC a) (norm_nonneg _)))
  exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
    (((stronglyMeasurable_closedQuadraticRow I hχ hB hK M w).comp_measurable
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable.prodMk hf.aestronglyMeasurable)

private theorem bound_closedQuadraticRow (I : Inputs S χ Ω)
    (M : ℕ) (w : List (Option (Fin 2))) {C : ℝ} (hC : 0 ≤ C) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ {s t : ℝ}, 0 < s → t ∈ Ioc 0 I.T → ∀ x y,
      ‖schauderTerminalRow (yAct S) I.B (yKernel I.q I.p) χ I.T ((2 : ℝ) ^ M) w t x s y‖ ≤
        C * (Icc (1 / 16 : ℝ) 16).indicator
          (fun _ => Real.exp (-(c * ((2 : ℝ) ^ M) ^ 2 * dist x y ^ 2)))
            (((2 : ℝ) ^ M) ^ 2 * (t - s))) :
    (∀ p, ‖closedQuadraticRow I M w p‖ ≤ C) ∧
    ∀ (p : ClosedSlab I.T × ClosedSlab I.T),
      ((2 : ℝ) ^ M) ^ 2 * (p.2.1 : ℝ) ≤ 1 / 32 → closedQuadraticRow I M w p = 0 := by
  have hn : 0 ≤ ((2 : ℝ) ^ M) ^ 2 := sq_nonneg _
  refine ⟨fun p => ?_, fun p hp => ?_⟩
  · by_cases h : 0 < (p.1.1 : ℝ) ∧ 0 < (p.2.1 : ℝ)
    · rw [closedQuadraticRow, ite_eq_left h]
      refine (hb h.1 ⟨h.2, p.2.1.2.2⟩ _ _).trans (mul_le_of_le_one_right hC ?_)
      by_cases hh : ((2 : ℝ) ^ M) ^ 2 * ((p.2.1 : ℝ) - (p.1.1 : ℝ)) ∈ Icc (1 / 16 : ℝ) 16
      · rw [indicator_of_mem hh]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      · rw [indicator_of_notMem hh]
        exact zero_le_one
    · rw [closedQuadraticRow, ite_eq_right h, ContinuousLinearMap.opNorm_zero]
      exact hC
  · by_cases h : 0 < (p.1.1 : ℝ) ∧ 0 < (p.2.1 : ℝ)
    · rw [closedQuadraticRow, ite_eq_left h]
      have he : ((2 : ℝ) ^ M) ^ 2 * ((p.2.1 : ℝ) - (p.1.1 : ℝ)) ∉ Icc (1 / 16 : ℝ) 16 :=
        fun hm => (not_le_of_gt (by norm_num : (1 / 32 : ℝ) < 1 / 16))
          (hm.1.trans ((mul_le_mul_of_nonneg_left (sub_le_self _ h.1.le) hn).trans hp))
      have hh := hb h.1 ⟨h.2, p.2.1.2.2⟩ p.2.2 p.1.2
      rw [indicator_of_notMem he, mul_zero] at hh
      exact norm_le_zero_iff.mp hh
    · exact ite_eq_right h

/-- Internal. Centering the source forcing commutes with the actual terminal jet.
The resulting integrated rows have a common joint version on the closed cylinder. -/
theorem eventually_cutoffQuadratic_centeredRows_version (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    UniformBound S χ (fun I ϰ _ =>
      ∀ m M N₁ N₂ : ℕ, ∀ k : Fin 2, ∀ Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y,
      let D := Icc (0 : ℝ) I.T × Torus2
      let μ := ((volume : Measure ℝ).comap (Subtype.val : Icc (0 : ℝ) I.T → ℝ)).prod volume
      let L := fun ω j => (I.D ϰ ω m).ansatz.linear j
      let J w (ω : _) t x := spaceTimeDerivativeWord (yAct S) I.B I.T
        (dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ M)
          (fun s y => Q (L ω N₁ s y) (covD (yAct S) (I.B s) k (L ω N₂ s) y))) w t x
      ∃ f : D × _ → Y, StronglyMeasurable f ∧ Integrable f (μ.prod I.P) ∧
        (∀ ω, Integrable (fun s => f (s, ω)) μ) ∧
        ∃ X : List (Option (Fin 2)) → D × _ → Y,
        (∀ w, StronglyMeasurable (X w)) ∧
        (∀ w, parabolicOrder w ≤ 13 → ∀ z : D, ∀ ω,
          let R s := if 0 < (s.1 : ℝ) ∧ 0 < (z.1 : ℝ) then
            schauderTerminalRow (yAct S) I.B (yKernel I.q I.p) χ I.T ((2 : ℝ) ^ M) w
              z.1 z.2 s.1 s.2 else 0
          Integrable (fun s => R s (f (s, ω))) μ ∧
          X w (z, ω) = ∫ s, R s (f (s, ω)) ∂μ) ∧
        (∀ w, parabolicOrder w ≤ 13 → ∀ t ∈ Ioc 0 I.T, ∀ x,
          Integrable (fun ω => J w ω t x) I.P) ∧
        ∀ᵐ ω ∂I.P, ∀ w, parabolicOrder w ≤ 13 → ∀ z : D, 0 < (z.1 : ℝ) →
          X w (z, ω) = J w ω z.1 z.2 - ∫ ξ, J w ξ z.1 z.2 ∂I.P) := by
  classical
  have hF := eventually_cutoffQuadratic_bandForcing_version S hχ
  have hJ := eventually_cutoffQuadraticDuhamel_band_words13 S hχ
  unfold UniformBound at hF hJ ⊢
  filter_upwards [hF, hJ, eventually_cutoffQuadraticTerminalRow_bound S hχ] with C₀ hF hJ hR
  obtain ⟨A, c, hA, hc, hR⟩ := hR
  filter_upwards [hF, hJ] with ϰ hF hJ
  obtain ⟨TF, hTF, _, _, hF⟩ := hF
  obtain ⟨TJ, hTJ, _, _, hJ⟩ := hJ
  refine ⟨min TF TJ, ⟨lt_min hTF.1 hTJ.1, (min_le_left _ _).trans hTF.2⟩, 1, one_pos, ?_⟩
  intro Ω _ I hI m M N₁ N₂ k Q D μ L J
  have hIT : 0 < I.T := hI.2.2.1.1
  have hIF : I.Admissible C₀ ϰ TF := by
    obtain ⟨h₁, h₂, ⟨h₃, h₄⟩, h₅⟩ := hI
    exact ⟨h₁, h₂, ⟨h₃, h₄.trans (min_le_left _ _)⟩, h₅⟩
  have hIJ : I.Admissible C₀ ϰ TJ := by
    obtain ⟨h₁, h₂, ⟨h₃, h₄⟩, h₅⟩ := hI
    exact ⟨h₁, h₂, ⟨h₃, h₄.trans (min_le_right _ _)⟩, h₅⟩
  let : IsProbabilityMeasure I.P := hI.1
  let : IsFiniteMeasure μ := isFiniteMeasure_closedSlab I.T
  obtain ⟨f, hf, hFi, hFc, hFp, hFEq⟩ := hF I hIF m N₁ N₂ k Q
  let a (s : D) := ∫ ω, f (s, ω) ∂I.P
  have ha : StronglyMeasurable a := hf.integral_prod_right'
  have hai : Integrable a μ := hFi.integral_prod_left
  let fc (p : D × Ω) := f p - a p.1
  have hfc : StronglyMeasurable fc := hf.sub (ha.comp_measurable measurable_fst)
  have hci : Integrable fc (μ.prod I.P) := hFi.sub (hai.comp_fst I.P)
  have hfs (ω : Ω) : Integrable (fun s => f (s, ω)) μ :=
    (hFc ω).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_univ (subset_univ _))
  have hcs (ω : Ω) : Integrable (fun s => fc (s, ω)) μ := (hfs ω).sub hai
  have hB : LiftSmooth I.T I.B := hI.2.2.2.2.1.1.2.1.1
  have hK := isPositiveGapSmooth_yKernel hI.2.2.2.2.2.2.1.1 hI.2.2.2.2.2.2.2.2.1
  let R := closedQuadraticRow I M
  let G (w) (z : D) (p : D × Ω) := R w (p.1, z) (f p)
  let X (w) (q : D × Ω) := ∫ s, R w (s, q.1) (fc (s, q.2)) ∂μ
  have hRm (w) : StronglyMeasurable (R w) :=
    stronglyMeasurable_closedQuadraticRow I hχ hB hK M w
  let C (w) := A * I.T ^ (-deltaLossOf ϰ) * ((2 : ℝ) ^ M) ^ (parabolicOrder w + 2)
  have hC₀ (w) : 0 ≤ C w :=
    mul_nonneg (mul_nonneg hA.le (Real.rpow_nonneg hIT.le _)) (by positivity)
  have hRb (w) (hw : parabolicOrder w ≤ 13) : ∀ p, ‖R w p‖ ≤ C w :=
    (bound_closedQuadraticRow I M w (hC₀ w) hc.le (hR I hTF.2 hIF M w hw)).1
  have hGi (w) (hw : parabolicOrder w ≤ 13) (z : D) :
      Integrable (G w z) (μ.prod I.P) := by
    refine (hFi.norm.const_mul (C w)).mono' ?_ (ae_of_all _ fun u =>
      ((R w (u.1, z)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hRb w hw _) (norm_nonneg _)))
    exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (((hRm w).comp_measurable
        (measurable_fst.prodMk measurable_const)).aestronglyMeasurable.prodMk
          hf.aestronglyMeasurable)
  have hi (w) (hw : parabolicOrder w ≤ 13) (z : D) (ω : Ω) :
      Integrable (fun s => R w (s, z) (f (s, ω))) μ :=
    integrable_closedQuadraticRow_apply I hχ hB hK M w z _ (hfs ω) (hRb w hw ⟨·, z⟩)
  let j (z : D) : ℝ × Torus2 := (z.1, z.2)
  have hj := measurePreserving_closedSlab I.T
  have hjm : MeasurableEmbedding j :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).prodMap MeasurableEmbedding.id
  have hpos : ∀ᵐ s ∂μ, 0 < (s.1 : ℝ) := by
    have him : ∀ᵐ t : ℝ ∂(volume.restrict (Ioc 0 I.T)), 0 < t :=
      (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ht.1
    have hpos' : ∀ᵐ s : ℝ × Torus2 ∂schauderCylinder I.T, 0 < s.1 :=
      (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioc 0 I.T))
        (ν := (volume : Measure Torus2))).ae him
    exact (hjm.ae_map_iff (p := fun s : ℝ × Torus2 => 0 < s.1)).mp (hj.map_eq ▸ hpos')
  have he : ∀ᵐ ω ∂I.P, ∀ w, parabolicOrder w ≤ 13 → ∀ z : D, 0 < (z.1 : ℝ) →
      (∫ s, G w z (s, ω) ∂μ) = J w ω z.1 z.2 := by
    filter_upwards [hFEq, hJ I hIJ] with ω hEq hJet w hw z hz
    dsimp only [J, L]
    rw [(hJet m M N₁ N₂ k Q).2 w hw z.1 ⟨hz, z.1.2.2⟩ z.2 |>.2]
    rw [← hj.map_eq, hjm.integral_map]
    apply integral_congr_ae
    filter_upwards [hpos] with s hs
    change R w (s, z) (f (s, ω)) = _
    rw [hEq]
    dsimp only [R, closedQuadraticRow]
    rw [ite_eq_left ⟨hs, hz⟩]
  have hXm (w) : StronglyMeasurable (X w) := by
    let F (q : (D × Ω) × D) := R w (q.2, q.1.1) (fc (q.2, q.1.2))
    have hF : StronglyMeasurable F :=
      (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
        (((hRm w).comp_measurable (measurable_snd.prodMk measurable_fst.fst)).prodMk
          (hfc.comp_measurable (measurable_snd.prodMk measurable_fst.snd)))
    exact hF.integral_prod_right'
  refine ⟨fc, hfc, hci, hcs, X, hXm, fun w hw z ω => ?_, ?_, ?_⟩
  · exact ⟨integrable_closedQuadraticRow_apply I hχ hB hK M w z _ (hcs ω)
      (hRb w hw ⟨·, z⟩), rfl⟩
  · intro w hw t ht x
    let z : D := (⟨t, ht.1.le, ht.2⟩, x)
    exact (hGi w hw z).integral_prod_right.congr (he.mono fun ω hω => hω w hw z ht.1)
  · filter_upwards [he] with ω heω w hw z hz
    have hmean : (∫ ξ, J w ξ z.1 z.2 ∂I.P) = ∫ s, R w (s, z) (a s) ∂μ := by
      rw [integral_congr_ae (he.mono fun ξ h => (h w hw z hz).symm)]
      have hs : Integrable (Function.uncurry (fun ξ s => G w z (s, ξ))) (I.P.prod μ) :=
        (hGi w hw z).swap
      rw [integral_integral_swap hs]
      apply integral_congr_ae
      exact ae_of_all _ fun s => (R w (s, z)).integral_comp_comm (hFp s)
    have haiR := integrable_closedQuadraticRow_apply I hχ hB hK M w z _ hai
      (hRb w hw ⟨·, z⟩)
    change (∫ s, R w (s, z) (f (s, ω) - a s) ∂μ) = _
    simp_rw [map_sub]
    rw [integral_sub (hi w hw z ω) haiR, hmean, heω w hw z hz]

private theorem continuous_closedQuadraticRow_terminal (I : Inputs S χ Ω)
    (hχ : χ ∈ dyadicCutoffClass) (hB : LiftSmooth I.T I.B)
    (hK : IsPositiveGapSmooth (yKernel I.q I.p) I.T)
    (M : ℕ) (w : List (Option (Fin 2)))
    (hzero : ∀ (p : ClosedSlab I.T × ClosedSlab I.T),
      ((2 : ℝ) ^ M) ^ 2 * (p.2.1 : ℝ) ≤ 1 / 32 → closedQuadraticRow I M w p = 0)
    (s : ClosedSlab I.T) : Continuous (fun z => closedQuadraticRow I M w (s, z)) := by
  by_cases hs : 0 < (s.1 : ℝ)
  · apply continuousOn_univ.mp
    apply continuousOn_of_locally_continuousOn
    intro z _
    let A := ClosedSlab I.T
    let p (z : A) := ((s.1.val, s.2), (z.1.val, z.2))
    have hp : Continuous p := continuous_const.prodMk
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    let U : Set A := {z | 0 < (z.1 : ℝ)}
    have hU : IsOpen U := isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)
    by_cases hz : 0 < (z.1 : ℝ)
    · refine ⟨U, hU, hz, ?_⟩
      have hm : MapsTo p (univ ∩ U) ((Ioi 0 ×ˢ (univ : Set Torus2)) ×ˢ
          (Ioc 0 I.T ×ˢ univ)) := fun x hx => ⟨⟨hs, mem_univ _⟩, ⟨hx.2, x.1.2.2⟩, mem_univ _⟩
      exact ((continuousOn_cutoffQuadraticTerminalRow (N := (2 : ℝ) ^ M) (yAct S) I.B
        (yKernel I.q I.p) hχ hK hB w).comp hp.continuousOn hm).congr
          (fun x hx => by
            dsimp only [closedQuadraticRow, Function.comp_apply, p]
            have hxp : 0 < (x.1 : ℝ) := hx.2
            rw [ite_eq_left ⟨hs, hxp⟩])
    · let b (x : A) := ((2 : ℝ) ^ M) ^ 2 * (x.1 : ℝ)
      have hb : Continuous b := continuous_const.mul (continuous_subtype_val.comp continuous_fst)
      refine ⟨b ⁻¹' Iio (1 / 32), isOpen_Iio.preimage hb, ?_, ?_⟩
      · have hz0 : (z.1 : ℝ) = 0 := le_antisymm (le_of_not_gt hz) z.1.2.1
        change b z < 1 / 32
        simp [b, hz0]
      · exact (continuousOn_const (c := (0 : Y →L[ℝ] Y))).congr fun x hx => hzero _ hx.2.le
  · have he (z : ClosedSlab I.T) : closedQuadraticRow I M w (s, z) = 0 :=
      ite_eq_right (not_and_of_not_left _ hs)
    simp only [he]
    exact continuous_const

private theorem continuous_integrated_closedQuadraticRow (I : Inputs S χ Ω)
    (hχ : χ ∈ dyadicCutoffClass) (hB : LiftSmooth I.T I.B)
    (hK : IsPositiveGapSmooth (yKernel I.q I.p) I.T)
    (M : ℕ) (w : List (Option (Fin 2))) {C : ℝ}
    (hb : ∀ p, ‖closedQuadraticRow I M w p‖ ≤ C)
    (hzero : ∀ (p : ClosedSlab I.T × ClosedSlab I.T),
      ((2 : ℝ) ^ M) ^ 2 * (p.2.1 : ℝ) ≤ 1 / 32 → closedQuadraticRow I M w p = 0)
    (f : ClosedSlab I.T → Y) (hf : Integrable f (closedSlabMeasure I.T)) :
    Continuous (fun (z : ClosedSlab I.T) =>
      ∫ s, closedQuadraticRow I M w (s, z) (f s) ∂closedSlabMeasure I.T) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  apply tendsto_integral_filter_of_dominated_convergence (fun s => C * ‖f s‖)
  · exact Eventually.of_forall fun b => (integrable_closedQuadraticRow_apply I hχ hB hK M w b
      f hf (fun s => hb (s, b))).aestronglyMeasurable
  · exact Eventually.of_forall fun b => ae_of_all _ fun s =>
      ((closedQuadraticRow I M w (s, b)).le_opNorm (f s)).trans
        (mul_le_mul_of_nonneg_right (hb (s, b)) (norm_nonneg _))
  · exact hf.norm.const_mul C
  · exact ae_of_all _ fun s =>
      ((continuous_closedQuadraticRow_terminal I hχ hB hK M w hzero s).clm_apply
        continuous_const).continuousAt

private theorem integrated_closedQuadraticRow_time (I : Inputs S χ Ω)
    (hχ : χ ∈ dyadicCutoffClass) (hB : LiftSmooth I.T I.B)
    (hK : IsPositiveGapSmooth (yKernel I.q I.p) I.T) (hT : 0 ≤ I.T)
    (M : ℕ) (w : List (Option (Fin 2)))
    (C : List (Option (Fin 2)) → ℝ)
    (hb : ∀ v ∈ [w, none :: w], ∀ p, ‖closedQuadraticRow I M v p‖ ≤ C v)
    (hzero : ∀ v ∈ [w, none :: w], ∀ (p : ClosedSlab I.T × ClosedSlab I.T),
      ((2 : ℝ) ^ M) ^ 2 * (p.2.1 : ℝ) ≤ 1 / 32 → closedQuadraticRow I M v p = 0)
    (f : ClosedSlab I.T → Y) (hf : Integrable f (closedSlabMeasure I.T))
    (x : Torus2) {t : ℝ} (ht : t ∈ Icc 0 I.T) :
    let G v r := ∫ s, closedQuadraticRow I M v (s, (projIcc 0 I.T hT r, x)) (f s)
      ∂closedSlabMeasure I.T
    HasDerivWithinAt (G w) (G (none :: w) t) (Icc 0 I.T) t := by
  intro G
  let N := (2 : ℝ) ^ M
  have hm (v : List (Option (Fin 2))) (hv : v ∈ [w, none :: w]) (r : ℝ) (hr : r ∈ Icc 0 I.T)
      (hEarly : N ^ 2 * r ≤ 1 / 32) : G v r = 0 := by
    have hpr : (projIcc (0 : ℝ) I.T hT r : ℝ) = r := by
      rw [coe_projIcc, min_eq_right hr.2, max_eq_right hr.1]
    have he (s : ClosedSlab I.T) : closedQuadraticRow I M v (s, (projIcc 0 I.T hT r, x)) = 0 := by
      apply hzero v hv
      change N ^ 2 * (projIcc 0 I.T hT r : ℝ) ≤ 1 / 32
      rwa [hpr]
    simp only [G, he, zero_apply, integral_zero]
  by_cases hp : 0 < t
  · have hti : t ∈ Ioc 0 I.T := ⟨hp, ht.2⟩
    apply HasDerivWithinAt.mono_of_mem_nhdsWithin (s := Icc 0 I.T) (t := Ioc 0 I.T)
    · let D := ClosedSlab I.T
      let F (v) (r : ℝ) (s : D) := closedQuadraticRow I M v (s, (projIcc 0 I.T hT r, x)) (f s)
      refine hasDerivWithinAt_integral_of_cutoffBounds (convex_Ioc _ _) hti
        (F := F w) (D := F (none :: w)) (b := fun s => C (none :: w) * ‖f s‖)
        (fun r _ => integrable_closedQuadraticRow_apply I hχ hB hK M w
          (projIcc 0 I.T hT r, x) f hf (fun s => hb w (by simp) _))
        (hf.norm.const_mul _) (Eventually.of_forall fun s r hr => ⟨?_, ?_⟩)
      · by_cases hs : 0 < (s.1 : ℝ)
        · obtain ⟨a, ha⟩ := torusProj_surjective s.2
          obtain ⟨b, hb'⟩ := torusProj_surjective x
          let U (q : ℝ) := schauderTerminalRow (yAct S) I.B (yKernel I.q I.p) χ I.T N w q x s.1 s.2
          have hSmooth := contDiffOn_cutoffQuadraticTerminalRow (N := N) (yAct S) I.B
            (yKernel I.q I.p) hχ hK hB w
          have hUc : ContDiffOn ℝ (⊤ : ℕ∞) U (Ioc 0 I.T) := by
            have hline : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ => ((s.1.val, a), (q, b))) :=
              contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
            have hh := hSmooth.comp hline.contDiffOn (fun q hq =>
              show ((s.1.val, a), (q, b)) ∈ ((Ioi 0 ×ˢ univ) ×ˢ (Ioc 0 I.T ×ˢ univ)) from
                ⟨⟨hs, mem_univ _⟩, hq, mem_univ _⟩)
            simpa only [U, Function.comp_def, ha, hb'] using hh
          have hd := (hUc.differentiableOn (by simp) r hr).hasDerivWithinAt
          have hpr (q : ℝ) (hq : q ∈ Ioc 0 I.T) : (projIcc (0 : ℝ) I.T hT q : ℝ) = q := by
            rw [coe_projIcc, min_eq_right hq.2, max_eq_right hq.1.le]
          have he (v : List (Option (Fin 2))) (q : ℝ) (hq : q ∈ Ioc 0 I.T) :
              F v q s = schauderTerminalRow (yAct S) I.B (yKernel I.q I.p) χ I.T N v
                q x s.1 s.2 (f s) := by
            dsimp only [F, closedQuadraticRow]
            rw [hpr q hq, ite_eq_left ⟨hs, hq.1⟩]
          have hd' := (ContinuousLinearMap.apply ℝ Y (f s)).hasFDerivAt.comp_hasDerivWithinAt r hd
          refine (hd'.congr_of_mem (fun q hq => he w q hq) hr).congr_deriv ?_
          rw [he (none :: w) r hr]
          rfl
        · have he (v) (q : ℝ) : F v q s = 0 := by
            simp [F, closedQuadraticRow, hs]
          rw [he (none :: w) r]
          exact (hasDerivWithinAt_const r (Ioc (0 : ℝ) I.T) (0 : Y)).congr_of_mem
            (fun q _ => he w q) hr
      · exact ((closedQuadraticRow I M (none :: w) (s, (projIcc 0 I.T hT r, x))).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hb (none :: w) (by simp) _) (norm_nonneg _))
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hp)]
        with r hr hr'
      exact ⟨hr', hr.2⟩
  · have ht₀ : t = 0 := le_antisymm (le_of_not_gt hp) ht.1
    have hEarly : ∀ᶠ r in 𝓝[Icc 0 I.T] t, N ^ 2 * r < 1 / 32 := by
      apply mem_nhdsWithin_of_mem_nhds
      apply (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
      change N ^ 2 * t < 1 / 32
      rw [ht₀, mul_zero]
      norm_num
    rw [hm (none :: w) (by simp) t ht (by rw [ht₀, mul_zero]; norm_num)]
    refine (hasDerivWithinAt_const t (Icc (0 : ℝ) I.T) (0 : Y)).congr_of_eventuallyEq_of_mem ?_ ht
    filter_upwards [self_mem_nhdsWithin, hEarly] with r hr h
    exact hm w (by simp) r hr h.le

private theorem integrated_closedQuadraticRow_space (I : Inputs S χ Ω)
    (hχ : χ ∈ dyadicCutoffClass) (hB : LiftSmooth I.T I.B)
    (hK : IsPositiveGapSmooth (yKernel I.q I.p) I.T)
    (M : ℕ) (w : List (Option (Fin 2)))
    (C : List (Option (Fin 2)) → ℝ)
    (hb : ∀ v, (v = w ∨ ∃ i : Fin 2, v = some i :: w) →
      ∀ p, ‖closedQuadraticRow I M v p‖ ≤ C v)
    (f : ClosedSlab I.T → Y) (hf : Integrable f (closedSlabMeasure I.T))
    (t : Icc (0 : ℝ) I.T) (x δ : Fin 2 → ℝ) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    let y q := torusProj (x + q • δ)
    let G v q := ∫ s, closedQuadraticRow I M v (s, (t, y q)) (f s) ∂closedSlabMeasure I.T
    HasDerivWithinAt (G w)
      (∑ i : Fin 2, δ i • (G (some i :: w) r - yAct S (I.B t (y r) i) (G w r)))
      (Icc 0 1) r := by
  classical
  intro y G
  by_cases ht : 0 < (t : ℝ)
  · let D := ClosedSlab I.T
    let A (i : Fin 2) (q : ℝ) : Y →L[ℝ] Y :=
      (yAct S (I.B t (y q) i)).toContinuousLinearMap
    have hy : Continuous y := torusProj_isOpenQuotientMap.continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
    have hBc : Continuous (I.B t) := continuous_of_continuous_comp_torusProj
      (contDiff_torus_slice hB ⟨ht, t.2.2⟩).continuous
    obtain ⟨Cact, hCact, hact⟩ := (yAct S).toContinuousBilinearMap.isBoundedBilinearMap.bound
    have hAb (i : Fin 2) : ∃ b : ℝ, ∀ q ∈ Icc (0 : ℝ) 1, ‖A i q‖ ≤ b := by
      have hC : Continuous fun q => I.B t (y q) i :=
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).continuous.comp (hBc.comp hy)
      obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (show ContinuousOn (fun q : ℝ => I.B t (y q) i) (Icc 0 1) from hC.continuousOn)
      refine ⟨Cact * max b 0, fun q hq => (A i q).opNorm_le_bound
        (mul_nonneg hCact.le (le_max_right _ _)) fun v => ?_⟩
      exact (hact _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((hb q hq).trans (le_max_left _ _)) hCact.le) (norm_nonneg _))
    choose B hBound using hAb
    let R v (q : ℝ) (s : D) := closedQuadraticRow I M v (s, (t, y q))
    let F v q s := R v q s (f s)
    let Dr (q : ℝ) (s : D) :=
      ∑ i : Fin 2, δ i • (F (some i :: w) q s - A i q (F w q s))
    have hi v (hv : v = w ∨ ∃ i : Fin 2, v = some i :: w) (q : ℝ) :
        Integrable (F v q) (closedSlabMeasure I.T) :=
      integrable_closedQuadraticRow_apply I hχ hB hK M v (t, y q) f hf
        (fun s => hb v hv _)
    have he : (∫ s, Dr r s ∂closedSlabMeasure I.T) =
        ∑ i : Fin 2, δ i • (G (some i :: w) r - yAct S (I.B t (y r) i) (G w r)) := by
      have hF (i : Fin 2) : Integrable
          (fun s => δ i • (F (some i :: w) r s - A i r (F w r s))) (closedSlabMeasure I.T) := by
        have h := ((hi _ (Or.inr ⟨i, rfl⟩) r).sub
          ((A i r).integrable_comp (hi _ (Or.inl rfl) r))).smul_enorm (δ i)
        exact h
      change (∫ s, ∑ i : Fin 2, δ i • (F (some i :: w) r s - A i r (F w r s))
        ∂closedSlabMeasure I.T) = _
      rw [integral_finsetSum _ (fun i _ => hF i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_smul (δ i) (fun s => F (some i :: w) r s - A i r (F w r s)),
        integral_sub (hi _ (Or.inr ⟨i, rfl⟩) r)
        ((A i r).integrable_comp (hi _ (Or.inl rfl) r)),
        (A i r).integral_comp_comm (hi _ (Or.inl rfl) r)]
      rfl
    rw [← he]
    let L := ∑ i : Fin 2, |δ i| * (C (some i :: w) + B i * C w)
    refine hasDerivWithinAt_integral_of_cutoffBounds (convex_Icc _ _) hr (F := F w)
      (D := Dr) (b := fun s => L * ‖f s‖) (fun q _ => hi _ (Or.inl rfl) q)
      (hf.norm.const_mul _) (Eventually.of_forall fun s q hq => ⟨?_, ?_⟩)
    · by_cases hs : 0 < (s.1 : ℝ)
      · obtain ⟨z, hz⟩ := torusProj_surjective s.2
        let U (z' : Fin 2 → ℝ) :=
          schauderTerminalRow (yAct S) I.B (yKernel I.q I.p) χ I.T ((2 : ℝ) ^ M) w
            t (torusProj z') s.1 s.2
        have hUc : ContDiff ℝ (⊤ : ℕ∞) U := by
          have hl : ContDiff ℝ (⊤ : ℕ∞) (fun z' : Fin 2 → ℝ => ((s.1.val, z), (t.val, z'))) :=
            contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
          have hh := (contDiffOn_cutoffQuadraticTerminalRow (N := (2 : ℝ) ^ M) (yAct S) I.B
            (yKernel I.q I.p) hχ hK hB w).comp_contDiff hl (fun z' =>
            show ((s.1.val, z), (t.val, z')) ∈
              ((Ioi 0 ×ˢ univ) ×ˢ (Ioc 0 I.T ×ˢ univ)) from
                ⟨⟨hs, mem_univ _⟩, ⟨ht, t.2.2⟩, mem_univ _⟩)
          simpa only [U, Function.comp_def, hz] using hh
        let a := x + q • δ
        have hd := hUc.differentiable (by simp) a
        have hline : HasDerivAt (fun q : ℝ => x + q • δ) δ q := by
          simpa using ((hasDerivAt_id q).smul_const δ).const_add x
        have hDeriv := hd.hasFDerivAt.comp_hasDerivAt q hline
        have hδ : (∑ i, δ i • (Pi.single i (1 : ℝ) : Fin 2 → ℝ)) = δ := by
          funext i
          fin_cases i <;> simp [Pi.single_apply]
        have hpart (i : Fin 2) :
            (fderiv ℝ U a (Pi.single i 1)) = R (some i :: w) q s -
              kernelTerminalAction (yAct S) (I.B t (y q) i) (R w q s) := by
          have hh := torusPartial_torusProj (h := fun u =>
            schauderTerminalRow (yAct S) I.B (yKernel I.q I.p) χ I.T ((2 : ℝ) ^ M)
              w t u s.1 s.2) hd i
          change torusPartial i (fun u => schauderTerminalRow (yAct S) I.B (yKernel I.q I.p) χ
            I.T ((2 : ℝ) ^ M) w t u s.1 s.2) (y q) = fderiv ℝ U a (Pi.single i 1) at hh
          dsimp only [R, closedQuadraticRow]
          rw [ite_eq_left ⟨hs, ht⟩, ite_eq_left ⟨hs, ht⟩, ← hh]
          change _ = (_ + _) - _
          exact (add_sub_cancel_right _ _).symm
        have hDeriv' := (ContinuousLinearMap.apply ℝ Y (f s)).hasFDerivAt.comp_hasDerivAt q hDeriv
        have hfEq (q : ℝ) : F w q s = U (x + q • δ) (f s) :=
          congrArg (fun K : Y →L[ℝ] Y => K (f s)) (ite_eq_left ⟨hs, ht⟩)
        rw [show (fun q => F w q s) = _ from funext hfEq]
        apply hDeriv'.hasDerivWithinAt.congr_deriv
        change (fderiv ℝ U a δ) (f s) = Dr q s
        rw [← hδ]
        simp only [map_sum, map_smul, hpart, sum_apply, smul_apply, sub_apply, Dr, F]
        rfl
      · have he (v) (q : ℝ) : F v q s = 0 := by simp [F, R, closedQuadraticRow, hs]
        have hg : (fun q => F w q s) = fun _ => (0 : Y) := funext (he w)
        rw [hg, show Dr q s = 0 by simp [Dr, he]]
        exact hasDerivWithinAt_const _ _ _
    · have hp v (hv : v = w ∨ ∃ i : Fin 2, v = some i :: w) :
          ‖F v q s‖ ≤ C v * ‖f s‖ :=
        ((R v q s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb v hv _) (norm_nonneg _))
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, Real.norm_eq_abs, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [add_mul, mul_assoc]
      have hBi := hBound i q hq
      exact (norm_sub_le _ _).trans (add_le_add (hp _ (Or.inr ⟨i, rfl⟩))
        (((A i q).le_opNorm _).trans (mul_le_mul hBi (hp _ (Or.inl rfl))
          (norm_nonneg _) ((A i q).opNorm_nonneg.trans hBi))))
  · have he (v) (q : ℝ) : G v q = 0 := by simp [G, closedQuadraticRow, ht]
    simp only [he, map_zero, sub_zero, smul_zero, Finset.sum_const_zero]
    exact (hasDerivWithinAt_const r (Icc (0 : ℝ) 1) (0 : Y)).congr_of_mem (fun q _ => he w q) hr

private theorem eLpNorm_rpow_eq_lintegral {A E : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] {ν : Measure A} {f : A → E} {p : ℝ≥0∞}
    (hp₀ : p ≠ 0) (hp : p ≠ ⊤) (hf : AEStronglyMeasurable f ν) :
    eLpNorm f p ν ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂ν := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp hf, ← ENNReal.rpow_mul, one_div,
    inv_mul_cancel₀ (ENNReal.toReal_pos hp₀ hp).ne', ENNReal.rpow_one]

private theorem abs_norm_sub_norm_le_integral_of_skew_path
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f f' A : ℝ → E} {g : ℝ → ℝ} (hg : Continuous g)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hA : ∀ t, inner ℝ (f t) (A t) = 0)
    (hgrad : ∀ t ∈ Icc (0 : ℝ) 1, ‖f' t + A t‖ ≤ g t) :
    |‖f 1‖ - ‖f 0‖| ≤ ∫ t in (0 : ℝ)..1, g t := by
  let F (ε t : ℝ) := Real.sqrt (inner ℝ (f t) (f t) + ε)
  have hlim : Tendsto (fun ε => ‖F ε 1 - F ε 0‖) (𝓝[>] (0 : ℝ))
      (𝓝 |‖f 1‖ - ‖f 0‖|) := by
    have hc : Continuous (fun ε => ‖F ε 1 - F ε 0‖) :=
      ((Real.continuous_sqrt.comp (continuous_const.add continuous_id)).sub
        (Real.continuous_sqrt.comp (continuous_const.add continuous_id))).norm
    have ht : Tendsto (fun ε => ‖F ε 1 - F ε 0‖) (𝓝[>] (0 : ℝ))
        (𝓝 ‖F 0 1 - F 0 0‖) := hc.continuousWithinAt
    simpa [F, real_inner_self_eq_norm_sq] using ht
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  let H (t : ℝ) := F ε t - F ε 0
  let D (t : ℝ) := inner ℝ (f t) (f' t + A t) / F ε t
  have hD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt H (D t) (Icc 0 1) t := by
    have hs : 0 < inner ℝ (f t) (f t) + ε := by rw [real_inner_self_eq_norm_sq]; positivity
    refine ((((hf t ht).inner ℝ (hf t ht)).add_const ε).sqrt hs.ne' |>.sub_const
      (F ε 0)).congr_deriv ?_
    dsimp only [D, F]
    have he : inner ℝ (f' t) (f t) = inner ℝ (f t) (f' t) := real_inner_comm _ _
    simp only [inner_add_right, hA, add_zero, he]
    ring
  have hBound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : ‖D t‖ ≤ g t := by
    have hs : 0 < F ε t := by
      dsimp only [F]
      rw [real_inner_self_eq_norm_sq]
      positivity
    have hfs : ‖f t‖ ≤ F ε t := by
      dsimp only [F]
      rw [real_inner_self_eq_norm_sq, ← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (by rw [Real.sq_sqrt (sq_nonneg _)]; linarith)
    dsimp only [D]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hs, div_le_iff₀ hs]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hfs (hgrad t (Ico_subset_Icc_self ht)) (norm_nonneg _) hs.le).trans_eq
        (mul_comm _ _))
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := H) (f' := D) (B := fun t => ∫ u in (0 : ℝ)..t, g u) (B' := g)
    (a := 0) (b := 1) ?_ ?_ ?_ ?_ hBound ⟨zero_le_one, le_rfl⟩
  · exact fun t ht => (hD t ht).continuousWithinAt
  · exact fun t ht =>
      (hD t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  · simp [H]
  · exact fun t => (hg.integral_hasStrictDerivAt 0 t).hasDerivAt

private theorem eLpNorm_intervalIntegral_unit_le_of_point {P : Measure Ω} [SFinite P]
    {G : Ω × ℝ → ℝ} (hG : Measurable G) {p L : ℝ} (hp : 1 ≤ p)
    (hPoint : ∀ t ∈ Ioc (0 : ℝ) 1, eLpNorm (fun ω => G (ω, t)) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal L) :
    eLpNorm (fun ω => ∫ t in (0 : ℝ)..1, G (ω, t)) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal L := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  let q := ENNReal.ofReal p
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hq : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp₀).ne'
  have hqt : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hs (ω : Ω) : Measurable (fun t => G (ω, t)) :=
    hG.comp (measurable_const.prodMk measurable_id)
  have hJ (ω : Ω) :
      ‖∫ t, G (ω, t) ∂μ‖ₑ ≤ eLpNorm (fun t => G (ω, t)) q μ := by
    exact (enorm_integral_le_lintegral_enorm _).trans
      (lintegral_enorm_le_eLpNorm_one.trans
        (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.one_le_ofReal.mpr hp)))
  have hM : StronglyMeasurable (fun ω => ∫ t, G (ω, t) ∂μ) :=
    hG.stronglyMeasurable.integral_prod_right'
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq hqt hM.aestronglyMeasurable]
  have hin : (∫⁻ ω, ‖∫ t, G (ω, t) ∂μ‖ₑ ^ q.toReal ∂P) ≤ (ENNReal.ofReal L) ^ q.toReal := by
    calc
      _ ≤ ∫⁻ ω, eLpNorm (fun t => G (ω, t)) q μ ^ q.toReal ∂P :=
        lintegral_mono fun ω => ENNReal.rpow_le_rpow (hJ ω) ENNReal.toReal_nonneg
      _ = ∫⁻ ω, ∫⁻ t, ‖G (ω, t)‖ₑ ^ q.toReal ∂μ ∂P := lintegral_congr fun ω =>
        eLpNorm_rpow_eq_lintegral hq hqt (hs ω).aestronglyMeasurable
      _ = ∫⁻ t, ∫⁻ ω, ‖G (ω, t)‖ₑ ^ q.toReal ∂P ∂μ :=
        lintegral_lintegral_swap (hG.enorm.pow_const _).aemeasurable
      _ ≤ ∫⁻ _, (ENNReal.ofReal L) ^ q.toReal ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
        have htM : Measurable (fun ω => G (ω, t)) :=
          hG.comp (measurable_id.prodMk measurable_const)
        rw [← eLpNorm_rpow_eq_lintegral hq hqt htM.aestronglyMeasurable]
        exact ENNReal.rpow_le_rpow (hPoint t ht) ENNReal.toReal_nonneg
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  exact (ENNReal.rpow_le_rpow hin (by positivity)).trans_eq (by
    rw [← ENNReal.rpow_mul, one_div, mul_inv_cancel₀ (ENNReal.toReal_pos hq hqt).ne',
      ENNReal.rpow_one])

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem eLpNorm_real_mul_norm_le {P : Measure Ω} {f : Ω → Y} {p : ℝ≥0∞}
    (hf : AEStronglyMeasurable f P) {a C : ℝ} (ha : 0 ≤ a)
    (hC : eLpNorm f p P ≤ ENNReal.ofReal C) :
    eLpNorm (fun ω => a * ‖f ω‖) p P ≤ ENNReal.ofReal (a * C) := by
  rw [show (fun ω => a * ‖f ω‖) = a • (fun ω => ‖f ω‖) from rfl, eLpNorm_const_smul,
    Real.enorm_of_nonneg ha, eLpNorm_norm _ hf, ENNReal.ofReal_mul ha]
  exact mul_le_mul_right hC _

private noncomputable def quadraticTerminalBoxConstant : ℝ :=
  2 * (2 * Real.pi + 1) ^ 2 * (8 * ((1 - (2 : ℝ≥0∞) ^ (-(1 / 2) : ℝ))⁻¹).toReal + 1)

private theorem quadraticTerminalBoxConstant_pos : 0 < quadraticTerminalBoxConstant := by
  unfold quadraticTerminalBoxConstant
  positivity

private theorem quadratic_terminalBox_bound {κ N T A p : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hN : 1 ≤ N) (_hT : 0 < T) (hT₁ : T ≤ 1)
    (hA : 0 ≤ A) (hp : 8 / κ ≤ p) :
    let r := (N ^ 2)⁻¹
    (ENNReal.ofReal ((T / r + 1) * ((2 * Real.pi + 1) ^ 2 / r))) ^ p⁻¹ *
    (ENNReal.ofReal (2 * (A + A)) * (2 : ℝ≥0∞) ^ (4 / p) *
      (1 - (2 : ℝ≥0∞) ^ (4 / p - 1))⁻¹ + ENNReal.ofReal A) ≤
    ENNReal.ofReal (quadraticTerminalBoxConstant * A * N ^ κ) := by
  let H : ℝ := 2 * (2 * Real.pi + 1) ^ 2
  have hH : 1 ≤ H := by
    have hπ : 1 ≤ 2 * Real.pi + 1 := by linarith [Real.pi_pos]
    exact (one_le_pow₀ hπ).trans (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))
  let D : ℝ≥0∞ := (1 - (2 : ℝ≥0∞) ^ (-(1 / 2) : ℝ))⁻¹
  have hD : D ≠ ⊤ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt
    (ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))).ne'
  intro r
  have hNp : 0 < N := zero_lt_one.trans_le hN
  have hp₈ : 8 ≤ p := ((le_div_iff₀ hκ).2 (by nlinarith)).trans hp
  have hp₀ : 0 < p := (by norm_num : (0 : ℝ) < 8).trans_le hp₈
  have hdiv : 4 / p ≤ κ / 2 := (div_le_iff₀ hp₀).2 (by
    have h := (div_le_iff₀ hκ).1 hp
    nlinarith)
  have hdiv' : 4 / p ≤ 1 / 2 := hdiv.trans (by linarith)
  have hPow : (2 : ℝ≥0∞) ^ (4 / p) ≤ 2 := by
    simpa only [ENNReal.rpow_one] using
      ENNReal.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num)
        (hdiv'.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
  have hInv : (1 - (2 : ℝ≥0∞) ^ (4 / p - 1))⁻¹ ≤ D :=
    ENNReal.inv_le_inv' (tsub_le_tsub_left
      (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith only [hdiv'] : 4 / p - 1 ≤ -(1 / 2 : ℝ))) 1)
  have hLocal : ENNReal.ofReal (2 * (A + A)) * (2 : ℝ≥0∞) ^ (4 / p) *
      (1 - (2 : ℝ≥0∞) ^ (4 / p - 1))⁻¹ + ENNReal.ofReal A ≤
        ENNReal.ofReal ((8 * D.toReal + 1) * A) := by
    refine (add_le_add (mul_le_mul' (mul_le_mul' le_rfl hPow) hInv) le_rfl).trans_eq ?_
    rw [← ENNReal.ofReal_toReal hD, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) hA]
    congr 1
    rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    ring
  have hCount : (T / r + 1) * ((2 * Real.pi + 1) ^ 2 / r) ≤ H * N ^ 4 := by
    have hN₂ : 1 ≤ N ^ 2 := one_le_pow₀ hN
    simp only [r, div_inv_eq_mul]
    exact (mul_le_mul_of_nonneg_right (add_le_add
      (mul_le_of_le_one_left (sq_nonneg N) hT₁) hN₂) (by positivity)).trans_eq
      (by dsimp [H]; ring)
  have hBox : (ENNReal.ofReal ((T / r + 1) * ((2 * Real.pi + 1) ^ 2 / r))) ^ p⁻¹ ≤
      ENNReal.ofReal (H * N ^ (4 / p)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by dsimp [r]; positivity) (inv_nonneg.mpr hp₀.le)]
    apply ENNReal.ofReal_le_ofReal
    refine (Real.rpow_le_rpow (by dsimp [r]; positivity) hCount (inv_nonneg.mpr hp₀.le)).trans ?_
    rw [Real.mul_rpow (zero_le_one.trans hH) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul hNp.le, show (↑(4 : ℕ) : ℝ) * p⁻¹ = 4 / p by norm_num [div_eq_mul_inv]]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hH
      (inv_le_one_of_one_le₀ ((by norm_num : (1 : ℝ) ≤ 8).trans hp₈))
  refine (mul_le_mul' hBox hLocal).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = quadraticTerminalBoxConstant * A * N ^ (4 / p) := by
      dsimp [quadraticTerminalBoxConstant, H, D]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN (by linarith))
      (mul_nonneg quadraticTerminalBoxConstant_pos.le hA)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem eLpNorm_box_time_increment
    {P : Measure Ω} [IsProbabilityMeasure P] {T N A p : ℝ}
    (hp₁ : 1 ≤ p) (w : List (Option (Fin 2)))
    (X : List (Option (Fin 2)) → ClosedSlab T × Ω → Y)
    (hX : ∀ v, StronglyMeasurable (X v))
    (hT : 0 < T)
    (hC : ∀ ω, Continuous fun z => X (none :: w) (z, ω))
    (hPtT : ∀ z, eLpNorm (fun ω => X (none :: w) (z, ω)) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (A * N ^ 2))
    (hDT : ∀ ω x (t : Icc (0 : ℝ) T),
      HasDerivWithinAt (fun s => X w ((projIcc 0 T hT.le s, x), ω))
        (X (none :: w) ((t, x), ω)) (Icc 0 T) t)
    (s t : Icc (0 : ℝ) T) (x : Torus2) :
    eLpNorm (fun ω => ‖X w ((t, x), ω)‖ - ‖X w ((s, x), ω)‖) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (A * (N ^ 2 * |(t : ℝ) - s|)) := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let D := Icc (0 : ℝ) T
  let Z (q : (D × Torus2) × Ω) := ‖X w q‖
  have hs (v) (z : D × Torus2) : StronglyMeasurable (fun ω => X v (z, ω)) :=
    (hX v).comp_measurable (measurable_const.prodMk measurable_id)
  have hproj (t : D) : projIcc 0 T hT.le t = t := by
    apply Subtype.ext
    rw [coe_projIcc, min_eq_right t.2.2, max_eq_right t.2.1]
  let d := (t : ℝ) - s
  let l (v : ℝ) := (s : ℝ) + v * d
  let z (v : ℝ) : D × Torus2 := (projIcc 0 T hT.le (l v), x)
  let G (q : Ω × ℝ) := |d| * ‖X (none :: w) (z q.2, q.1)‖
  have hl : MapsTo l (Icc 0 1) D := by
    intro v hv
    have ha : l v = (1 - v) * (s : ℝ) + v * (t : ℝ) := by dsimp [l, d]; ring
    rw [ha]
    exact (convex_Icc 0 T) s.2 t.2 (sub_nonneg.mpr hv.2) hv.1 (by ring)
  have hzc : Continuous z :=
    (continuous_projIcc.comp (continuous_const.add (continuous_id.mul continuous_const))).prodMk
      continuous_const
  have hG : Measurable G := measurable_const.mul
    (((hX (none :: w)).measurable.comp
      ((hzc.measurable.comp measurable_snd).prodMk measurable_fst)).norm)
  have hDeriv (v : ℝ) : HasDerivAt l d v := by
    simpa [l] using ((hasDerivAt_id v).mul_const d).const_add (s : ℝ)
  have hdom (ω : Ω) :
      |Z ((t, x), ω) - Z ((s, x), ω)| ≤ ∫ v in (0 : ℝ)..1, G (ω, v) := by
    let f (v : ℝ) := X w (z v, ω)
    let f' (v : ℝ) := d • X (none :: w) (z v, ω)
    have hg : Continuous (fun v => G (ω, v)) :=
      continuous_const.mul (((hC ω).comp hzc).norm)
    have hd (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt f (f' v) (Icc 0 1) v := by
      let u : D := ⟨l v, hl hv⟩
      have hd' := (hDT ω x u).scomp v (hDeriv v).hasDerivWithinAt hl
      simpa only [f, f', z, Function.comp_def,
        show projIcc 0 T hT.le (l v) = u from hproj u] using hd'
    have hb (v : ℝ) (_ : v ∈ Icc (0 : ℝ) 1) : ‖f' v + (0 : Y)‖ ≤ G (ω, v) := by
      simp only [G, f', add_zero, norm_smul, Real.norm_eq_abs, le_refl]
    have hh := abs_norm_sub_norm_le_integral_of_skew_path hg hd (A := fun _ => 0)
      (fun _ => inner_zero_right _) hb
    have hl₀ : l 0 = s := by simp [l]
    have hl₁ : l 1 = t := by dsimp [l, d]; ring
    simpa only [Z, f, z, hl₀, hl₁, hproj] using hh
  have hbound := eLpNorm_intervalIntegral_unit_le_of_point (P := P) hG hp₁
    (L := A * (N ^ 2 * |d|)) (fun v _ => by
      refine (eLpNorm_real_mul_norm_le ((hs _ _).aestronglyMeasurable)
        (abs_nonneg d) (hPtT (z v))).trans_eq ?_
      congr 1
      ring)
  refine (eLpNorm_mono_enorm_ae (g := fun ω => ∫ v in (0 : ℝ)..1, G (ω, v))
    (((hs _ _).norm.sub (hs _ _).norm).aestronglyMeasurable) ?_).trans hbound
  exact ae_of_all _ fun ω => by
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ((hdom ω).trans (le_abs_self _))

private theorem eLpNorm_box_space_increment
    {P : Measure Ω} [IsProbabilityMeasure P] {T N A p : ℝ}
    (hp₁ : 1 ≤ p) (w : List (Option (Fin 2)))
    (X : List (Option (Fin 2)) → ClosedSlab T × Ω → Y)
    (hX : ∀ v, StronglyMeasurable (X v))
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (hA : 0 ≤ A) (hN : 0 < N)
    (hC : ∀ (i : Fin 2) ω, Continuous fun z => X (some i :: w) (z, ω))
    (hPtX : ∀ (i : Fin 2) z, eLpNorm (fun ω => X (some i :: w) (z, ω)) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (A * N))
    (hDX : ∀ ω (t : Icc (0 : ℝ) T) (x δ : Fin 2 → ℝ) r, r ∈ Icc (0 : ℝ) 1 →
      let y s := torusProj (x + s • δ)
      HasDerivWithinAt (fun s => X w ((t, y s), ω))
        (∑ i : Fin 2, δ i • (X (some i :: w) ((t, y r), ω) -
          yAct S (B t (y r) i) (X w ((t, y r), ω)))) (Icc 0 1) r)
    (t : Icc (0 : ℝ) T) (x y : Fin 2 → ℝ) :
    eLpNorm (fun ω => ‖X w ((t, torusProj x), ω)‖ - ‖X w ((t, torusProj y), ω)‖)
      (ENNReal.ofReal p) P ≤ ENNReal.ofReal (A * ((|x 0 - y 0| + |x 1 - y 1|) * N)) := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let D := Icc (0 : ℝ) T
  let Z (q : (D × Torus2) × Ω) := ‖X w q‖
  have hs (v) (z : D × Torus2) : StronglyMeasurable (fun ω => X v (z, ω)) :=
    (hX v).comp_measurable (measurable_const.prodMk measurable_id)
  have hq := ENNReal.one_le_ofReal.mpr hp₁
  let δ := x - y
  let z (v : ℝ) : D × Torus2 := (t, torusProj (y + v • δ))
  let F (i : Fin 2) (q : Ω × ℝ) := |δ i| * ‖X (some i :: w) (z q.2, q.1)‖
  let G (q : Ω × ℝ) := F 0 q + F 1 q
  have hzc : Continuous z := continuous_const.prodMk
    (torusProj_isOpenQuotientMap.continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const)))
  have hFc (i : Fin 2) : Measurable (F i) := measurable_const.mul
    (((hX (some i :: w)).measurable.comp
      ((hzc.measurable.comp measurable_snd).prodMk measurable_fst)).norm)
  have hG : Measurable G := (hFc 0).add (hFc 1)
  have hdom (ω : Ω) :
      |Z ((t, torusProj x), ω) - Z ((t, torusProj y), ω)| ≤ ∫ v in (0 : ℝ)..1, G (ω, v) := by
    let f (v : ℝ) := X w (z v, ω)
    let L (v : ℝ) := ∑ i : Fin 2, δ i • yAct S (B t (z v).2 i) (f v)
    let f' (v : ℝ) := ∑ i : Fin 2, δ i • (X (some i :: w) (z v, ω) -
      yAct S (B t (z v).2 i) (f v))
    have hg : Continuous (fun v => G (ω, v)) :=
      (continuous_const.mul (((hC 0 ω).comp hzc).norm)).add
        (continuous_const.mul (((hC 1 ω).comp hzc).norm))
    have hd (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt f (f' v) (Icc 0 1) v := hDX ω t y δ v hv
    have hskew (v : ℝ) : inner ℝ (f v) (L v) = 0 := by
      dsimp only [L]
      rw [inner_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [real_inner_smul_right]
      suffices inner ℝ (f v) (yAct S (B t (z v).2 i) (f v)) = 0 by simp [this]
      have he := (yAct_bracket_and_skew S).2 (B t (z v).2 i) (f v) (f v)
      rw [real_inner_comm] at he
      linarith
    have hb (v : ℝ) (_ : v ∈ Icc (0 : ℝ) 1) : ‖f' v + L v‖ ≤ G (ω, v) := by
      have hEq : f' v + L v = ∑ i : Fin 2, δ i • X (some i :: w) (z v, ω) := by
        simp only [f', L, smul_sub, Finset.sum_sub_distrib, sub_add_cancel]
      rw [hEq]
      refine (norm_sum_le _ _).trans_eq ?_
      simp only [Fin.sum_univ_two, norm_smul, Real.norm_eq_abs, G, F]
    have hh := abs_norm_sub_norm_le_integral_of_skew_path hg hd hskew hb
    simpa [Z, f, z, δ] using hh
  have hbound := eLpNorm_intervalIntegral_unit_le_of_point (P := P) hG hp₁
    (L := A * ((|x 0 - y 0| + |x 1 - y 1|) * N)) (fun v _ => by
      have hi (i : Fin 2) :
          eLpNorm (fun ω => F i (ω, v)) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (|δ i| * (A * N)) :=
        eLpNorm_real_mul_norm_le ((hs (some i :: w) (z v)).aestronglyMeasurable)
          (abs_nonneg (δ i)) (hPtX i (z v))
      refine (eLpNorm_add_le (f := fun ω => F 0 (ω, v)) (g := fun ω => F 1 (ω, v)) hq).trans
        ((add_le_add (hi 0) (hi 1)).trans_eq ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      simp only [δ, Pi.sub_apply]
      ring)
  refine (eLpNorm_mono_enorm_ae (g := fun ω => ∫ v in (0 : ℝ)..1, G (ω, v))
    (((hs _ _).norm.sub (hs _ _).norm).aestronglyMeasurable) ?_).trans hbound
  exact ae_of_all _ fun ω => by
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ((hdom ω).trans (le_abs_self _))

private theorem eLpNorm_box_supremum_of_covariant_derivatives {P : Measure Ω}
    [IsProbabilityMeasure P] (S : YMHSetting n 𝔤 V) {T N κ A p : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hN : 1 ≤ N) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hA : 0 ≤ A) (hp : 8 / κ ≤ p)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (w : List (Option (Fin 2)))
    (hw : parabolicOrder w ≤ 10)
    (X : List (Option (Fin 2)) → ClosedSlab T × Ω → Y)
    (hX : ∀ v, StronglyMeasurable (X v))
    (hC : ∀ v, parabolicOrder v ≤ 13 → ∀ ω, Continuous fun z => X v (z, ω))
    (hPt : ∀ z, eLpNorm (fun ω => X w (z, ω)) (ENNReal.ofReal p) P ≤ ENNReal.ofReal A)
    (hPtT : ∀ z, eLpNorm (fun ω => X (none :: w) (z, ω)) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (A * N ^ 2))
    (hPtX : ∀ (i : Fin 2) z, eLpNorm (fun ω => X (some i :: w) (z, ω)) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (A * N))
    (hDT : ∀ ω x (t : Icc (0 : ℝ) T),
      HasDerivWithinAt (fun s => X w ((projIcc 0 T hT.le s, x), ω))
        (X (none :: w) ((t, x), ω)) (Icc 0 T) t)
    (hDX : ∀ ω (t : Icc (0 : ℝ) T) (x δ : Fin 2 → ℝ) r, r ∈ Icc (0 : ℝ) 1 →
      let y s := torusProj (x + s • δ)
      HasDerivWithinAt (fun s => X w ((t, y s), ω))
        (∑ i : Fin 2, δ i • (X (some i :: w) ((t, y r), ω) -
          yAct S (B t (y r) i) (X w ((t, y r), ω)))) (Icc 0 1) r) :
    let W (ω : Ω) := ⨆ z : ClosedSlab T, ‖X w (z, ω)‖ₑ
    AEStronglyMeasurable W P ∧
      eLpNorm W (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (quadraticTerminalBoxConstant * A * N ^ κ) := by
  intro W
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let D := Icc (0 : ℝ) T
  have htOrder : parabolicOrder (none :: w) ≤ 13 := by
    simp only [parabolicOrder_cons, Option.elim_none]
    omega
  have hxOrder (i : Fin 2) : parabolicOrder (some i :: w) ≤ 13 := by
    simp only [parabolicOrder_cons, Option.elim_some]
    omega
  let Z (q : (D × Torus2) × Ω) := ‖X w q‖
  have hZ : Measurable Z := (hX w).measurable.norm
  have hZc (ω : Ω) : Continuous (fun z => Z (z, ω)) := (hC w (by omega) ω).norm
  have hs (v) (z : D × Torus2) : StronglyMeasurable (fun ω => X v (z, ω)) :=
    (hX v).comp_measurable (measurable_const.prodMk measurable_id)
  have hp₈ : 8 ≤ p := ((le_div_iff₀ hκ).2 (by nlinarith)).trans hp
  have hp₁ : 1 ≤ p := by linarith
  have hq := ENNReal.one_le_ofReal.mpr hp₁
  let r := (N ^ 2)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hN)
  have hSqrt : Real.sqrt r = N⁻¹ := by
    rw [show r = (N⁻¹) ^ 2 by simp [r], Real.sqrt_sq (by positivity)]
  have hTime := eLpNorm_box_time_increment hp₁ w X hX hT (hC _ htOrder) hPtT hDT
  have hSpace := eLpNorm_box_space_increment hp₁ w X hX S B hA (zero_lt_one.trans_le hN)
    (fun i => hC _ (hxOrder i)) hPtX hDX
  obtain ⟨hm, hbox⟩ := eLpNorm_iSup_terminalSlab_torus_le hr hr hr₁ hT le_rfl hT.le le_rfl
    hp₁ hA hA Z hZ hZc
    (fun t x => (eLpNorm_norm _ (hs w (t, x)).aestronglyMeasurable).le.trans (hPt (t, x)))
    (by
      intro s t x y
      let X₁ (t : D) (x : Fin 2 → ℝ) (ω : Ω) := Z ((t, torusProj x), ω)
      change eLpNorm (fun ω => X₁ s x ω - X₁ t y ω) _ _ ≤ _
      rw [show (fun ω => X₁ s x ω - X₁ t y ω) =
        (fun ω => X₁ s x ω - X₁ t x ω) + (fun ω => X₁ t x ω - X₁ t y ω) by
          funext ω; dsimp; ring]
      refine (eLpNorm_add_le hq).trans ((add_le_add (hTime t s _) (hSpace t x y)).trans_eq ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      simp only [hSqrt, r, div_inv_eq_mul, mul_comm |(s : ℝ) - t|])
  exact ⟨by simpa only [W, Z, enorm_norm] using hm,
    by simpa only [W, Z, enorm_norm] using
      hbox.trans (quadratic_terminalBox_bound hκ hκ₁ hN hT hT₁ hA hp)⟩

/-- Internal. Normalized spacetime suprema of the actual centered words at one cutoff. -/
theorem cutoffQuadratic_centeredOuterJet_spacetimeSup_oneCutoff (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    UniformBound.{u} S χ (fun I ϰ C =>
      ∀ m M N₁ N₂ : ℕ, ∀ k : Fin 2, ∀ w : List (Option (Fin 2)), parabolicOrder w ≤ 10 →
      let L := fun ω j => (I.D ϰ ω m).ansatz.linear j
      let J (ω : _) t x := spaceTimeDerivativeWord (yAct S) I.B I.T
        (dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ M)
          (fun s y => Q (L ω N₁ s y) (covD (yAct S) (I.B s) k (L ω N₂ s) y))) w t x
      let U ω := ⨆ t ∈ Ioc 0 I.T, ⨆ x : Torus2,
        ENNReal.ofReal (((2 : ℝ) ^ M) ^ (1 - 2 * kappaOf ϰ - (parabolicOrder w : ℝ))) *
          ‖J ω t x - ∫ ξ, J ξ t x ∂I.P‖ₑ
      AEMeasurable U I.P ∧ ∀ p : ℝ, 2 ≤ p →
        eLpNorm U (ENNReal.ofReal p) I.P ≤
          ENNReal.ofReal (C * p * I.T ^ (-lambda1Of ϰ) *
            ((2 : ℝ) ^ max M (max N₁ N₂)) ^ (-kappaOf ϰ))) := by
  have hX := eventually_cutoffQuadratic_centeredRows_version S hχ
  have hPt := cutoffQuadratic_centeredOuterJetEstimate.{u} S hχ Q
  unfold CenteredOuterJetEstimate at hPt
  unfold UniformBound at hX hPt ⊢
  filter_upwards [hX, hPt, eventually_cutoffQuadraticTerminalRow_bound S hχ] with C₀ hX hPt hb
  obtain ⟨Ar, c, hAr, hc, hb⟩ := hb
  have hpos : ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), 0 < ϰ := eventually_mem_nhdsWithin
  have hsmall : ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ϰ < 1 / 2 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hX, hPt, hpos, hsmall] with ϰ hX hPt hϰ hϰ₁
  obtain ⟨TX, hTX, _, _, hX⟩ := hX
  obtain ⟨TP, hTP, C, hC, hPt⟩ := hPt
  let κ := kappaOf ϰ
  have hκ : 0 < κ := pow_pos hϰ _
  have hκ₁ : κ ≤ 1 := pow_le_one₀ hϰ.le (hϰ₁.le.trans (by norm_num))
  let C' := quadraticTerminalBoxConstant * C * (4 / κ)
  refine ⟨min TX TP, ⟨lt_min hTX.1 hTP.1, (min_le_left _ _).trans hTX.2⟩,
    C', mul_pos (mul_pos quadraticTerminalBoxConstant_pos hC) (by positivity), ?_⟩
  intro Ω _ I hI m M N₁ N₂ k w hw L J U
  let : IsProbabilityMeasure I.P := hI.1
  have hIX : I.Admissible C₀ ϰ TX := by
    obtain ⟨a, b, ⟨c, d⟩, e⟩ := hI
    exact ⟨a, b, ⟨c, d.trans (min_le_left _ _)⟩, e⟩
  have hIP : I.Admissible C₀ ϰ TP := by
    obtain ⟨a, b, ⟨c, d⟩, e⟩ := hI
    exact ⟨a, b, ⟨c, d.trans (min_le_right _ _)⟩, e⟩
  obtain ⟨f, _, _, hf, X, hXm, hRep, _, hEq⟩ := hX I hIX m M N₁ N₂ k Q
  let N := (2 : ℝ) ^ M
  let n₁ := (2 : ℝ) ^ N₁
  let n₂ := (2 : ℝ) ^ N₂
  let K := (2 : ℝ) ^ max M (max N₁ N₂)
  let D := ClosedSlab I.T
  let P := I.P
  let W ω := ⨆ z : D, ‖X w (z, ω)‖ₑ
  let Cw (v : List (Option (Fin 2))) :=
    Ar * I.T ^ (-deltaLossOf ϰ) * N ^ (parabolicOrder v + 2)
  have hT : 0 < I.T := hI.2.2.1.1
  have hT₁ : I.T ≤ 1 := hIX.2.2.1.2.trans (hTX.2.trans (by norm_num))
  have hN : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hK₀ : 0 < K := by dsimp [K]; positivity
  have hB : LiftSmooth I.T I.B := hI.2.2.2.2.1.1.2.1.1
  have hKs := isPositiveGapSmooth_yKernel hI.2.2.2.2.2.2.1.1 hI.2.2.2.2.2.2.2.2.1
  have hR (v) (hv : parabolicOrder v ≤ 13) :=
    bound_closedQuadraticRow I M v
      (show 0 ≤ Cw v from mul_nonneg (mul_nonneg hAr.le (Real.rpow_nonneg hT.le _))
        (by dsimp [N]; positivity)) hc.le (hb I hTX.2 hIX M v hv)
  have hX0 (v) (hv : parabolicOrder v ≤ 13) (z : D) (hz : (z.1 : ℝ) = 0) (ω : Ω) :
      X v (z, ω) = 0 := by
    rw [(hRep v hv z ω).2]
    have hr (s : D) : closedQuadraticRow I M v (s, z) = 0 := by
      apply (hR v hv).2
      change N ^ 2 * (z.1 : ℝ) ≤ 1 / 32
      rw [hz, mul_zero]
      norm_num
    change (∫ s, closedQuadraticRow I M v (s, z) (f (s, ω)) ∂closedSlabMeasure I.T) = 0
    simp only [hr, zero_apply, integral_zero]
  have hXc (v) (hv : parabolicOrder v ≤ 13) (ω : Ω) : Continuous (fun z : D => X v (z, ω)) := by
    have he : (fun z : D => X v (z, ω)) =
        fun z => ∫ s, closedQuadraticRow I M v (s, z) (f (s, ω)) ∂closedSlabMeasure I.T :=
      funext fun z => (hRep v hv z ω).2
    rw [he]
    exact continuous_integrated_closedQuadraticRow I hχ hB hKs M v
      (hR v hv).1 (hR v hv).2 _ (hf ω)
  have htOrder : parabolicOrder (none :: w) ≤ 13 := by
    simp only [parabolicOrder_cons, Option.elim_none]
    omega
  have hxOrder (i : Fin 2) : parabolicOrder (some i :: w) ≤ 13 := by
    simp only [parabolicOrder_cons, Option.elim_some]
    omega
  have hTorder (v) (hv : v ∈ [w, none :: w]) : parabolicOrder v ≤ 13 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · omega
    · exact htOrder
  have hXorder (v) (hv : v = w ∨ ∃ i : Fin 2, v = some i :: w) : parabolicOrder v ≤ 13 := by
    rcases hv with rfl | ⟨i, rfl⟩
    · omega
    · exact hxOrder i
  have hP (v) (hv : parabolicOrder v ≤ 13) (z : D) (p : ℝ) (hp : 2 ≤ p) :
      eLpNorm (fun ω => X v (z, ω)) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (C * p * I.T ^ (-3 * deltaLossOf ϰ) * N ^ parabolicOrder v / K) := by
    by_cases hz : 0 < (z.1 : ℝ)
    · rw [eLpNorm_congr_ae (hEq.mono fun ω hω => hω v hv z hz)]
      simpa only [sub_zero, Real.rpow_natCast, N, K] using
        (hPt I hIP m M N₁ N₂ k v hv z.1 ⟨hz, z.1.2.2⟩ z.2).2 p hp
    · have h := le_antisymm (le_of_not_gt hz) z.1.2.1
      rw [show (fun ω => X v (z, ω)) = (0 : Ω → Y) from funext (hX0 v hv z h), eLpNorm_zero]
      exact zero_le
  have hW : ∀ p : ℝ, 2 ≤ p →
      AEStronglyMeasurable W P ∧ eLpNorm W (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (C' * p * I.T ^ (-3 * deltaLossOf ϰ) *
          (N ^ ((parabolicOrder w : ℝ) + κ) / K)) := by
    intro p hp
    let q := (4 / κ) * p
    have hpq : p ≤ q := le_mul_of_one_le_left (by linarith)
      ((le_div_iff₀ hκ).2 (by linarith))
    have hq : 8 / κ ≤ q := by
      calc
        _ = (4 / κ) * 2 := by ring
        _ ≤ q := mul_le_mul_of_nonneg_left hp (by positivity)
    let A := C * q * I.T ^ (-3 * deltaLossOf ϰ) * N ^ parabolicOrder w / K
    have hA : 0 ≤ A := by
      dsimp [A]
      exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC.le (by linarith))
        (Real.rpow_nonneg hT.le _)) (pow_nonneg (zero_le_one.trans hN) _)) hK₀.le
    have hbT (z : D) : eLpNorm (fun ω => X (none :: w) (z, ω)) (ENNReal.ofReal q) P ≤
        ENNReal.ofReal (A * N ^ 2) := by
      refine (hP _ htOrder z q (hp.trans hpq)).trans_eq ?_
      dsimp [A]
      simp only [parabolicOrder_cons, Option.elim_none, pow_add]
      congr 1
      ring
    have hbX (i : Fin 2) (z : D) : eLpNorm (fun ω => X (some i :: w) (z, ω)) (ENNReal.ofReal q) P ≤
        ENNReal.ofReal (A * N) := by
      refine (hP _ (hxOrder i) z q (hp.trans hpq)).trans_eq ?_
      dsimp [A]
      simp only [parabolicOrder_cons, Option.elim_some, pow_add, pow_one]
      congr 1
      ring
    have hDT (ω : Ω) (x : Torus2) (t : Icc (0 : ℝ) I.T) :
        HasDerivWithinAt (fun s => X w ((projIcc 0 I.T hT.le s, x), ω))
          (X (none :: w) ((t, x), ω)) (Icc 0 I.T) t := by
      have ht : projIcc 0 I.T hT.le t = t := by
        apply Subtype.ext
        rw [coe_projIcc, min_eq_right t.2.2, max_eq_right t.2.1]
      have h := integrated_closedQuadraticRow_time I hχ hB hKs hT.le M w Cw
        (fun v hv => (hR v (hTorder v hv)).1) (fun v hv => (hR v (hTorder v hv)).2)
        _ (hf ω) x t.2
      have he (s : ℝ) := (hRep w (by omega) (projIcc 0 I.T hT.le s, x) ω).2
      have hn := (hRep (none :: w) htOrder (t, x) ω).2
      dsimp only at h
      rw [ht] at h
      rw [funext he, hn]
      exact h
    have hDX (ω : Ω) (t : Icc (0 : ℝ) I.T) (x δ : Fin 2 → ℝ) (r : ℝ) (hr : r ∈ Icc 0 1) :
        let y s := torusProj (x + s • δ)
        HasDerivWithinAt (fun s => X w ((t, y s), ω))
          (∑ i : Fin 2, δ i • (X (some i :: w) ((t, y r), ω) -
            yAct S (I.B t (y r) i) (X w ((t, y r), ω)))) (Icc 0 1) r := by
      intro y
      have hWv (z : D) : X w (z, ω) =
          ∫ s, closedQuadraticRow I M w (s, z) (f (s, ω)) ∂closedSlabMeasure I.T :=
        (hRep w (by omega) z ω).2
      have hXv (i : Fin 2) (z : D) : X (some i :: w) (z, ω) =
          ∫ s, closedQuadraticRow I M (some i :: w) (s, z) (f (s, ω)) ∂closedSlabMeasure I.T :=
        (hRep (some i :: w) (hxOrder i) z ω).2
      simp_rw [hWv, hXv]
      exact integrated_closedQuadraticRow_space I hχ hB hKs M w Cw
        (fun v hv => (hR v (hXorder v hv)).1) _ (hf ω) t x δ r hr
    obtain ⟨hWm, hWb⟩ := eLpNorm_box_supremum_of_covariant_derivatives (P := P)
      S hT hT₁ hN hκ hκ₁ hA hq I.B w hw X hXm hXc
      (fun z => hP _ (by omega) z q (hp.trans hpq)) hbT hbX hDT hDX
    refine ⟨hWm, (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpq)).trans
      (hWb.trans_eq ?_)⟩
    rw [Real.rpow_add (zero_lt_one.trans_le hN), Real.rpow_natCast]
    congr 1
    dsimp [A, q, C']
    ring
  let d := ENNReal.ofReal (N ^ (1 - 2 * κ - (parabolicOrder w : ℝ)))
  have hU : U =ᵐ[P] fun ω => d * W ω := by
    filter_upwards [hEq] with ω he
    simp only [U, W, ENNReal.mul_iSup, d]
    apply le_antisymm
    · refine iSup₂_le fun t ht => iSup_le fun x => ?_
      let z : D := (⟨t, ht.1.le, ht.2⟩, x)
      rw [← he w (by omega) z ht.1]
      exact le_iSup (fun z : D => d * ‖X w (z, ω)‖ₑ) z
    · refine iSup_le fun z : D => ?_
      by_cases hz : 0 < (z.1 : ℝ)
      · rw [he w (by omega) z hz]
        exact le_iSup_of_le (z.1 : ℝ) (le_iSup_of_le ⟨hz, z.1.2.2⟩
          (le_iSup (fun x => d * ‖J ω z.1 x - ∫ ξ, J ξ z.1 x ∂P‖ₑ) z.2))
      · rw [hX0 w (by omega) z (le_antisymm (le_of_not_gt hz) z.1.2.1) ω, enorm_zero, mul_zero]
        exact zero_le
  refine ⟨(aemeasurable_const.mul (hW 2 le_rfl).1.aemeasurable).congr hU.symm, fun p hp => ?_⟩
  rw [eLpNorm_congr_ae hU, eLpNorm_const_mul_ennreal (hW p hp).1]
  refine (mul_le_mul_right (hW p hp).2 d).trans ?_
  have hk : K = max N (max n₁ n₂) := by
    dsimp [K, N, n₁, n₂]
    rw [Monotone.map_max (pow_right_mono₀ (by norm_num : (1 : ℝ) ≤ 2)),
      Monotone.map_max (pow_right_mono₀ (by norm_num : (1 : ℝ) ≤ 2))]
  have htime := cutoffQuadratic_normalizedBand_majorant hϰ hϰ₁.le hT hT₁
    (N₁ := n₁) (N₂ := n₂) (zero_lt_one.trans_le hN) (parabolicOrder w)
  dsimp only [d]
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (zero_le_one.trans hN) _)]
  apply ENNReal.ofReal_le_ofReal
  rw [show N ^ (1 - 2 * κ - (parabolicOrder w : ℝ)) *
      (C' * p * I.T ^ (-3 * deltaLossOf ϰ) * (N ^ ((parabolicOrder w : ℝ) + κ) / K)) =
      (C' * p) * (I.T ^ (-3 * deltaLossOf ϰ) * N ^ (1 - 2 * κ - (parabolicOrder w : ℝ)) *
        (N ^ ((parabolicOrder w : ℝ) + κ) / K)) by ring]
  dsimp only at htime
  rw [← hk] at htime
  refine (mul_le_mul_of_nonneg_left htime
    (mul_nonneg (mul_nonneg (mul_nonneg quadraticTerminalBoxConstant_pos.le hC.le)
      (by positivity : 0 ≤ 4 / κ)) ((by norm_num : (0 : ℝ) ≤ 2).trans hp))).trans_eq ?_
  ring

/-- Internal. The normalized spacetime supremum retains the summable largest-band
decay after taking the supremum over all cutoffs. -/
theorem cutoffQuadratic_centeredOuterJet_spacetimeSup (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    UniformBound.{u} S χ (fun I ϰ C =>
      ∀ M N₁ N₂ : ℕ, ∀ k : Fin 2, ∀ w : List (Option (Fin 2)), parabolicOrder w ≤ 10 →
      let L := fun ω m j => (I.D ϰ ω m).ansatz.linear j
      let J m (ω : _) t x := spaceTimeDerivativeWord (yAct S) I.B I.T
        (dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ M)
          (fun s y => Q (L ω m N₁ s y) (covD (yAct S) (I.B s) k (L ω m N₂ s) y))) w t x
      let U ω := ⨆ m, ⨆ t ∈ Ioc 0 I.T, ⨆ x : Torus2,
        ENNReal.ofReal (((2 : ℝ) ^ M) ^ (1 - 2 * kappaOf ϰ - (parabolicOrder w : ℝ))) *
          ‖J m ω t x - ∫ ξ, J m ξ t x ∂I.P‖ₑ
      AEMeasurable U I.P ∧ ∀ p : ℝ, 2 ≤ p →
        eLpNorm U (ENNReal.ofReal p) I.P ≤
          ENNReal.ofReal (C * p * I.T ^ (-lambda1Of ϰ) *
            ((2 : ℝ) ^ max M (max N₁ N₂)) ^ (-kappaOf ϰ))) := by
  have h := cutoffQuadratic_centeredOuterJet_spacetimeSup_oneCutoff.{u} S hχ Q
  unfold UniformBound at h ⊢
  filter_upwards [h] with C₀ h
  filter_upwards [h] with ϰ h
  obtain ⟨T₀, hT₀, C, hC, h⟩ := h
  refine ⟨T₀, hT₀, 5 * C, mul_pos (by norm_num) hC, ?_⟩
  intro Ω _ I hI M N₁ N₂ k w hw L J U
  let d := ENNReal.ofReal (((2 : ℝ) ^ M) ^ (1 - 2 * kappaOf ϰ - (parabolicOrder w : ℝ)))
  let F m ω := ⨆ t ∈ Ioc 0 I.T, ⨆ x : Torus2,
    d * ‖J m ω t x - ∫ ξ, J m ξ t x ∂I.P‖ₑ
  let cap := max N₁ N₂
  have hZ (m : ℕ) (hm : m + 2 ≤ cap) : J m = 0 := by
    funext ω t x
    have hz := (cutoffQuadraticDuhamel_band_cutoff I hχ hI.2.2.2.1 ϰ Q k M N₁ N₂ ω).1 m hm
    have eq := congrArg (fun f => spaceTimeDerivativeWord (yAct S) I.B I.T f w t x) hz
    change J m ω t x = spaceTimeDerivativeWord (yAct S) I.B I.T 0 w t x at eq
    exact eq.trans (by rw [spaceTimeDerivativeWord_zero]; rfl)
  have hPlateau (m : ℕ) (hm : cap + 3 ≤ m) : J m = J (cap + 3) := by
    funext ω t x
    exact congrArg (fun f => spaceTimeDerivativeWord (yAct S) I.B I.T f w t x)
      ((cutoffQuadraticDuhamel_band_cutoff I hχ hI.2.2.2.1 ϰ Q k M N₁ N₂ ω).2 m hm)
  have hMeas (m : ℕ) : AEMeasurable (F m) I.P := (h I hI m M N₁ N₂ k w hw).1
  refine ⟨AEMeasurable.iSup hMeas, fun p hp => ?_⟩
  have hSup := (eLpNorm_iSup_le_of_dyadic_cutoff_plateau
    (ENNReal.one_le_ofReal.mpr (show 1 ≤ p by linarith)) cap F hMeas
      (fun m hm => ae_of_all _ fun ω => by simp [F, hZ m hm])
      (fun m hm => ae_of_all _ fun ω => by simp only [F, hPlateau m hm])
      (fun m => (h I hI m M N₁ N₂ k w hw).2 p hp)).2
  refine hSup.trans_eq ?_
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (5 : ℝ))]
  congr 1
  ring

/-- Internal. The centered jets are the actual covariant words of the centered
Duhamel field on a common event, through parabolic order thirteen. -/
theorem eventually_cutoffQuadratic_centeredBand_words (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    UniformBound.{u} S χ (fun I ϰ _ =>
      ∀ m M N₁ N₂ : ℕ, ∀ k : Fin 2,
      let L := fun ω j => (I.D ϰ ω m).ansatz.linear j
      let U (ω : _) := dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ M)
        (fun s y => Q (L ω N₁ s y) (covD (yAct S) (I.B s) k (L ω N₂ s) y))
      let J ω := spaceTimeDerivativeWord (yAct S) I.B I.T (U ω)
      let F ω s y := U ω s y - ∫ ξ, U ξ s y ∂I.P
      ∀ᵐ ω ∂I.P, IsParabolicC10On (yAct S) I.B I.T (F ω) ∧
        ∀ w, parabolicOrder w ≤ 13 → ∀ t ∈ Ioc 0 I.T, ∀ x,
          spaceTimeDerivativeWord (yAct S) I.B I.T (F ω) w t x =
            J ω w t x - ∫ ξ, J ξ w t x ∂I.P) := by
  have hX := eventually_cutoffQuadratic_centeredRows_version S hχ
  unfold UniformBound at hX ⊢
  filter_upwards [hX, eventually_cutoffQuadraticTerminalRow_bound S hχ] with C₀ hX hR
  obtain ⟨A, c, hA, hc, hR⟩ := hR
  filter_upwards [hX] with ϰ hX
  obtain ⟨T₀, hT₀, C, hC, hX⟩ := hX
  refine ⟨T₀, hT₀, C, hC, ?_⟩
  intro Ω _ I hI m M N₁ N₂ k L U J F
  have hT : 0 < I.T := hI.2.2.1.1
  have hB : LiftSmooth I.T I.B := hI.2.2.2.2.1.1.2.1.1
  have hK := isPositiveGapSmooth_yKernel hI.2.2.2.2.2.2.1.1 hI.2.2.2.2.2.2.2.2.1
  obtain ⟨g, _, _, hg, X, _, hRep, _, hEq⟩ := hX I hI m M N₁ N₂ k Q
  let D := ClosedSlab I.T
  let j (z : D) : ℝ × Torus2 := (z.1, z.2)
  have hj := measurePreserving_closedSlab I.T
  have hjm : MeasurableEmbedding j :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).prodMap MeasurableEmbedding.id
  have hpos : ∀ᵐ s ∂closedSlabMeasure I.T, 0 < (s.1 : ℝ) := by
    have him : ∀ᵐ t : ℝ ∂(volume.restrict (Ioc 0 I.T)), 0 < t :=
      (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ht.1
    have hp : ∀ᵐ s : ℝ × Torus2 ∂schauderCylinder I.T, 0 < s.1 :=
      (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioc 0 I.T))
        (ν := (volume : Measure Torus2))).ae him
    exact (hjm.ae_map_iff (p := fun s : ℝ × Torus2 => 0 < s.1)).mp (hj.map_eq ▸ hp)
  let N := (2 : ℝ) ^ M
  let b (w : List (Option (Fin 2))) := A * I.T ^ (-deltaLossOf ϰ) * N ^ (parabolicOrder w + 2)
  have hb w (hw : parabolicOrder w ≤ 13) t (ht : t ∈ Ioc 0 I.T) x s y (hs : 0 < s) :
      ‖schauderTerminalRow (yAct S) I.B (yKernel I.q I.p) χ I.T N w t x s y‖ ≤ b w := by
    have h := hR I hT₀.2 hI M w hw hs ht x y
    refine h.trans (mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg hA.le (Real.rpow_nonneg hT.le _)) (by positivity)) ?_)
    by_cases hlag : N ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16
    · rw [indicator_of_mem hlag]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    · rw [indicator_of_notMem hlag]
      exact zero_le_one
  have hz t (ht : t ∈ Ioc 0 I.T) x s y (hs : t ≤ s) w (hw : parabolicOrder w ≤ 13) :
      schauderTerminalRow (yAct S) I.B (yKernel I.q I.p) χ I.T N w t x s y = 0 := by
    have hlag : N ^ 2 * (t - s) ∉ Icc (1 / 16 : ℝ) 16 := fun h =>
      (by norm_num : ¬ (1 / 16 : ℝ) ≤ 0)
        (h.1.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N) (sub_nonpos.mpr hs)))
    apply norm_le_zero_iff.mp
    have h := hR I hT₀.2 hI M w hw (ht.1.trans_le hs) ht x y
    simpa only [N, indicator_of_notMem hlag, mul_zero] using h
  filter_upwards [hEq] with ω he
  let f (s : ℝ) (y : Torus2) := g ((projIcc 0 I.T hT.le s, y), ω)
  have hf (z : D) : f z.1 z.2 = g (z, ω) := by
    have h : projIcc 0 I.T hT.le z.1 = z.1 := by
      apply Subtype.ext
      rw [coe_projIcc, min_eq_right z.1.2.2, max_eq_right z.1.2.1]
    dsimp only [f]
    rw [h]
  have hfi : Integrable (Function.uncurry f) (schauderCylinder I.T) :=
    (hj.integrable_comp_emb hjm).mp ((hg ω).congr (ae_of_all _ fun z => (hf z).symm))
  let Φ := dyadicDuhamel (yKernel I.q I.p) χ N f
  have hΦ := cutoffQuadraticDuhamel_words_of_rowBound I hχ hB hK M 13 b hb hz f hfi
  have hei w (hw : parabolicOrder w ≤ 13) t (ht : t ∈ Ioc 0 I.T) x :
      spaceTimeDerivativeWord (yAct S) I.B I.T Φ w t x = J ω w t x - ∫ ξ, J ξ w t x ∂I.P := by
    let z : D := (⟨t, ht.1.le, ht.2⟩, x)
    have hx := he w hw z ht.1
    rw [(hRep w hw z ω).2] at hx
    change spaceTimeDerivativeWord (yAct S) I.B I.T
      (dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ M) f) w t x = _
    rw [(hΦ w hw t ht x).2, ← hx, ← hj.map_eq, hjm.integral_map]
    apply integral_congr_ae
    filter_upwards [hpos] with s hs
    dsimp only [j]
    rw [hf s, ite_eq_left ⟨hs, ht.1⟩]
  have heφ t (ht : t ∈ Ioc 0 I.T) : F ω t = Φ t :=
    funext fun x => (hei [] (by decide) t ht x).symm
  have hC10 : IsParabolicC10On (yAct S) I.B I.T Φ :=
    (schauderDuhamel_words_of_uniform_rows (yAct S) I.B (yKernel I.q I.p) hT
      (show 0 < N by dsimp [N]; positivity) hχ hB hK
      (fun w hw => ⟨b w, fun t ht x s y hs _ => hb w (by omega) t ht x s y hs⟩) f hfi).2.1
  refine ⟨(isParabolicC10On_congr_Ioc heφ).2 hC10, fun w hw t ht x => ?_⟩
  exact (congrFun (spaceTimeDerivativeWord_congr_Ioc heφ w t ht) x).trans (hei w hw t ht x)

/-- Internal. Centered band pairs have summable moments in the actual block norm. -/
theorem cutoffQuadratic_centeredBand_solBlockNorm (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    UniformBound.{u} S χ (fun I ϰ C =>
      ∀ m M N₁ N₂ : ℕ, ∀ k : Fin 2,
      let L := fun ω j => (I.D ϰ ω m).ansatz.linear j
      let U (ω : _) := dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ M)
        (fun s y => Q (L ω N₁ s y) (covD (yAct S) (I.B s) k (L ω N₂ s) y))
      let F ω s y := U ω s y - ∫ ξ, U ξ s y ∂I.P
      let B ω := solBlockNorm (yAct S) I.B I.T (1 - 2 * kappaOf ϰ) 0 ((2 : ℝ) ^ M) (F ω)
      AEMeasurable B I.P ∧ ∀ p : ℝ, 2 ≤ p →
        eLpNorm B (ENNReal.ofReal p) I.P ≤
          ENNReal.ofReal (C * p * I.T ^ (-lambda1Of ϰ) *
            ((2 : ℝ) ^ max M (max N₁ N₂)) ^ (-kappaOf ϰ))) := by
  classical
  have hSup := cutoffQuadratic_centeredOuterJet_spacetimeSup_oneCutoff.{u} S hχ Q
  have hWord := eventually_cutoffQuadratic_centeredBand_words.{u} S hχ Q
  unfold UniformBound at hSup hWord ⊢
  filter_upwards [hSup, hWord] with C₀ hSup hWord
  filter_upwards [hSup, hWord] with ϰ hSup hWord
  obtain ⟨T₁, hT₁, C, hC, hSup⟩ := hSup
  obtain ⟨T₂, hT₂, _, _, hWord⟩ := hWord
  let words (i : Fin 11) := spaceTimeWords (i : ℕ)
  let a := Σ i : Fin 11, Fin (words i).length
  let d := (Fintype.card a : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  refine ⟨min T₁ T₂, ⟨lt_min hT₁.1 hT₂.1, (min_le_left _ _).trans hT₁.2⟩,
    (d + 1) * C, mul_pos (by linarith) hC, ?_⟩
  intro Ω _ I hI m M N₁ N₂ k L U F B
  have hI₁ : I.Admissible C₀ ϰ T₁ := by
    obtain ⟨a, b, ⟨c, d⟩, e⟩ := hI
    exact ⟨a, b, ⟨c, d.trans (min_le_left _ _)⟩, e⟩
  have hI₂ : I.Admissible C₀ ϰ T₂ := by
    obtain ⟨a, b, ⟨c, d⟩, e⟩ := hI
    exact ⟨a, b, ⟨c, d.trans (min_le_right _ _)⟩, e⟩
  let w (i : a) := (words i.1).get i.2
  have hw (i : a) : parabolicOrder (w i) = i.1 :=
    (mem_spaceTimeWords_iff _ _).mp (List.get_mem ..)
  let J ω := spaceTimeDerivativeWord (yAct S) I.B I.T (U ω)
  let α := 1 - 2 * kappaOf ϰ
  let N := (2 : ℝ) ^ M
  let E (i : a) (ω : Ω) := ⨆ t ∈ Ioc 0 I.T, ⨆ x : Torus2,
    ENNReal.ofReal (N ^ (α - (parabolicOrder (w i) : ℝ))) *
      ‖J ω (w i) t x - ∫ ξ, J ξ (w i) t x ∂I.P‖ₑ
  have hm i : AEMeasurable (E i) I.P :=
    (hSup I hI₁ m M N₁ N₂ k (w i) ((hw i).le.trans (by omega))).1
  have hEq : B =ᵐ[I.P] fun ω => ⨆ j : Fin 11, ∑ i : Fin (words j).length, E ⟨j, i⟩ ω := by
    filter_upwards [hWord I hI₂ m M N₁ N₂ k] with ω hω
    dsimp only [B, solBlockNorm]
    rw [ite_eq_left hω.1]
    apply iSup_congr
    intro j
    simp only [weightedSpaceTimeSup, weightedWordSup, neg_zero, zero_div, Real.rpow_zero,
      ENNReal.ofReal_one, one_mul, ← List.sum_map_mul_left]
    rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
    apply Finset.sum_congr rfl
    intro i _
    have hi : parabolicOrder (w ⟨j, i⟩) ≤ 10 :=
      (hw ⟨j, i⟩).le.trans (by omega)
    dsimp only [E]
    rw [hw ⟨j, i⟩, ENNReal.mul_iSup]
    refine iSup_congr fun t => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun ht => ?_
    rw [ENNReal.mul_iSup]
    exact iSup_congr fun x => congrArg (fun y : Y => ENNReal.ofReal (N ^ (α - (j : ℕ))) * ‖y‖ₑ)
      (hω.2 _ (hi.trans (by decide)) t ht x)
  have hRows (j : Fin 11) : AEMeasurable (fun ω => ∑ i : Fin (words j).length, E ⟨j, i⟩ ω) I.P := by
    rw [show (fun ω => ∑ i : Fin (words j).length, E ⟨j, i⟩ ω) = ∑ i, E ⟨j, i⟩ from
      funext fun ω => (Finset.sum_apply ω Finset.univ (fun i => E ⟨j, i⟩)).symm]
    exact Finset.aemeasurable_sum Finset.univ (fun i _ => hm ⟨j, i⟩)
  have hBm : AEMeasurable B I.P := (AEMeasurable.iSup hRows).congr hEq.symm
  refine ⟨hBm, fun p hp => ?_⟩
  let K := C * p * I.T ^ (-lambda1Of ϰ) * ((2 : ℝ) ^ max M (max N₁ N₂)) ^ (-kappaOf ϰ)
  have hK : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC.le (by linarith))
      (Real.rpow_nonneg hI.2.2.1.1.le _)) (by positivity)
  have hdom : ∀ᵐ ω ∂I.P, B ω ≤ (∑ i : a, E i) ω := by
    filter_upwards [hEq] with ω he
    rw [he, Finset.sum_apply, Fintype.sum_sigma]
    exact iSup_le fun j => Finset.single_le_sum
      (f := fun x : Fin 11 => ∑ i : Fin (words x).length, E ⟨x, i⟩ ω)
      (fun _ _ => zero_le) (Finset.mem_univ j)
  refine (eLpNorm_mono_enorm_ae (g := ∑ i : a, E i) hBm.aestronglyMeasurable
    (hdom.mono fun _ h => by simpa only [enorm_eq_self] using h)).trans ?_
  refine (eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr (by linarith))).trans ?_
  have hE (i : a) : eLpNorm (E i) (ENNReal.ofReal p) I.P ≤ ENNReal.ofReal K :=
    (hSup I hI₁ m M N₁ N₂ k (w i) ((hw i).le.trans (by omega))).2 p hp
  refine (Finset.sum_le_sum fun (i : a) _ => hE i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul hd]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (d + 1) * K := mul_le_mul_of_nonneg_right (by linarith) hK
    _ = _ := by dsimp [K]; ring

end YangMillsGlobal.Proofs.CutoffEnhancement
