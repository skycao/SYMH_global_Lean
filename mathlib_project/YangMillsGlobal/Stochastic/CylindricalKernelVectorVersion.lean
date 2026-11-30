/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalKernelContinuousVersion
public import YangMillsGlobal.Stochastic.CylindricalKernelCovariance

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.YMFlow.TorusCalculus

/-!
# Continuous vector versions and varying upper cutoffs

The scalar continuous versions assemble in the standard orthonormal
basis. For a fixed kernel, moving the upper cutoff changes each
deterministic row only on the intervening time strip.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {W : Ω → ℝ → TestDual Y} [IsProbabilityMeasure P]

/-- Rowwise positive Hölder estimates for the deterministic inputs give
a jointly measurable vector version with continuous paths. The version
agrees almost everywhere with the vector integral at each fixed time. -/
theorem IsCylindricalWiener.exists_continuous_modification_cylindricalVectorIntegral
    [MeasurableSpace Y] [BorelSpace Y]
    (hW : IsCylindricalWiener 𝓕 P W) {a b : ℝ} (hab : a ≤ b)
    (F : Icc a b → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (C γ : Fin (Module.finrank ℝ Y) → ℝ≥0) (hγ : ∀ j, 0 < γ j)
    (hF : ∀ j, HolderWith (C j) (γ j) (fun t => F t j)) :
    ∃ V : Icc a b × Ω → Y, Measurable V ∧
      (∀ ω, Continuous (fun t => V (t, ω))) ∧
      ∀ t, (fun ω => V (t, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F t) := by
  choose V hV hcont he using (fun j =>
    hW.exists_continuous_modification_cylindricalIntegration hab (fun t => F t j) (hγ j) (hF j))
  let e := stdOrthonormalBasis ℝ Y
  refine ⟨fun p => ∑ j, V j p • e j, ?_, ?_, ?_⟩
  · exact Finset.measurable_sum Finset.univ (fun j _ =>
      (continuous_id.smul (continuous_const (y := e j))).measurable.comp (hV j))
  · intro ω
    exact continuous_finsetSum Finset.univ (fun j _ => (hcont j ω).smul continuous_const)
  · intro t
    filter_upwards [ae_all_iff.2 (fun j => he j t)] with ω hω
    exact Finset.sum_congr rfl fun j _ => congrArg (fun c : ℝ => c • e j) (hω j)

/-- On nested windows with a common lower cutoff, the difference of the two `L²` rows is
the row on the added window. -/
theorem ae_sub_cylindricalKernelRowOn_of_le
    (K : ℝ → Torus2 → Y →L[ℝ] Y) (j : Fin (Module.finrank ℝ Y)) {r s t : ℝ}
    (hrs : r ≤ s) (hst : s ≤ t)
    (f g : Lp Y 2 (volume : Measure (ℝ × Torus2)))
    (hf : f =ᵐ[volume] cylindricalKernelRowOn K j r t)
    (hg : g =ᵐ[volume] cylindricalKernelRowOn K j r s) :
    ((f - g : Lp Y 2 _) : (ℝ × Torus2) → Y) =ᵐ[volume] cylindricalKernelRowOn K j s t := by
  filter_upwards [Lp.coeFn_sub f g, hf, hg] with z hz hzt hzs
  rw [hz, Pi.sub_apply, hzt, hzs]
  let A (u : ℝ) : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc r u
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc s t
  let row := cylindricalKernelRow K j
  change (A t).indicator row z - (A s).indicator row z = D.indicator row z
  by_cases hs : z ∈ A s
  · have ht : z ∈ A t := ⟨hs.1, hs.2.trans hst⟩
    have hd : z ∉ D := fun h => h.1.not_ge hs.2
    rw [indicator_of_mem ht, indicator_of_mem hs, indicator_of_notMem hd, sub_self]
  · by_cases ht : z ∈ A t
    · have hd : z ∈ D := ⟨lt_of_not_ge (fun hp => hs ⟨ht.1, hp⟩), ht.2⟩
      rw [indicator_of_mem ht, indicator_of_notMem hs, indicator_of_mem hd, sub_zero]
    · have hd : z ∉ D := fun hd => ht ⟨hrs.trans_lt hd.1, hd.2⟩
      rw [indicator_of_notMem ht, indicator_of_notMem hs, indicator_of_notMem hd, sub_zero]

/-- If a kernel row is bounded by `B` on a compact time window, the
time-space `L²` input is half-Hölder in its upper cutoff. Its constant
includes the actual volume of the torus. -/
theorem holderWith_cylindricalKernelRowOn_of_bound
    (K : ℝ → Torus2 → Y →L[ℝ] Y) (j : Fin (Module.finrank ℝ Y)) {r T : ℝ}
    (F : Icc r T → cylindricalIntervalClosure Y) (B : ℝ≥0)
    (hF : ∀ t, (F t : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn K j r t)
    (hB : ∀ z ∈ Icc r T ×ˢ (univ : Set Torus2), ‖cylindricalKernelRow K j z‖ ≤ B) :
    HolderWith (B * ((volume : Measure Torus2) univ).toNNReal ^ (1 / 2 : ℝ)) (1 / 2) F := by
  let μ : Measure (ℝ × Torus2) := volume
  let ν := (volume : Measure Torus2) univ
  have hν : ν ≠ ∞ := measure_ne_top _ _
  have hC : (↑(B * ν.toNNReal ^ (1 / 2 : ℝ)) : ℝ≥0∞) = (B : ℝ≥0∞) * ν ^ (1 / 2 : ℝ) := by
    rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (by norm_num : 0 ≤ (1 / 2 : ℝ)),
      ENNReal.coe_toNNReal hν]
  have hα : (((1 / 2 : ℝ≥0)) : ℝ) = (1 / 2 : ℝ) := by norm_num
  have horder (s t : Icc r T) (hst : (s : ℝ) ≤ t) :
      edist (F t) (F s) ≤ ((B : ℝ≥0∞) * ν ^ (1 / 2 : ℝ)) * edist t s ^ (1 / 2 : ℝ) := by
    let g (u : Icc r T) : Lp Y 2 μ := F u
    let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (s : ℝ) (t : ℝ)
    let row := cylindricalKernelRow K j
    have hD : MeasurableSet D := measurableSet_Ioc.preimage measurable_fst
    have hdif : ((g t - g s : Lp Y 2 μ) : (ℝ × Torus2) → Y) =ᵐ[μ] D.indicator row :=
      ae_sub_cylindricalKernelRowOn_of_le K j s.2.1 hst (g t) (g s) (hF t) (hF s)
    have hSm : AEStronglyMeasurable (D.indicator row) μ :=
      (Lp.aestronglyMeasurable (g t - g s)).congr hdif
    have hvol : μ D = edist t s * ν := by
      have hset : D = Ioc (s : ℝ) (t : ℝ) ×ˢ (univ : Set Torus2) := by
        ext z
        simp [D]
      change (volume : Measure (ℝ × Torus2)) D = _
      rw [hset, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, edist_dist,
        Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hst)]
    calc
      edist (F t) (F s) = eLpNorm (D.indicator row) 2 μ := by
        change edist (g t) (g s) = _
        rw [Lp.edist_def]
        exact eLpNorm_congr_ae ((Lp.coeFn_sub (g t) (g s)).symm.trans hdif)
      _ ≤ eLpNorm (D.indicator (fun _ => (B : ℝ))) 2 μ := by
        apply eLpNorm_mono_ae_real hSm
        refine ae_of_all _ fun z => ?_
        by_cases hz : z ∈ D
        · rw [indicator_of_mem hz, indicator_of_mem hz]
          exact hB z ⟨⟨s.2.1.trans hz.1.le, hz.2.trans t.2.2⟩, mem_univ z.2⟩
        · rw [indicator_of_notMem hz, indicator_of_notMem hz, norm_zero]
      _ = _ := by
        have hBn : ‖(B : ℝ)‖ₑ = (B : ℝ≥0∞) := by
          simpa only [ENNReal.ofReal_coe_nnreal] using
            (Real.enorm_eq_ofReal (show 0 ≤ (B : ℝ) from B.2))
        rw [eLpNorm_indicator_const hD.nullMeasurableSet (by norm_num) (by simp), hvol,
          ENNReal.toReal_ofNat, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ))]
        calc
          _ = (B : ℝ≥0∞) * (edist t s ^ (1 / 2 : ℝ) * ν ^ (1 / 2 : ℝ)) :=
            congrArg (fun c : ℝ≥0∞ => c * _) hBn
          _ = _ := by ac_rfl
  intro s t
  rw [hC, hα]
  rcases le_total (s : ℝ) (t : ℝ) with h | h
  · simpa only [edist_comm] using horder s t h
  · exact horder t s h

private theorem norm_cylindricalKernelRows_le
    (K : ℝ → Torus2 → Y →L[ℝ] Y) {r T : ℝ} {U : Set ℝ} (hS : Icc r T ⊆ U)
    (hK : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => K z.1 (torusProj z.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ)))) :
    ∃ B : ℝ≥0, ∀ j : Fin (Module.finrank ℝ Y), ∀ z ∈ Icc r T ×ˢ (univ : Set Torus2),
      ‖cylindricalKernelRow K j z‖ ≤ B := by
  let S := Icc r T ×ˢ (univ : Set Torus2)
  let π : (ℝ × (Fin 2 → ℝ)) → ℝ × Torus2 := Prod.map id torusProj
  have hπ : IsOpenQuotientMap π := IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
  have hlift : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => K z.1 (torusProj z.2)) (π ⁻¹' S) :=
    hK.continuousOn.mono (fun z hz => ⟨hS hz.1, mem_univ z.2⟩)
  have hcont : ContinuousOn (fun z : ℝ × Torus2 => K z.1 z.2) S := by
    apply continuousOn_iff_continuous_domRestrict.2
    apply (hπ.restrictPreimage S).continuous_comp_iff.1
    exact continuousOn_iff_continuous_domRestrict.1 hlift
  have hcompact : IsCompact S := isCompact_Icc.prod isCompact_univ
  obtain ⟨b, hb⟩ := hcompact.bddAbove_image hcont.norm
  refine ⟨⟨max 0 b, le_max_left _ _⟩, fun j z hz => ?_⟩
  let e := stdOrthonormalBasis ℝ Y
  calc
    ‖cylindricalKernelRow K j z‖ = ‖(K z.1 z.2).adjoint (e j)‖ := by
      rw [cylindricalKernelRow_eq_adjoint]
    _ ≤ ‖(K z.1 z.2).adjoint‖ * ‖e j‖ := (K z.1 z.2).adjoint.le_opNorm _
    _ = ‖K z.1 z.2‖ := by rw [ContinuousLinearMap.adjoint.norm_map, e.norm_eq_one j, mul_one]
    _ ≤ _ := (hb (mem_image_of_mem (fun z => ‖K z.1 z.2‖) hz)).trans (le_max_right _ _)

/-- The actual rows of a smooth deterministic kernel, cut off at each
upper endpoint of a nonnegative slab, admit half-Hölder closed-domain
representatives. -/
theorem exists_holderWith_cylindricalKernelSlabInputs
    (K : ℝ → Torus2 → Y →L[ℝ] Y) {r T : ℝ≥0} {U : Set ℝ}
    (hS : Icc (r : ℝ) (T : ℝ) ⊆ U)
    (hK : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => K z.1 (torusProj z.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ)))) :
    ∃ F : Icc (r : ℝ) (T : ℝ) → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
      (∀ t j, (F t j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn K j r t) ∧
      ∃ C : ℝ≥0, ∀ j, HolderWith C (1 / 2) (fun t => F t j) := by
  have hslab (t : Icc (r : ℝ) (T : ℝ)) (j : Fin (Module.finrank ℝ Y)) :
      ∃ G : cylindricalIntervalClosure Y,
        (G : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume] cylindricalKernelRowOn K j r t := by
    let u : ℝ≥0 := ⟨t, r.coe_nonneg.trans t.2.1⟩
    have hru : r ≤ u := NNReal.coe_le_coe.mp t.2.1
    exact exists_cylindricalKernelSlabInput K j hru (fun s hs => hS ⟨hs.1, hs.2.trans t.2.2⟩) hK
  choose F hF using hslab
  obtain ⟨B, hB⟩ := norm_cylindricalKernelRows_le K hS hK
  refine ⟨F, hF, B * ((volume : Measure Torus2) univ).toNNReal ^ (1 / 2 : ℝ), fun j => ?_⟩
  exact holderWith_cylindricalKernelRowOn_of_bound K j (fun t => F t j) B
    (fun t => hF t j) (hB j)

/-- A fixed smooth kernel integrated up to its varying endpoint has a
jointly measurable continuous vector version on a compact slab. The
comparison with the frozen integral holds almost everywhere at every
fixed endpoint. -/
theorem IsCylindricalWiener.exists_continuous_modification_noisePathIntegral_of_slab
    [MeasurableSpace Y] [BorelSpace Y]
    (hW : IsCylindricalWiener 𝓕 P W) (K : ℝ → Torus2 → Y →L[ℝ] Y) {r T : ℝ≥0} (hrT : r ≤ T)
    {U : Set ℝ} (hU : IsOpen U) (hS : Icc (r : ℝ) (T : ℝ) ⊆ U)
    (hK : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => K z.1 (torusProj z.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ)))) :
    ∃ V : Icc (r : ℝ) (T : ℝ) × Ω → Y, Measurable V ∧
      (∀ ω, Continuous (fun t => V (t, ω))) ∧
      ∀ t, (fun ω => V (t, ω)) =ᵐ[P] fun ω => noisePathIntegral (W ω) K r t := by
  obtain ⟨F, hF, C, hholder⟩ := exists_holderWith_cylindricalKernelSlabInputs K hS hK
  obtain ⟨V, hV, hcont, hsec⟩ := hW.exists_continuous_modification_cylindricalVectorIntegral
    (NNReal.coe_le_coe.mpr hrT) F (fun _ => C) (fun _ => 1 / 2) (fun _ => by norm_num) hholder
  refine ⟨V, hV, hcont, fun t => ?_⟩
  let u : ℝ≥0 := ⟨t, r.coe_nonneg.trans t.2.1⟩
  have hru : r ≤ u := NNReal.coe_le_coe.mp t.2.1
  obtain ⟨G, hG, he⟩ := hW.exists_ae_noisePathIntegral_eq_cylindricalVectorIntegral
    (K := K) hU hru (fun s hs => hS ⟨hs.1, hs.2.trans t.2.2⟩) hK
  have heq : G = F t := funext fun j => Subtype.ext (Lp.ext ((hG j).trans (hF t j).symm))
  rw [heq] at he
  exact (hsec t).trans he.symm

end YangMillsGlobal
