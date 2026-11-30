/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import YangMillsGlobal.Heat.CurvatureKernelBounds

import YangMillsGlobal.Stochastic.NearYMDecayCutoffError
import YangMillsGlobal.Stochastic.RefinedFluctuations

/-! # Changing the order of integration in the terminal curvature trace -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace Interval

namespace YangMillsGlobal

private theorem continuousOn_covHeatKernel_terminal_allSpatial
    {n : ℕ} {𝔤 V : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S : YMHSetting n 𝔤 V) {U : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket U B q)
    {σ : ℝ} (hσU : σ < U) :
    ContinuousOn (fun p : ℝ × (Torus2 × Torus2) => q p.1 p.2.1 U p.2.2)
      (Ioc (0 : ℝ) σ ×ˢ (Set.univ : Set (Torus2 × Torus2))) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_fundamentalSol_terminal_slice hq le_rfl).comp
    (((continuous_fst.comp continuous_subtype_val).subtype_mk
      (fun p => ⟨p.property.1.1, p.property.1.2.trans_lt hσU⟩)).prodMk
      (continuous_snd.comp continuous_subtype_val))

/-- The actual trace is integrable on the separated source window and terminal torus. -/
theorem integrable_terminalCurvatureTrace
    {n : ℕ} {𝔤 V : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S : YMHSetting n 𝔤 V) {U : ℝ} (hU : U ≤ 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 U) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket U B q)
    {σ : ℝ≥0} (hσ : 0 < σ) (hσU : (σ : ℝ) < U) :
    Integrable
      (fun p : Torus2 × (ℝ × Torus2) =>
        ∑ j : Fin (Module.finrank ℝ (OneFormVal 𝔤)),
          inner ℝ (q p.2.1 p.2.2 U p.1 (stdOrthonormalBasis ℝ (OneFormVal 𝔤) j))
            (Proofs.curvatureHeatAction S.bracket (curvature S (B U) p.1)
              (q p.2.1 p.2.2 U p.1 (stdOrthonormalBasis ℝ (OneFormVal 𝔤) j))))
      ((volume : Measure Torus2).prod
        ((volume : Measure (ℝ × Torus2)).restrict
          (Prod.fst ⁻¹' Ioc (0 : ℝ) (σ : ℝ)))) := by
  classical
  let window : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) (σ : ℝ)
  let D : Set (Torus2 × (ℝ × Torus2)) := univ ×ˢ window
  let ν : Measure (ℝ × Torus2) := (volume : Measure (ℝ × Torus2)).restrict window
  let e := stdOrthonormalBasis ℝ (OneFormVal 𝔤)
  let act (x : Torus2) := Proofs.curvatureHeatAction S.bracket (curvature S (B U) x)
  let F (p : Torus2 × (ℝ × Torus2)) :=
    ∑ j : Fin (Module.finrank ℝ (OneFormVal 𝔤)),
      inner ℝ (q p.2.1 p.2.2 U p.1 (e j)) (act p.1 (q p.2.1 p.2.2 U p.1 (e j)))
  have hσ₀ : (0 : ℝ) < σ := NNReal.coe_pos.mpr hσ
  have hU₀ : 0 < U := hσ₀.trans hσU
  have hGap : 0 < U - (σ : ℝ) := sub_pos.mpr hσU
  have hQcont : ContinuousOn (fun p : ℝ × (Torus2 × Torus2) =>
      q p.1 p.2.1 U p.2.2)
      (Ioc (0 : ℝ) (σ : ℝ) ×ˢ (univ : Set (Torus2 × Torus2))) :=
    continuousOn_covHeatKernel_terminal_allSpatial S hq hσU
  have hReorder : ContinuousOn (fun p : Torus2 × (ℝ × Torus2) =>
      q p.2.1 p.2.2 U p.1) D := by
    apply hQcont.comp (continuous_snd.fst.prodMk
      (continuous_snd.snd.prodMk continuous_fst)).continuousOn
    intro p hp
    have hs : p.2.1 ∈ Ioc (0 : ℝ) (σ : ℝ) := by
      simpa [window] using hp.2
    exact ⟨hs, mem_univ _⟩
  have hFc : Continuous (fun x : Torus2 => curvature S (B U) x) :=
    (continuous_curvature_on_torus_slab S hU₀ (hB.1.of_le (by simp))).comp
      (continuous_const.prodMk continuous_id :
        Continuous (fun x : Torus2 => (⟨U, hU₀.le, le_rfl⟩, x) :
          Torus2 → Icc 0 U × Torus2))
  let action := Proofs.curvatureHeatAction S.bracket
  have hAct : Continuous act := action.continuous.comp hFc
  have hTerm (j : Fin (Module.finrank ℝ (OneFormVal 𝔤))) :
      ContinuousOn (fun p : Torus2 × (ℝ × Torus2) =>
        inner ℝ (q p.2.1 p.2.2 U p.1 (e j))
          (act p.1 (q p.2.1 p.2.2 U p.1 (e j)))) D := by
    have hcol : ContinuousOn (fun p : Torus2 × (ℝ × Torus2) =>
        q p.2.1 p.2.2 U p.1 (e j)) D :=
      hReorder.clm_apply continuousOn_const
    have hrow : ContinuousOn (fun p : Torus2 × (ℝ × Torus2) =>
        act p.1 (q p.2.1 p.2.2 U p.1 (e j))) D :=
      (hAct.comp continuous_fst).continuousOn.clm_apply hcol
    exact hcol.inner hrow
  have hFcont : ContinuousOn F D := by
    dsimp only [F]
    exact continuousOn_finsetSum Finset.univ (fun j _ => hTerm j)
  have hD : MeasurableSet D := by
    dsimp [D, window]
    exact MeasurableSet.univ.prod (measurableSet_Ioc.preimage measurable_fst)
  have hμ : (volume : Measure Torus2).prod ν =
      (volume : Measure (Torus2 × (ℝ × Torus2))).restrict D := by
    calc
      (volume : Measure Torus2).prod ν =
          (volume.restrict (Set.univ : Set Torus2)).prod ν := by simp
      _ = ((volume : Measure Torus2).prod (volume : Measure (ℝ × Torus2))).restrict
          (Set.univ ×ˢ window) := Measure.prod_restrict Set.univ window
      _ = (volume : Measure (Torus2 × (ℝ × Torus2))).restrict D := by
        simp [D, Measure.volume_eq_prod]
  have hFsm : AEStronglyMeasurable F ((volume : Measure Torus2).prod ν) := by
    rw [hμ]
    exact hFcont.aestronglyMeasurable hD
  let horizon : ℝ≥0 := ⟨U, hU₀.le⟩
  let Φ := (Proofs.nearYangMillsCurvatureSize S horizon B).toReal
  obtain ⟨H, hH, hGaussian⟩ :=
    Proofs.exists_norm_isCovHeatKernelCurv_le_gaussian_sourceCurvature S
  let E := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ * U * Φ)
  let C := H * E / (U - (σ : ℝ))
  have hCpos : 0 < C := by dsimp only [C, E]; positivity
  have hqBound (x : Torus2) (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (σ : ℝ))
      (y : Torus2) : ‖q s y U x‖ ≤ C := by
    have hsU := hs.2.trans_lt hσU
    have hd : 0 < U - s := sub_pos.mpr hsU
    have h := hGaussian (U := horizon) hB hq hU ⟨hs.1, hsU⟩ y x
    change ‖q s y U x‖ ≤ H * E * (Real.exp (-‖x - y‖ ^ 2 / (8 * (U - s))) / (U - s)) at h
    have hExp : Real.exp (-‖x - y‖ ^ 2 / (8 * (U - s))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hRatio : Real.exp (-‖x - y‖ ^ 2 / (8 * (U - s))) / (U - s) ≤
        1 / (U - (σ : ℝ)) :=
      (div_le_div_of_nonneg_right hExp hd.le).trans
        (div_le_div_of_nonneg_left zero_le_one hGap (sub_le_sub_left hs.2 U))
    exact h.trans ((mul_le_mul_of_nonneg_left hRatio (by positivity)).trans_eq
      (by dsimp only [C]; ring))
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := act) hAct.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg (act 0)).trans (hM 0 (mem_univ _))
  have hTraceBound (p : Torus2 × (ℝ × Torus2)) (hp : p ∈ D) :
      ‖F p‖ ≤ (Fintype.card (Fin (Module.finrank ℝ (OneFormVal 𝔤))) : ℝ) * (M * C ^ 2) := by
    have hs : p.2.1 ∈ Ioc (0 : ℝ) (σ : ℝ) := by
      simpa [window] using hp.2
    calc
      ‖F p‖ ≤ ∑ j : Fin (Module.finrank ℝ (OneFormVal 𝔤)),
          ‖inner ℝ (q p.2.1 p.2.2 U p.1 (e j))
            (act p.1 (q p.2.1 p.2.2 U p.1 (e j)))‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin (Module.finrank ℝ (OneFormVal 𝔤)), M * C ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        have hqe : ‖q p.2.1 p.2.2 U p.1 (e j)‖ ≤ C := by
          calc
            _ ≤ ‖q p.2.1 p.2.2 U p.1‖ * ‖e j‖ := (q p.2.1 p.2.2 U p.1).le_opNorm (e j)
            _ = ‖q p.2.1 p.2.2 U p.1‖ := by rw [e.norm_eq_one j, mul_one]
            _ ≤ C := hqBound p.1 p.2.1 hs p.2.2
        have hAqe : ‖act p.1 (q p.2.1 p.2.2 U p.1 (e j))‖ ≤ M * C := by
          calc
            _ ≤ ‖act p.1‖ * ‖q p.2.1 p.2.2 U p.1 (e j)‖ := (act p.1).le_opNorm _
            _ ≤ M * C := mul_le_mul (hM p.1 (mem_univ _)) hqe (norm_nonneg _) hM0
        calc
          _ ≤ ‖q p.2.1 p.2.2 U p.1 (e j)‖ *
              ‖act p.1 (q p.2.1 p.2.2 U p.1 (e j))‖ := norm_inner_le_norm _ _
          _ ≤ C * (M * C) := mul_le_mul hqe hAqe (norm_nonneg _) hCpos.le
          _ = M * C ^ 2 := by ring
      _ = _ := by simp
  have hwindowCompact : IsCompact (Icc (0 : ℝ) (σ : ℝ) ×ˢ (univ : Set Torus2)) :=
    isCompact_Icc.prod isCompact_univ
  have hwindowSubset : window ⊆ Icc (0 : ℝ) (σ : ℝ) ×ˢ (univ : Set Torus2) := by
    intro z hz
    exact ⟨⟨hz.1.le, hz.2⟩, mem_univ _⟩
  have hwindowFinite : (volume : Measure (ℝ × Torus2)) window ≠ ∞ :=
    ne_top_of_le_ne_top hwindowCompact.measure_ne_top (measure_mono hwindowSubset)
  have hνfinite : ν Set.univ < ∞ := by
    dsimp [ν]
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr hwindowFinite
  let : IsFiniteMeasure ν := ⟨hνfinite⟩
  have hBoundAE : ∀ᵐ p ∂((volume : Measure Torus2).prod ν),
      ‖F p‖ ≤ (Fintype.card (Fin (Module.finrank ℝ (OneFormVal 𝔤))) : ℝ) * (M * C ^ 2) := by
    rw [hμ]
    exact (ae_restrict_mem hD).mono fun p hp => hTraceBound p hp
  have hConst : Integrable (fun _ : Torus2 × (ℝ × Torus2) =>
      (Fintype.card (Fin (Module.finrank ℝ (OneFormVal 𝔤))) : ℝ) * (M * C ^ 2))
      ((volume : Measure Torus2).prod ν) :=
    integrable_const _
  have hFint : Integrable F ((volume : Measure Torus2).prod ν) := by
    refine hConst.mono' ?_ ?_
    · exact hFsm
    · filter_upwards [hBoundAE] with p hp
      have hbound0 :
          0 ≤ (Fintype.card (Fin (Module.finrank ℝ (OneFormVal 𝔤))) : ℝ) * (M * C ^ 2) := by
        positivity
      simpa only [Real.norm_eq_abs, abs_of_nonneg hbound0] using hp
  simpa [ν, window, F, act, e] using hFint

private theorem deterministic_terminalTrace_fubini
    {n : ℕ} {𝔤 V : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {S : YMHSetting n 𝔤 V} {U : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    {σ : ℝ≥0}
    (hF : Integrable
      (fun p : Torus2 × (ℝ × Torus2) =>
        ∑ j : Fin (Module.finrank ℝ (OneFormVal 𝔤)),
          inner ℝ (q p.2.1 p.2.2 U p.1 (stdOrthonormalBasis ℝ (OneFormVal 𝔤) j))
            (Proofs.curvatureHeatAction S.bracket (curvature S (B U) p.1)
              (q p.2.1 p.2.2 U p.1 (stdOrthonormalBasis ℝ (OneFormVal 𝔤) j))))
      ((volume : Measure Torus2).prod
        ((volume : Measure (ℝ × Torus2)).restrict
          (Prod.fst ⁻¹' Ioc (0 : ℝ) (σ : ℝ))))) :
    (∫ x : Torus2, ∫ z in Prod.fst ⁻¹' Ioc (0 : ℝ) (σ : ℝ),
      ∑ j : Fin (Module.finrank ℝ (OneFormVal 𝔤)),
        inner ℝ (q z.1 z.2 U x (stdOrthonormalBasis ℝ (OneFormVal 𝔤) j))
          (Proofs.curvatureHeatAction S.bracket (curvature S (B U) x)
            (q z.1 z.2 U x (stdOrthonormalBasis ℝ (OneFormVal 𝔤) j)))) =
      ∫ s in Ioc (0 : ℝ) (σ : ℝ), ∫ y : Torus2, ∫ x : Torus2,
        ∑ j : Fin (Module.finrank ℝ (OneFormVal 𝔤)),
          inner ℝ (q s y U x (stdOrthonormalBasis ℝ (OneFormVal 𝔤) j))
            (Proofs.curvatureHeatAction S.bracket (curvature S (B U) x)
              (q s y U x (stdOrthonormalBasis ℝ (OneFormVal 𝔤) j))) := by
  let J : Set ℝ := Ioc (0 : ℝ) (σ : ℝ)
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' J
  let e := stdOrthonormalBasis ℝ (OneFormVal 𝔤)
  let act (x : Torus2) := Proofs.curvatureHeatAction S.bracket (curvature S (B U) x)
  let F (p : Torus2 × (ℝ × Torus2)) :=
    ∑ j : Fin (Module.finrank ℝ (OneFormVal 𝔤)),
      inner ℝ (q p.2.1 p.2.2 U p.1 (e j)) (act p.1 (q p.2.1 p.2.2 U p.1 (e j)))
  let ν : Measure (ℝ × Torus2) := (volume : Measure (ℝ × Torus2)).restrict D
  have hD : D = J ×ˢ (Set.univ : Set Torus2) := by
    ext z
    simp [D, J]
  have hν : ν = (volume.restrict J).prod (volume : Measure Torus2) := by
    calc
      ν = (volume.prod volume).restrict D := by
        dsimp [ν]
        rw [Measure.volume_eq_prod]
      _ = (volume.restrict J).prod volume := by
        rw [hD, ← Measure.restrict_prod_eq_prod_univ]
  have hF' : Integrable F ((volume : Measure Torus2).prod ν) := by
    simpa [F, act, e, D] using hF
  have hG : Integrable (fun z : ℝ × Torus2 => ∫ x : Torus2, F (x, z) ∂volume) ν :=
    hF'.integral_prod_right
  have hG' : Integrable (fun z : ℝ × Torus2 => ∫ x : Torus2, F (x, z) ∂volume)
      ((volume.restrict J).prod (volume : Measure Torus2)) := by
    simpa [hν] using hG
  change (∫ x : Torus2, ∫ z : ℝ × Torus2, F (x, z) ∂ν ∂volume) = _
  calc
    _ = ∫ z : ℝ × Torus2, ∫ x : Torus2, F (x, z) ∂volume ∂ν :=
      integral_integral_swap hF'
    _ = ∫ z : ℝ × Torus2, ∫ x : Torus2, F (x, z) ∂volume
        ∂((volume.restrict J).prod (volume : Measure Torus2)) := by rw [hν]
    _ = ∫ s : ℝ, ∫ y : Torus2, ∫ x : Torus2, F (x, (s, y)) ∂volume
        ∂volume ∂(volume.restrict J) := integral_prod _ hG'
    _ = ∫ s in J, ∫ y : Torus2, ∫ x : Torus2, F (x, (s, y)) ∂volume ∂volume := rfl

/-- Integrate over the terminal torus first in the actual terminal curvature trace. -/
theorem integral_terminalCurvatureTrace_swap
    {n : ℕ} {𝔤 V : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S : YMHSetting n 𝔤 V) {U : ℝ} (hU : U ≤ 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 U) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket U B q)
    {σ : ℝ≥0} (hσ : 0 < σ) (hσU : (σ : ℝ) < U) :
    (∫ x : Torus2, ∫ z in Prod.fst ⁻¹' Ioc (0 : ℝ) (σ : ℝ),
      ∑ j : Fin (Module.finrank ℝ (OneFormVal 𝔤)),
        inner ℝ (q z.1 z.2 U x (stdOrthonormalBasis ℝ (OneFormVal 𝔤) j))
          (Proofs.curvatureHeatAction S.bracket (curvature S (B U) x)
            (q z.1 z.2 U x (stdOrthonormalBasis ℝ (OneFormVal 𝔤) j)))) =
      ∫ s in Ioc (0 : ℝ) (σ : ℝ), ∫ y : Torus2, ∫ x : Torus2,
        ∑ j : Fin (Module.finrank ℝ (OneFormVal 𝔤)),
          inner ℝ (q s y U x (stdOrthonormalBasis ℝ (OneFormVal 𝔤) j))
            (Proofs.curvatureHeatAction S.bracket (curvature S (B U) x)
              (q s y U x (stdOrthonormalBasis ℝ (OneFormVal 𝔤) j))) := by
  exact deterministic_terminalTrace_fubini
    (integrable_terminalCurvatureTrace S hU hB hq hσ hσU)

end YangMillsGlobal
