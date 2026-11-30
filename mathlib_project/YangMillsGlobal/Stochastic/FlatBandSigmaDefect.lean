/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.TransportedFlatBandCovariance
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass

import YangMillsGlobal.Stochastic.FlatBandSpatialCutoff

import YangMillsGlobal.Heat.PositiveTimeEvolution
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scalar same-noise covariance and its spatial-cutoff defect -/

public section

open Filter MeasureTheory Set

namespace YangMillsGlobal

/-! ## Measurability of the ray displacement -/

/-- The centred ray displacement is the fundamental-cell representative of the torus difference. -/
theorem flatBandRayDisplacement_eq_centredCellLift_zero (y x : Torus2) :
    flatBandRayDisplacement y x = centredCellLift 0 (x - y) := by
  let z := centredCellLift 0 y
  have hproj : torusProj (centredCellLift z x - z) = x - y := by
    funext i
    have hx := congrFun (torusProj_centredCellLift z x) i
    have hy := congrFun (torusProj_centredCellLift 0 y) i
    change ((centredCellLift z x i : ℝ) : AddCircle (2 * Real.pi)) = x i at hx
    change ((z i : ℝ) : AddCircle (2 * Real.pi)) = y i at hy
    change ((centredCellLift z x i - z i : ℝ) : AddCircle (2 * Real.pi)) = x i - y i
    rw [AddCircle.coe_sub, hx, hy]
  have hcell (i : Fin 2) : (centredCellLift z x - z) i ∈
        Ico ((0 : Fin 2 → ℝ) i - Real.pi) ((0 : Fin 2 → ℝ) i + Real.pi) := by
    have h := (AddCircle.equivIco (2 * Real.pi) (z i - Real.pi) (x i)).property
    change z i - Real.pi ≤ centredCellLift z x i ∧
      centredCellLift z x i < z i - Real.pi + 2 * Real.pi at h
    simp only [Pi.sub_apply, Pi.zero_apply, zero_sub, zero_add, mem_Ico]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  change centredCellLift z x - z = _
  have h := centredCellLift_torusProj (y := 0) hcell
  rw [hproj] at h
  exact h.symm

theorem measurable_flatBandRayDisplacement (x : Torus2) :
    Measurable fun y : Torus2 => flatBandRayDisplacement y x := by
  simp only [flatBandRayDisplacement_eq_centredCellLift_zero]
  refine measurable_pi_iff.mpr fun i => ?_
  have h : Measurable (fun θ : AddCircle (2 * Real.pi) =>
      (AddCircle.equivIco (2 * Real.pi) (0 - Real.pi) θ : ℝ)) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) (0 -
      Real.pi)).measurable
  have hcoord : Measurable (fun y : Torus2 => y i) := measurable_pi_apply i
  have hconst : Measurable (fun _ : Torus2 => x i) := measurable_const
  have harg : Measurable (fun y : Torus2 => x i - y i) := hconst.sub hcoord
  simpa only [Function.comp_def, centredCellLift, Pi.zero_apply, Pi.sub_apply] using h.comp harg

theorem norm_flatBandRayDisplacement (y x : Torus2) :
    ‖flatBandRayDisplacement y x‖ = ‖x - y‖ := by
  have h := norm_centredCellLift_sub (centredCellLift 0 y) x
  rw [torusProj_centredCellLift] at h
  exact h

/-! ## The lag window and a generic integrability lemma -/

/-- Internal: the lag factor `ρ_ε² χ(M²d) χ(N²d)`. -/
@[expose] noncomputable def flatBandLagWindow (ρ χ : ℝ → ℝ) (ε M N d : ℝ) : ℝ :=
  rhoEps ρ ε d ^ 2 * χ (M ^ 2 * d) * χ (N ^ 2 * d)

private theorem volume_restrict_preimage_fst_Ioc (t : ℝ) :
    (volume : Measure (ℝ × Torus2)).restrict (Prod.fst ⁻¹' Ioc (0 : ℝ) t) =
      ((volume : Measure ℝ).restrict (Ioc 0 t)).prod (volume : Measure Torus2) := by
  rw [Measure.volume_eq_prod, ← Set.prod_univ, Measure.restrict_prod_eq_prod_univ]

private theorem integrable_lagWindow_mul_torusHeatKernel_sq
    {W : ℝ → ℝ} {Φ : Torus2 → ℝ} {δ B C t : ℝ} (x : Torus2)
    (hW : Measurable W) (hδ : 0 < δ) (hW₀ : ∀ d, d < δ → W d = 0)
    (hB₀ : 0 ≤ B) (hWB : ∀ d ∈ Icc δ t, |W d| ≤ B)
    (hΦ : Measurable Φ) (hC₀ : 0 ≤ C) (hΦC : ∀ y, |Φ y| ≤ C) :
    Integrable (fun q : ℝ × Torus2 =>
        W (t - q.1) * Φ q.2 * torusHeatKernel (t - q.1) (x - q.2) ^ 2)
      (((volume : Measure ℝ).restrict (Ioc 0 t)).prod (volume : Measure Torus2)) := by
  set ν : Measure ℝ := (volume : Measure ℝ).restrict (Ioc 0 t) with hν
  have hfinite : (volume : Measure ℝ) (Ioc 0 t) < ⊤ :=
    (measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
  have : IsFiniteMeasure ν := ⟨by simpa only [ν, Measure.restrict_apply_univ] using hfinite⟩
  obtain ⟨Mp, -, hMp⟩ := exists_bound_torusLift_slab (f := torusHeatKernel) (a := δ) (b := t)
    (contDiffOn_torusHeatKernel_lift.continuousOn.mono
      (prod_mono (fun d hd => mem_Ioi.mpr (lt_of_lt_of_le hδ hd.1)) Subset.rfl))
  have hK : Continuous fun z : Ioi (0 : ℝ) × Torus2 => torusHeatKernel z.1 z.2 :=
    continuous_torusLift_slab contDiffOn_torusHeatKernel_lift.continuousOn
  -- clamp the lag so the kernel factor is continuous on all of `ℝ × Torus2`
  have hcont : Continuous fun q : ℝ × Torus2 =>
      torusHeatKernel (max (t - q.1) δ) (x - q.2) := by
    have hm : Continuous fun q : ℝ × Torus2 =>
        ((⟨max (t - q.1) δ, lt_max_of_lt_right hδ⟩ : Ioi (0 : ℝ)), x - q.2) :=
      Continuous.prodMk
        (Continuous.subtype_mk ((continuous_const.sub continuous_fst).max continuous_const) _)
        (continuous_const.sub continuous_snd)
    exact hK.comp hm
  have hEq : ∀ q : ℝ × Torus2,
      W (t - q.1) * Φ q.2 * torusHeatKernel (max (t - q.1) δ) (x - q.2) ^ 2 =
      W (t - q.1) * Φ q.2 * torusHeatKernel (t - q.1) (x - q.2) ^ 2 := by
    intro q
    by_cases h : t - q.1 < δ
    · rw [hW₀ _ h]; simp
    · rw [max_eq_left (not_lt.mp h)]
  have hmeas : AEStronglyMeasurable
      (fun q : ℝ × Torus2 =>
        W (t - q.1) * Φ q.2 * torusHeatKernel (t - q.1) (x - q.2) ^ 2) (ν.prod volume) := by
    have h : Measurable fun q : ℝ × Torus2 =>
        W (t - q.1) * Φ q.2 * torusHeatKernel (max (t - q.1) δ) (x - q.2) ^ 2 :=
      ((hW.comp (measurable_const.sub measurable_fst)).mul (hΦ.comp measurable_snd)).mul
        (hcont.measurable.pow_const 2)
    exact h.aestronglyMeasurable.congr (Eventually.of_forall hEq)
  have hae : ∀ᵐ q ∂(ν.prod (volume : Measure Torus2)), q.1 ∈ Ioc (0 : ℝ) t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  refine (integrable_const (B * C * Mp ^ 2)).mono' hmeas ?_
  filter_upwards [hae] with q hq
  by_cases h : t - q.1 < δ
  · rw [hW₀ _ h]
    simp only [zero_mul, norm_zero]
    exact mul_nonneg (mul_nonneg hB₀ hC₀) (sq_nonneg _)
  · have hd : t - q.1 ∈ Icc δ t := ⟨not_lt.mp h, by linarith [hq.1]⟩
    have hp : |torusHeatKernel (t - q.1) (x - q.2)| ≤ Mp := by
      simpa only [Real.norm_eq_abs] using hMp _ hd (x - q.2)
    have hp2 : torusHeatKernel (t - q.1) (x - q.2) ^ 2 ≤ Mp ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp 2
    simp only [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (sq_nonneg (torusHeatKernel (t - q.1) (x - q.2)))]
    exact mul_le_mul (mul_le_mul (hWB _ hd) (hΦC _) (abs_nonneg _) hB₀) hp2
      (sq_nonneg _) (mul_nonneg hB₀ hC₀)

/-! ## Flat-band specialisation -/

private theorem continuous_rhoEps {ρ : ℝ → ℝ} (hρ : Continuous ρ) (ε : ℝ) :
    Continuous (rhoEps ρ ε) :=
  hρ.comp (continuous_const.mul continuous_id)

private theorem exists_nonneg_abs_le_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ d ∈ Icc a b, |f d| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hf.continuousOn
  exact ⟨max B 0, le_max_right _ _, fun d hd => by
    simpa only [Real.norm_eq_abs] using (hB d hd).trans (le_max_left _ _)⟩

/-- The `χ(N² d)` factor vanishes below a positive lag. -/
theorem exists_pos_forall_lt_chi_eq_zero {χ : ℝ → ℝ}
    (hχs : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16) (N : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d, d < δ → χ (N ^ 2 * d) = 0 := by
  by_cases hN : N = 0
  · refine ⟨1, one_pos, fun d _ => ?_⟩
    refine Function.notMem_support.mp fun h => ?_
    have := (hχs h).1
    simp [hN] at this
    linarith
  · have hN2 : 0 < N ^ 2 := by positivity
    refine ⟨1 / (16 * N ^ 2), by positivity, fun d hd => ?_⟩
    refine Function.notMem_support.mp fun h => ?_
    have h1 : 1 / 16 ≤ N ^ 2 * d := (hχs h).1
    have h2 : N ^ 2 * d < N ^ 2 * (1 / (16 * N ^ 2)) := mul_lt_mul_of_pos_left hd hN2
    have h3 : N ^ 2 * (1 / (16 * N ^ 2)) = 1 / 16 := by field_simp
    linarith

/-- Genuine integrability for the actual Bochner integrand with a bounded measurable weight. -/
theorem integrable_flatBandLagWindow_mul {ρ χ : ℝ → ℝ} (hρ : Continuous ρ)
    (hχ : Continuous χ) (hχs : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε M N t : ℝ) (x : Torus2) {Φ : Torus2 → ℝ} (hΦ : Measurable Φ) {C : ℝ}
    (hC₀ : 0 ≤ C) (hΦC : ∀ y, |Φ y| ≤ C) :
    Integrable (fun z : ℝ × Torus2 =>
        flatBandLagWindow ρ χ ε M N (t - z.1) * Φ z.2 *
          torusHeatKernel (t - z.1) (x - z.2) ^ 2)
      ((volume : Measure (ℝ × Torus2)).restrict (Prod.fst ⁻¹' Ioc (0 : ℝ) t)) := by
  rw [volume_restrict_preimage_fst_Ioc]
  obtain ⟨δ, hδ, hδ0⟩ := exists_pos_forall_lt_chi_eq_zero hχs N
  have hWc : Continuous (flatBandLagWindow ρ χ ε M N) := by
    have h : Continuous fun d : ℝ => χ (M ^ 2 * d) := hχ.comp (continuous_const.mul continuous_id)
    have h' : Continuous fun d : ℝ => χ (N ^ 2 * d) := hχ.comp (continuous_const.mul continuous_id)
    exact (((continuous_rhoEps hρ ε).pow 2).mul h).mul h'
  obtain ⟨B, hB₀, hB⟩ := exists_nonneg_abs_le_of_continuous hWc δ t
  exact integrable_lagWindow_mul_torusHeatKernel_sq x hWc.measurable hδ
    (fun d hd => by unfold flatBandLagWindow; rw [hδ0 d hd, mul_zero]) hB₀ hB hΦ hC₀ hΦC

/-! ## Fubini -/

private theorem integral_fst_preimage_Ioc_eq_intervalIntegral {F : ℝ × Torus2 → ℝ} {t : ℝ}
    (ht : 0 ≤ t)
    (hF : Integrable F ((volume : Measure (ℝ × Torus2)).restrict (Prod.fst ⁻¹' Ioc (0 : ℝ) t))) :
    (∫ z in Prod.fst ⁻¹' Ioc (0 : ℝ) t, F z) = ∫ s in (0 : ℝ)..t, ∫ y, F (s, y) := by
  rw [volume_restrict_preimage_fst_Ioc] at hF ⊢
  rw [integral_prod F hF, intervalIntegral.integral_of_le ht]

/-! ## Disjoint lag supports -/

private theorem flatBandLagWindow_eq_zero_of_disjoint {ρ χ : ℝ → ℝ}
    (hχs : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16) {ε M N : ℝ}
    (hdisj : ∀ d, M ^ 2 * d ∈ Icc (1 / 16 : ℝ) 16 → N ^ 2 * d ∉ Icc (1 / 16 : ℝ) 16)
    (d : ℝ) : flatBandLagWindow ρ χ ε M N d = 0 := by
  unfold flatBandLagWindow
  by_cases h : M ^ 2 * d ∈ Icc (1 / 16 : ℝ) 16
  · rw [Function.notMem_support.mp fun hs => hdisj d h (hχs hs), mul_zero]
  · rw [Function.notMem_support.mp fun hs => h (hχs hs)]; ring

/-- Internal comparison: lags are disjoint once `256 M² < N²`. The constant `256` is not
a source choice; any sufficient separation works. -/
private theorem lagSupports_disjoint_of_lt {M N : ℝ} (h : 256 * M ^ 2 < N ^ 2) (d : ℝ)
    (hM : M ^ 2 * d ∈ Icc (1 / 16 : ℝ) 16) : N ^ 2 * d ∉ Icc (1 / 16 : ℝ) 16 := by
  intro hN
  have hd : 0 < d := by
    by_contra hd
    nlinarith [mul_nonneg (sq_nonneg M) (not_lt.mp hd |> neg_nonneg.mpr), hM.1]
  nlinarith [mul_pos (sub_pos.mpr h) hd, hM.1, hN.2]

private theorem integral_flatBand_eq_zero_of_disjoint {ρ χ : ℝ → ℝ}
    (hχs : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16) {ε M N : ℝ}
    (hdisj : ∀ d, M ^ 2 * d ∈ Icc (1 / 16 : ℝ) 16 → N ^ 2 * d ∉ Icc (1 / 16 : ℝ) 16)
    (t : ℝ) (x : Torus2) (Φ : Torus2 → ℝ) :
    (∫ z in Prod.fst ⁻¹' Ioc (0 : ℝ) t,
        flatBandLagWindow ρ χ ε M N (t - z.1) * Φ z.2 *
          torusHeatKernel (t - z.1) (x - z.2) ^ 2) = 0 := by
  simp [flatBandLagWindow_eq_zero_of_disjoint (ρ := ρ) hχs hdisj]

/-! ## The defect -/

private theorem exists_abs_integral_flatBandSigma_sub_le {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ χ : ℝ → ℝ} {ψ : (Fin 2 → ℝ) → ℝ} {ε M N t : ℝ},
      Continuous ρ → (∀ u, 0 ≤ u → ρ u ∈ Icc (0 : ℝ) 1) →
      Continuous χ → (∀ u, 0 ≤ u → χ u ∈ Icc (0 : ℝ) 1) →
      Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      Continuous ψ → (∀ v, ψ v ∈ Icc (0 : ℝ) 1) → (∀ v, ‖v‖ < c → ψ v = 1) →
      1 ≤ N → 0 ≤ t → t ≤ 1 → ∀ x : Torus2,
        |(∫ z in Prod.fst ⁻¹' Ioc (0 : ℝ) t,
            flatBandLagWindow ρ χ ε M N (t - z.1) * torusHeatKernel (t - z.1) (x - z.2) ^ 2) -
          (∫ z in Prod.fst ⁻¹' Ioc (0 : ℝ) t,
            flatBandLagWindow ρ χ ε M N (t - z.1) *
              ψ (flatBandRayDisplacement z.2 x) ^ 2 *
              torusHeatKernel (t - z.1) (x - z.2) ^ 2)| ≤ C / N ^ 10 := by
  obtain ⟨C, hC, hdef⟩ := Proofs.exists_abs_integral_flatBand_spatialCutoff_defect_le hc
  refine ⟨C, hC, ?_⟩
  intro ρ χ ψ ε M N t hρ hρ01 hχ hχ01 hχs hψ hψ01 hψp hN ht0 ht1 x
  have hΨm : Measurable fun y : Torus2 => ψ (flatBandRayDisplacement y x) ^ 2 :=
    (hψ.measurable.comp (measurable_flatBandRayDisplacement x)).pow_const 2
  have hΨ01 : ∀ y : Torus2, ψ (flatBandRayDisplacement y x) ^ 2 ∈ Icc (0 : ℝ) 1 := fun y =>
    ⟨sq_nonneg _, pow_le_one₀ (hψ01 _).1 (hψ01 _).2⟩
  have h₁ := integrable_flatBandLagWindow_mul hρ hχ hχs ε M N t x
    (Φ := fun _ => (1 : ℝ)) measurable_const zero_le_one (fun _ => by simp)
  simp only [mul_one] at h₁
  have h₂ := integrable_flatBandLagWindow_mul hρ hχ hχs ε M N t x
    (Φ := fun y => ψ (flatBandRayDisplacement y x) ^ 2) hΨm zero_le_one
    (fun y => by rw [abs_of_nonneg (hΨ01 y).1]; exact (hΨ01 y).2)
  have hε : 0 ≤ ε ^ (-2 : ℤ) := by
    rw [zpow_neg]; exact inv_nonneg.mpr (by positivity)
  have hw : ∀ d, 0 < d → flatBandLagWindow ρ χ ε M N d ∈ Icc (0 : ℝ) 1 := by
    intro d hd
    have h0 : rhoEps ρ ε d ∈ Icc (0 : ℝ) 1 := hρ01 _ (mul_nonneg hε hd.le)
    have hM := hχ01 _ (mul_nonneg (sq_nonneg M) hd.le)
    have hN' := hχ01 _ (mul_nonneg (sq_nonneg N) hd.le)
    have hρM : rhoEps ρ ε d ^ 2 * χ (M ^ 2 * d) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_right (pow_le_one₀ h0.1 h0.2) hM.1).trans ?_
      simpa only [one_mul] using hM.2
    refine ⟨mul_nonneg (mul_nonneg (sq_nonneg _) hM.1) hN'.1,
      (mul_le_mul_of_nonneg_right hρM hN'.1).trans ?_⟩
    simpa only [one_mul] using hN'.2
  have hSupp : ∀ d, 16 < N ^ 2 * d → flatBandLagWindow ρ χ ε M N d = 0 := by
    intro d hd
    unfold flatBandLagWindow
    rw [Function.notMem_support.mp fun h => absurd (hχs h).2 (not_le.mpr hd), mul_zero]
  have hPlat : ∀ y : Torus2, ‖x - y‖ < c → ψ (flatBandRayDisplacement y x) = 1 := fun y hy =>
    hψp _ (by rw [norm_flatBandRayDisplacement]; exact hy)
  have hmain := hdef hN ht0 ht1 x (flatBandLagWindow ρ χ ε M N)
    (fun y => ψ (flatBandRayDisplacement y x)) hw hSupp
    (fun y => ⟨(hψ01 _).1, (hψ01 _).2⟩) hPlat
  have hInt : Integrable (fun z : ℝ × Torus2 =>
      flatBandLagWindow ρ χ ε M N (t - z.1) * torusHeatKernel (t - z.1) (x - z.2) ^ 2 -
        flatBandLagWindow ρ χ ε M N (t - z.1) * ψ (flatBandRayDisplacement z.2 x) ^ 2 *
          torusHeatKernel (t - z.1) (x - z.2) ^ 2)
      ((volume : Measure (ℝ × Torus2)).restrict (Prod.fst ⁻¹' Ioc (0 : ℝ) t)) := by
    convert h₁.sub h₂ using 1
  rw [← integral_sub h₁ h₂, integral_fst_preimage_Ioc_eq_intervalIntegral ht0 hInt]
  refine le_of_eq_of_le ?_ hmain
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  try dsimp only
  ring

/-- The uncut scalar flat-band variance at L11059. -/
@[expose] noncomputable def flatBandSigmaSq
    (ρ χ : ℝ → ℝ) (ε M N t : ℝ) (x : Torus2) : ℝ :=
  ∫ z in Prod.fst ⁻¹' Ioc (0 : ℝ) t,
    flatBandLagWindow ρ χ ε M N (t - z.1) * torusHeatKernel (t - z.1) (x - z.2) ^ 2

/-- The uncut variance is independent of the spatial point. -/
theorem flatBandSigmaSq_eq_at_zero {ρ χ : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) (hχ : χ ∈ dyadicCutoffClass)
    (ε M N : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : Torus2) :
    flatBandSigmaSq ρ χ ε M N t x = flatBandSigmaSq ρ χ ε M N t 0 := by
  have hSigma (x : Torus2) : flatBandSigmaSq ρ χ ε M N t x =
      ∫ s in (0 : ℝ)..t, ∫ y,
        flatBandLagWindow ρ χ ε M N (t - s) * torusHeatKernel (t - s) (x - y) ^ 2 := by
    have hI := integrable_flatBandLagWindow_mul hρ.1.continuous hχ.1.continuous hχ.2.2.1
      ε M N t x (Φ := fun _ => (1 : ℝ)) measurable_const zero_le_one (fun _ => by simp)
    unfold flatBandSigmaSq
    exact integral_fst_preimage_Ioc_eq_intervalIntegral ht (by simpa only [mul_one] using hI)
  rw [hSigma x, hSigma 0]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [integral_const_mul, integral_const_mul]
  congr 1
  let f (z : Torus2) := torusHeatKernel (t - s) (-z) ^ 2
  simpa only [f, neg_sub, zero_sub] using (integral_sub_right_eq_self f x)

/-- The numerical overlap window forced by the two cutoff supports. -/
@[expose] def FlatBandOverlap (M N : ℝ) : Prop :=
  N / 16 ≤ M ∧ M ≤ 16 * N

private theorem flatBandLagSupports_disjoint_of_not_overlap {M N : ℝ}
    (hM : 0 ≤ M) (hN : 0 ≤ N) (h : ¬ FlatBandOverlap M N) (d : ℝ)
    (hMd : M ^ 2 * d ∈ Icc (1 / 16 : ℝ) 16) :
    N ^ 2 * d ∉ Icc (1 / 16 : ℝ) 16 := by
  by_cases h₁ : N / 16 ≤ M
  · have h₂ : 16 * N < M := lt_of_not_ge fun hi => h ⟨h₁, hi⟩
    have hsq := pow_lt_pow_left₀ h₂ (mul_nonneg (by norm_num) hN) (n := 2) (by decide)
    have hsep : 256 * N ^ 2 < M ^ 2 := by nlinarith only [hsq]
    exact fun hNd => (lagSupports_disjoint_of_lt hsep d hNd) hMd
  · have h₂ : 16 * M < N := by
      simpa only [mul_comm M] using (lt_div_iff₀ (by norm_num : 0 < (16 : ℝ))).mp (lt_of_not_ge h₁)
    have hsq := pow_lt_pow_left₀ h₂ (mul_nonneg (by norm_num) hM) (n := 2) (by decide)
    have hsep : 256 * M ^ 2 < N ^ 2 := by nlinarith only [hsq]
    exact lagSupports_disjoint_of_lt hsep d hMd

open Classical in
/-- The scalar transported-flat cutoff defect is small, and vanishes on disjoint lag bands. -/
theorem exists_abs_flatBand_cutoff_sub_sigmaSq_le {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ χ : ℝ → ℝ} {ψ : (Fin 2 → ℝ) → ℝ} {ε M N t : ℝ},
      ρ ∈ mollifierClass → χ ∈ dyadicCutoffClass →
      Continuous ψ → (∀ z, ψ z ∈ Icc (0 : ℝ) 1) → (∀ z, ‖z‖ < c → ψ z = 1) →
      1 ≤ M → 1 ≤ N → 0 ≤ t → t ≤ 1 → ∀ x : Torus2,
        |(∫ z in Prod.fst ⁻¹' Ioc (0 : ℝ) t,
            flatBandLagWindow ρ χ ε M N (t - z.1) *
              ψ (flatBandRayDisplacement z.2 x) ^ 2 *
              torusHeatKernel (t - z.1) (x - z.2) ^ 2) -
          flatBandSigmaSq ρ χ ε M N t x| ≤
          if FlatBandOverlap M N then C / N ^ 10 else 0 := by
  obtain ⟨C, hC, hdef⟩ := exists_abs_integral_flatBandSigma_sub_le hc
  refine ⟨C, hC, ?_⟩
  intro ρ χ ψ ε M N t hρ hχ hψ hψ01 hψp hM hN ht₀ ht₁ x
  have hρ01 : ∀ u, 0 ≤ u → ρ u ∈ Icc (0 : ℝ) 1 := fun u hu => hρ.2.1 u hu
  have hχs : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 := hχ.2.2.1
  by_cases hMN : FlatBandOverlap M N
  · rw [ite_eq_left hMN, flatBandSigmaSq, abs_sub_comm]
    exact hdef hρ.1.continuous hρ01 hχ.1.continuous hχ.2.1 hχs hψ hψ01 hψp hN ht₀ ht₁ x
  · have hdisj := flatBandLagSupports_disjoint_of_not_overlap
      (zero_le_one.trans hM) (zero_le_one.trans hN) hMN
    have hσ : flatBandSigmaSq ρ χ ε M N t x = 0 := by
      simpa only [flatBandSigmaSq, mul_one] using
        (integral_flatBand_eq_zero_of_disjoint (ρ := ρ) (ε := ε)
          hχs hdisj t x (fun _ => 1))
    have hcut := integral_flatBand_eq_zero_of_disjoint (ρ := ρ) (ε := ε) hχs hdisj t x
      (fun y => ψ (flatBandRayDisplacement y x) ^ 2)
    rw [ite_eq_right hMN, hσ, hcut, sub_self, abs_zero]

section Wiener

open ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

variable {𝔤 Y : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Ω → ℝ → TestDual Y}
  [IsProbabilityMeasure P]

open Classical in
/-- The tested same-noise covariance differs from the uncut variance by the scalar
spatial-cutoff defect, multiplied by the test inner product. -/
theorem IsCylindricalWiener.exists_abs_transportedFlatBand_covariance_sub_sigmaSq_le
    (hW : IsCylindricalWiener 𝓕 P W)
    (act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ)) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ χ : ℝ → ℝ} {ψ : (Fin 2 → ℝ) → ℝ} {ε M N t : ℝ},
      ρ ∈ mollifierClass → χ ∈ dyadicCutoffClass →
      Continuous ψ → (∀ z, ψ z ∈ Icc (0 : ℝ) 1) → (∀ z, ‖z‖ < c → ψ z = 1) →
      1 ≤ M → 1 ≤ N → 0 ≤ t → t ≤ 1 →
      ∀ (x : Torus2) (F G : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y) (u v : Y),
        (∀ i, (F i : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (transportedFlatBandKernel act hSkew hB ρ χ ψ ε M t x) i 0 t) →
        (∀ i, (G i : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (transportedFlatBandKernel act hSkew hB ρ χ ψ ε N t x) i 0 t) →
        |(∫ ω, inner ℝ u (hW.cylindricalVectorIntegral F ω) *
          inner ℝ v (hW.cylindricalVectorIntegral G ω) ∂P) -
          flatBandSigmaSq ρ χ ε M N t x * inner ℝ u v| ≤
          (if FlatBandOverlap M N then C / N ^ 10 else 0) * |inner ℝ u v| := by
  obtain ⟨C, hC, hdef⟩ := exists_abs_flatBand_cutoff_sub_sigmaSq_le hc
  refine ⟨C, hC, ?_⟩
  intro ρ χ ψ ε M N t hρ hχ hψ hψ01 hψp hM hN ht₀ ht₁ x F G u v hF hG
  rw [hW.integral_mul_inner_transportedFlatBand act hSkew hB ρ χ ψ ε M N t x F G u v hF hG,
    ← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (hdef hρ hχ hψ hψ01 hψp hM hN ht₀ ht₁ x) (abs_nonneg _)

end Wiener

end YangMillsGlobal

end
