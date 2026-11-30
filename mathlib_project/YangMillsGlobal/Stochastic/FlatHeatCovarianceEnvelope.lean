/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod
public import YangMillsGlobal.Frozen.Setting.Torus2
public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import YangMillsGlobal.Heat.KernelRowBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeKernelRepresentation
import YangMillsGlobal.YMFlow.FlatHeat.Fourier

/-! # The flat heat covariance envelope on the two-torus -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal

/-- The flat heat envelope is jointly integrable in space and lag. This
gives a genuine time integral for almost every torus displacement. -/
theorem integrable_prod_flatHeatEnvelope (b : ℝ) :
    Integrable (fun z : ℝ × Torus2 => torusHeatKernel (2 * z.1) z.2)
      (((volume : Measure ℝ).restrict (Ioc 0 b)).prod (volume : Measure Torus2)) := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 b)
  let μ : Measure Torus2 := volume
  let F := fun z : ℝ × Torus2 => torusHeatKernel (2 * z.1) z.2
  let D : Set (ℝ × Torus2) := Ioc 0 b ×ˢ univ
  have hK : Continuous fun z : Ioi (0 : ℝ) × Torus2 => torusHeatKernel z.1 z.2 :=
    continuous_torusLift_slab contDiffOn_torusHeatKernel_lift.continuousOn
  have hFC : ContinuousOn F D := by
    rw [continuousOn_iff_continuous_domRestrict]
    let p (z : D) : Ioi (0 : ℝ) × Torus2 :=
      (⟨2 * z.1.1, mul_pos (by norm_num) z.2.1.1⟩, z.1.2)
    have hp : Continuous p := by unfold p; fun_prop
    exact hK.comp hp
  have hFm : AEStronglyMeasurable F (ν.prod μ) := by
    change AEStronglyMeasurable F (((volume : Measure ℝ).restrict (Ioc 0 b)).prod volume)
    rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
    exact hFC.aestronglyMeasurable (measurableSet_Ioc.prod MeasurableSet.univ)
  have hwin : ∀ᵐ s ∂ν, s ∈ Ioc (0 : ℝ) b := ae_restrict_mem measurableSet_Ioc
  have hfinite : (volume : Measure ℝ) (Ioc 0 b) < ∞ :=
    (measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
  have : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    simpa only [ν, Measure.restrict_apply_univ] using hfinite
  rw [integrable_prod_iff hFm]
  constructor
  · filter_upwards [hwin] with s hs
    let u : Ioi (0 : ℝ) := ⟨2 * s, mul_pos (by norm_num) hs.1⟩
    have hsC : Continuous (fun x : Torus2 => F (s, x)) := by
      exact hK.comp (continuous_const.prodMk continuous_id :
        Continuous (fun x : Torus2 => (u, x)))
    exact hsC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · refine (integrable_const (1 : ℝ)).congr ?_
    filter_upwards [hwin] with s hs
    have hs' : 0 < 2 * s := mul_pos (by norm_num) hs.1
    change (1 : ℝ) = ∫ z : Torus2, ‖torusHeatKernel (2 * s) z‖ ∂μ
    calc
      _ = ∫ z : Torus2, torusHeatKernel (2 * s) z := (integral_torusHeatKernel hs').symm
      _ = _ := integral_congr_ae
        (Eventually.of_forall fun z => (Real.norm_of_nonneg (torusHeatKernel_pos hs' z).le).symm)

/-- At almost every displacement the flat heat envelope is interval integrable up to lag zero. -/
theorem ae_intervalIntegrable_flatHeatEnvelope {b : ℝ} (hb : 0 ≤ b) :
    ∀ᵐ z ∂(volume : Measure Torus2),
      IntervalIntegrable (fun s => torusHeatKernel (2 * s) z) volume 0 b := by
  filter_upwards [(integrable_prod_flatHeatEnvelope b).prod_left_ae] with z hz
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).2 hz

private theorem inv_add_le_half_rpow_prod {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (s + t)⁻¹ ≤ (1 / 2 : ℝ) * (s ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ))) := by
  have h : 2 * Real.sqrt s * Real.sqrt t ≤ s + t := by
    nlinarith [sq_nonneg (Real.sqrt s - Real.sqrt t), Real.sq_sqrt hs.le, Real.sq_sqrt ht.le]
  calc
    _ ≤ (2 * Real.sqrt s * Real.sqrt t)⁻¹ := inv_anti₀ (by positivity) h
    _ = _ := by
      rw [Real.rpow_neg hs.le, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      field_simp [(Real.sqrt_pos.2 hs).ne', (Real.sqrt_pos.2 ht).ne']

/-- The integral of the inverse sum of two positive lags over the square
of a time window is at most twice its length. -/
theorem integrable_and_integral_inv_add_flatHeatEnvelope {b : ℝ} (hb : 0 ≤ b) :
    let ν := (volume : Measure ℝ).restrict (Ioc 0 b)
    Integrable (fun q : ℝ × ℝ => (q.1 + q.2)⁻¹) (ν.prod ν) ∧
      (∫ q : ℝ × ℝ, (q.1 + q.2)⁻¹ ∂(ν.prod ν)) ≤ 2 * b := by
  intro ν
  let w (t : ℝ) := t ^ (-(1 / 2 : ℝ))
  have hw : Integrable w ν :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).1
      (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num))
  have hmass : (∫ s, w s ∂ν) = 2 * Real.sqrt b := by
    change (∫ s in Ioc (0 : ℝ) b, s ^ (-(1 / 2 : ℝ))) = 2 * Real.sqrt b
    rw [← intervalIntegral.integral_of_le hb]
    rw [integral_rpow (Or.inl (by norm_num : -1 < -(1 / 2 : ℝ)))]
    norm_num [Real.zero_rpow, Real.sqrt_eq_rpow]
    ring
  have hwin : ∀ᵐ q ∂ν.prod ν, q ∈ (Ioc 0 b) ×ˢ (Ioc 0 b) := by
    change ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc 0 b)).prod
      ((volume : Measure ℝ).restrict (Ioc 0 b)), q ∈ (Ioc 0 b) ×ˢ (Ioc 0 b)
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  let g (q : ℝ × ℝ) := (1 / 2 : ℝ) * (w q.1 * w q.2)
  have hg : Integrable g (ν.prod ν) := (hw.mul_prod hw).const_mul _
  have hnonneg : 0 ≤ᵐ[ν.prod ν] fun q : ℝ × ℝ => (q.1 + q.2)⁻¹ := by
    filter_upwards [hwin] with q hq
    exact inv_nonneg.mpr (add_pos hq.1.1 hq.2.1).le
  have hle : (fun q : ℝ × ℝ => (q.1 + q.2)⁻¹) ≤ᵐ[ν.prod ν] g := by
    filter_upwards [hwin] with q hq
    exact inv_add_le_half_rpow_prod hq.1.1 hq.2.1
  have hm : Measurable (fun q : ℝ × ℝ => (q.1 + q.2)⁻¹) :=
    (measurable_fst.add measurable_snd).inv
  have hf : Integrable (fun q : ℝ × ℝ => (q.1 + q.2)⁻¹) (ν.prod ν) :=
    hg.mono_nonneg hm.aestronglyMeasurable hnonneg hle
  refine ⟨hf, (integral_mono_ae hf hg hle).trans_eq ?_⟩
  simp only [g, integral_const_mul, integral_prod_mul, hmass]
  nlinarith [Real.sq_sqrt hb]

/-- The spatial square of the integrated flat heat kernel is controlled by
the time-pair integral of the diagonal semigroup kernel. -/
theorem flatHeatEnvelope_square_identity {b : ℝ} (hb : b ≤ 1 / 2)
    (hInv : Integrable (fun q : ℝ × ℝ => (q.1 + q.2)⁻¹)
      (((volume : Measure ℝ).restrict (Ioc 0 b)).prod (volume.restrict (Ioc 0 b))))
    (hSingle : Integrable (fun q : ℝ × Torus2 => torusHeatKernel (2 * q.1) q.2)
      (((volume : Measure ℝ).restrict (Ioc 0 b)).prod volume)) :
    let ν := (volume : Measure ℝ).restrict (Ioc 0 b)
    let A (z : Torus2) := ∫ s, torusHeatKernel (2 * s) z ∂ν
    MemLp A 2 volume ∧ Integrable (fun q : ℝ × ℝ => torusHeatKernel (2 * (q.1 +
      q.2)) 0) (ν.prod ν) ∧
      (∫ z, A z ^ 2) = ∫ q : ℝ × ℝ, torusHeatKernel (2 * (q.1 + q.2)) 0 ∂(ν.prod ν) := by
  intro ν A
  let μ : Measure Torus2 := volume
  let D : Set (ℝ × ℝ) := Ioc 0 b ×ˢ Ioc 0 b
  let F (u : (ℝ × ℝ) × Torus2) :=
    torusHeatKernel (2 * u.1.1) u.2 * torusHeatKernel (2 * u.1.2) u.2
  have hK : Continuous fun u : Ioi (0 : ℝ) × Torus2 => torusHeatKernel u.1 u.2 :=
    continuous_torusLift_slab contDiffOn_torusHeatKernel_lift.continuousOn
  have hFC : ContinuousOn F (D ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let p (u : ↥(D ×ˢ (univ : Set Torus2))) : Ioi (0 : ℝ) × Torus2 :=
      (⟨2 * u.1.1.1, mul_pos (by norm_num) u.2.1.1.1⟩, u.1.2)
    let q (u : ↥(D ×ˢ (univ : Set Torus2))) : Ioi (0 : ℝ) × Torus2 :=
      (⟨2 * u.1.1.2, mul_pos (by norm_num) u.2.1.2.1⟩, u.1.2)
    have hp : Continuous p := by unfold p; fun_prop
    have hq : Continuous q := by unfold q; fun_prop
    exact (hK.comp hp).mul (hK.comp hq)
  have hDm : MeasurableSet D := measurableSet_Ioc.prod measurableSet_Ioc
  have hFm : AEStronglyMeasurable F ((ν.prod ν).prod μ) := by
    change AEStronglyMeasurable F (((volume.restrict (Ioc (0 : ℝ) b)).prod
      (volume.restrict (Ioc (0 : ℝ) b))).prod μ)
    rw [Measure.prod_restrict, Measure.restrict_prod_eq_prod_univ]
    exact hFC.aestronglyMeasurable (hDm.prod MeasurableSet.univ)
  have hwin : ∀ᵐ q ∂ν.prod ν, q ∈ D := by
    change ∀ᵐ q ∂(volume.restrict (Ioc (0 : ℝ) b)).prod (volume.restrict (Ioc (0 : ℝ) b)), q ∈ D
    rw [Measure.prod_restrict]
    exact ae_restrict_mem hDm
  have hrow {q : ℝ × ℝ} (hq : q ∈ D) :
      (∫ z, F (q, z) ∂μ) = torusHeatKernel (2 * (q.1 + q.2)) 0 := by
    have h₁ : 0 < 2 * q.1 := mul_pos (by norm_num) hq.1.1
    have h₂ : 0 < 2 * q.2 := mul_pos (by norm_num) hq.2.1
    calc
      _ = ∫ z, torusHeatKernel (2 * q.1) z * torusHeatKernel (2 * q.2) (0 - z) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with z
        rw [zero_sub, torusHeatKernel_neg h₂ z]
      _ = _ := by
        simpa only [μ, mul_add] using (integral_torusHeatKernel_mul_sub h₁ h₂ (0 : Torus2))
  have hrowNonneg {q : ℝ × ℝ} (hq : q ∈ D) (z : Torus2) :
      0 ≤ F (q, z) :=
    mul_nonneg (torusHeatKernel_pos (mul_pos (by norm_num) hq.1.1) z).le
      (torusHeatKernel_pos (mul_pos (by norm_num) hq.2.1) z).le
  obtain ⟨C, _, hdiag⟩ := Proofs.exists_torusHeatKernel_two_mul_zero_le_div
  have hInt : Integrable F ((ν.prod ν).prod μ) := by
    refine (integrable_prod_iff hFm).2 ⟨?_, ?_⟩
    · filter_upwards [hwin] with q hq
      let s : Ioi (0 : ℝ) := ⟨2 * q.1, mul_pos (by norm_num) hq.1.1⟩
      let t : Ioi (0 : ℝ) := ⟨2 * q.2, mul_pos (by norm_num) hq.2.1⟩
      have hs := hK.comp (continuous_const.prodMk continuous_id :
        Continuous fun z : Torus2 => (s, z))
      have ht := hK.comp (continuous_const.prodMk continuous_id :
        Continuous fun z : Torus2 => (t, z))
      exact (hs.mul ht).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · change Integrable (fun q : ℝ × ℝ => ∫ z, ‖F (q, z)‖ ∂μ) (ν.prod ν)
      refine (hInv.const_mul C).mono_nonneg hFm.norm.integral_prod_right' ?_ ?_
      · exact Eventually.of_forall fun q => integral_nonneg fun z => norm_nonneg (F (q, z))
      · filter_upwards [hwin] with q hq
        have hRewrite : (∫ z, ‖F (q, z)‖ ∂μ) = ∫ z, F (q, z) ∂μ :=
          integral_congr_ae (Eventually.of_forall fun z => Real.norm_of_nonneg (hrowNonneg hq z))
        rw [hRewrite, hrow hq, ← div_eq_mul_inv]
        exact hdiag (q.1 + q.2) (add_pos hq.1.1 hq.2.1) (by linarith [hq.1.2, hq.2.2])
  have hSquare (z : Torus2) : (∫ q, F (q, z) ∂(ν.prod ν)) = A z ^ 2 := by
    simpa only [F, A, pow_two] using
      (integral_prod_mul (μ := ν) (ν := ν) (fun s : ℝ => torusHeatKernel (2 * s) z)
        (fun t : ℝ => torusHeatKernel (2 * t) z))
  have hSqInt : Integrable (fun z => A z ^ 2) μ :=
    hInt.integral_prod_right.congr (Eventually.of_forall hSquare)
  have hAm : AEStronglyMeasurable A μ := hSingle.integral_prod_right.aestronglyMeasurable
  have hDiagEq : (fun q : ℝ × ℝ => ∫ z, F (q, z) ∂μ) =ᵐ[ν.prod ν]
      fun q => torusHeatKernel (2 * (q.1 + q.2)) 0 := hwin.mono fun _ hq => hrow hq
  refine ⟨(memLp_two_iff_integrable_sq hAm).2 hSqInt, hInt.integral_prod_left.congr hDiagEq, ?_⟩
  calc
    (∫ z, A z ^ 2) = ∫ z, ∫ q, F (q, z) ∂(ν.prod ν) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun z => (hSquare z).symm)
    _ = ∫ u, F u ∂((ν.prod ν).prod μ) := (integral_prod_symm F hInt).symm
    _ = ∫ q, ∫ z, F (q, z) ∂μ ∂(ν.prod ν) := integral_prod F hInt
    _ = _ := integral_congr_ae hDiagEq

/-- Pulling a spatial L² envelope back along the torus difference map
multiplies its squared integral by the unnormalized torus volume. -/
theorem memLp_and_integral_sq_sub_prod_torus {g : Torus2 → ℝ}
    (hg : MemLp g 2 (volume : Measure Torus2)) :
    let μ : Measure Torus2 := volume
    MemLp (fun q : Torus2 × Torus2 => g (q.1 - q.2)) 2 (μ.prod μ) ∧
      (∫ q : Torus2 × Torus2, (g (q.1 - q.2)) ^ 2 ∂(μ.prod μ)) =
        μ.real univ * ∫ z, (g z) ^ 2 ∂μ := by
  intro μ
  let d : Torus2 × Torus2 → Torus2 := fun q => q.1 - q.2
  have hs : MeasurePreserving (fun q : Torus2 × Torus2 => (q.1 - q.2, q.2))
      (μ.prod μ) (μ.prod μ) :=
    measurePreserving_sub_prod μ μ
  have hfst : MeasurePreserving (Prod.fst : Torus2 × Torus2 → Torus2)
      (μ.prod μ) (μ univ • μ) := ⟨measurable_fst, Measure.map_fst_prod⟩
  have hd : MeasurePreserving d (μ.prod μ) (μ univ • μ) := hfst.comp hs
  have hg' : MemLp g 2 (μ univ • μ) := hg.smul_measure (measure_ne_top μ univ)
  refine ⟨hg'.comp_measurePreserving hd, ?_⟩
  have hsq : AEStronglyMeasurable (fun z => (g z) ^ 2) (Measure.map d (μ.prod μ)) := by
    rw [hd.map_eq]
    exact hg'.integrable_sq.aestronglyMeasurable
  calc
    _ = ∫ z, (g z) ^ 2 ∂Measure.map d (μ.prod μ) :=
      (integral_map hd.measurable.aemeasurable hsq).symm
    _ = _ := by
      rw [hd.map_eq, integral_smul_measure]
      rfl

/-- Integrated two-torus heat kernel on a positive lag window. -/
@[expose] noncomputable def flatHeatEnvelope (b : ℝ) (z : Torus2) : ℝ :=
  ∫ s in Ioc 0 b, torusHeatKernel (2 * s) z

/-- The squared spatial integral of the heat envelope grows at most linearly in the lag window. -/
theorem exists_flatHeatEnvelope_sq_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {b : ℝ}, 0 ≤ b → b ≤ 1 / 2 →
      MemLp (flatHeatEnvelope b) 2 (volume : Measure Torus2) ∧
        (∫ z, flatHeatEnvelope b z ^ 2) ≤ C * b := by
  obtain ⟨C, hC, hKernel⟩ := Proofs.exists_torusHeatKernel_two_mul_zero_le_div
  refine ⟨2 * C, by positivity, ?_⟩
  intro b hb hb'
  let ν := (volume : Measure ℝ).restrict (Ioc 0 b)
  obtain ⟨hInv, hInvMass⟩ := integrable_and_integral_inv_add_flatHeatEnvelope hb
  obtain ⟨hLp, hDiag, hEq⟩ :=
    flatHeatEnvelope_square_identity hb' hInv (integrable_prod_flatHeatEnvelope b)
  have hWindow : ∀ᵐ q ∂ν.prod ν, q ∈ (Ioc 0 b) ×ˢ (Ioc 0 b) := by
    change ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc 0 b)).prod
      ((volume : Measure ℝ).restrict (Ioc 0 b)), q ∈ (Ioc 0 b) ×ˢ (Ioc 0 b)
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have hUpper : (fun q : ℝ × ℝ => torusHeatKernel (2 * (q.1 + q.2)) 0) ≤ᵐ[ν.prod ν]
      fun q => C * (q.1 + q.2)⁻¹ := by
    filter_upwards [hWindow] with q hq
    simpa only [div_eq_mul_inv] using
      hKernel (q.1 + q.2) (add_pos hq.1.1 hq.2.1) (by linarith [hq.1.2, hq.2.2])
  refine ⟨hLp, hEq.trans_le ?_⟩
  calc
    _ ≤ ∫ q : ℝ × ℝ, C * (q.1 + q.2)⁻¹ ∂(ν.prod ν) :=
      integral_mono_ae hDiag (hInv.const_mul C) hUpper
    _ = C * ∫ q : ℝ × ℝ, (q.1 + q.2)⁻¹ ∂(ν.prod ν) := integral_const_mul _ _
    _ ≤ C * (2 * b) := mul_le_mul_of_nonneg_left hInvMass hC.le
    _ = 2 * C * b := by ring


/-- The integrated flat heat envelope is square integrable on every finite lag window. -/
theorem memLp_flatHeatEnvelope {b : ℝ} (hb : 0 ≤ b) :
    MemLp (flatHeatEnvelope b) 2 (volume : Measure Torus2) := by
  rcases le_or_gt b (1 / 2) with h | h
  · obtain ⟨C, _, hC⟩ := exists_flatHeatEnvelope_sq_bound
    exact (hC hb h).1
  have hK : Continuous fun z : Ioi (0 : ℝ) × Torus2 => torusHeatKernel z.1 z.2 :=
    continuous_torusLift_slab contDiffOn_torusHeatKernel_lift.continuousOn
  have hFC : ContinuousOn (fun p : ℝ × Torus2 => torusHeatKernel (2 * p.1) p.2)
      (Ioi (0 : ℝ) ×ˢ (univ : Set Torus2)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let p (z : ↥(Ioi (0 : ℝ) ×ˢ (univ : Set Torus2))) : Ioi (0 : ℝ) × Torus2 :=
      (⟨2 * z.1.1, mul_pos (by norm_num) z.2.1⟩, z.1.2)
    have hp : Continuous p := by unfold p; fun_prop
    exact hK.comp hp
  have hsub : Icc (1 / 2 : ℝ) b ×ˢ (univ : Set Torus2) ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set Torus2) :=
    prod_mono (fun s hs => lt_of_lt_of_le (by norm_num) hs.1) subset_rfl
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc.prod isCompact_univ :
        IsCompact (Icc (1 / 2 : ℝ) b ×ˢ (univ : Set Torus2))).exists_bound_of_continuousOn
      (hFC.mono hsub)
  have hfin : (volume : Measure ℝ) (Ioc (1 / 2 : ℝ) b) < ∞ :=
    (measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
  have htail (z : Torus2) :
      ‖∫ s in Ioc (1 / 2 : ℝ) b, torusHeatKernel (2 * s) z‖ ≤
        M * (volume : Measure ℝ).real (Ioc (1 / 2 : ℝ) b) :=
    norm_setIntegral_le_of_norm_le_const hfin fun s hs =>
      hM (s, z) ⟨Ioc_subset_Icc_self hs, mem_univ _⟩
  have hsplit : ∀ᵐ z ∂(volume : Measure Torus2),
      flatHeatEnvelope b z = flatHeatEnvelope (1 / 2) z +
        ∫ s in Ioc (1 / 2 : ℝ) b, torusHeatKernel (2 * s) z := by
    filter_upwards [ae_intervalIntegrable_flatHeatEnvelope hb,
      ae_intervalIntegrable_flatHeatEnvelope (b := (1 / 2 : ℝ)) (by norm_num)] with z h1 h2
    have h3 : IntervalIntegrable (fun s => torusHeatKernel (2 * s) z) volume (1 / 2) b :=
      h1.mono_set (by
        rw [uIcc_of_le hb, uIcc_of_le h.le]
        exact Icc_subset_Icc (by norm_num) le_rfl)
    rw [flatHeatEnvelope, flatHeatEnvelope,
      ← intervalIntegral.integral_of_le hb,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← intervalIntegral.integral_of_le h.le]
    exact (intervalIntegral.integral_add_adjacent_intervals h2 h3).symm
  have hAm : AEStronglyMeasurable (flatHeatEnvelope b) (volume : Measure Torus2) :=
    (integrable_prod_flatHeatEnvelope b).integral_prod_right.aestronglyMeasurable
  obtain ⟨C, _, hC⟩ := exists_flatHeatEnvelope_sq_bound
  have hLp := (hC (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl).1
  refine MemLp.mono'
    (hLp.norm.add (memLp_const (M * (volume : Measure ℝ).real (Ioc (1 / 2 : ℝ) b)))) hAm ?_
  filter_upwards [hsplit] with z hz
  rw [hz]
  exact (norm_add_le _ _).trans (add_le_add (le_refl _) (htail z))

/-- For almost every displacement, the flat heat envelope is monotone in the lag
window up to a fixed horizon `t₁`; the exceptional set does not depend on the window. -/
theorem ae_flatHeatEnvelope_le_of_le {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    ∀ᵐ z ∂(volume : Measure Torus2), ∀ b, b ≤ t₁ →
      flatHeatEnvelope b z ≤ flatHeatEnvelope t₁ z := by
  filter_upwards [ae_intervalIntegrable_flatHeatEnvelope ht₁] with z hz
  intro b hb
  have hI : IntegrableOn (fun s => torusHeatKernel (2 * s) z) (Ioc 0 t₁) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁).1 hz
  unfold flatHeatEnvelope
  exact setIntegral_mono_set hI
    ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun s hs =>
      (torusHeatKernel_pos (mul_pos (by norm_num) hs.1) z).le))
    (Filter.Eventually.of_forall (Ioc_subset_Ioc_right hb))

/-- The horizon envelope `c · flatHeatEnvelope t₁ (x - x')` is square integrable on pairs. -/
theorem integrable_sq_const_mul_flatHeatEnvelope_sub {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (c : ℝ) :
    Integrable (fun p : Torus2 × Torus2 => (c * flatHeatEnvelope t₁ (p.1 - p.2)) ^ 2)
      ((volume : Measure Torus2).prod (volume : Measure Torus2)) :=
  ((memLp_and_integral_sq_sub_prod_torus (memLp_flatHeatEnvelope ht₁)).1.const_mul c).integrable_sq

end YangMillsGlobal
