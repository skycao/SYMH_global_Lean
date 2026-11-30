/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsClassicalSolOn
public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.Section5.WeightedDerivativeMixedNorm
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Lattice
import YangMillsGlobal.Frozen.Heat.ScalarKernelTerminalGaussian
import YangMillsGlobal.Heat.CovariantLpContraction
import YangMillsGlobal.Heat.CovariantSchauder
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.IteratedCovariantKernelComparison
import YangMillsGlobal.Heat.ParametrixGaussianConvolution
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.SourceDerivativeTimeWeight
import YangMillsGlobal.LocalTheory.CurvaturePointwise
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import YangMillsGlobal.YMFlow.RoughBackgroundSmoothHeatComparison
import YangMillsGlobal.YMFlow.TorusCalculus

/-!
# Weighted spatial `L^p` estimates for the curvature-free heat comparison

Time integration of the lower-order and source-divergence forcings and smoothing
from the positive midpoint, for TeX L6343–6355 and its proof at L6645–6698.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem heatLp_measurable_uncurry {t : ℝ} {F : ℝ → Torus2 → E}
    (hF : Continuous (fun z : Ioo (0 : ℝ) t × Torus2 => F z.1 z.2)) :
    AEStronglyMeasurable (Function.uncurry F) ((volume.restrict (Ioo 0 t)).prod volume) := by
  have hc : ContinuousOn (Function.uncurry F) (Ioo 0 t ×ˢ (univ : Set Torus2)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let g (z : Ioo (0 : ℝ) t ×ˢ (univ : Set Torus2)) : Ioo (0 : ℝ) t × Torus2 :=
      (⟨z.val.1, z.property.1⟩, z.val.2)
    have hg : Continuous g :=
      (continuous_fst.comp continuous_subtype_val).subtype_mk _ |>.prodMk
        (continuous_snd.comp continuous_subtype_val)
    exact hF.comp hg
  rw [← Measure.restrict_univ (μ := (volume : Measure Torus2)), Measure.prod_restrict]
  exact hc.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem heatLp_continuous_slice {t : ℝ} {F : ℝ → Torus2 → E}
    (hF : Continuous (fun z : Ioo (0 : ℝ) t × Torus2 => F z.1 z.2))
    {s : ℝ} (hs : s ∈ Ioo 0 t) : Continuous (F s) :=
  hF.comp (continuous_const.prodMk continuous_id : Continuous fun x : Torus2 =>
    ((⟨s, hs⟩ : Ioo (0 : ℝ) t), x))

private theorem heatLp_pointwise_of_top_le {f : Torus2 → E} (hf : Continuous f)
    {W : ℝ≥0∞} (hW : eLpNorm f ⊤ volume ≤ W) (x : Torus2) : ‖f x‖ₑ ≤ W := by
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at hW
  have hClosed : IsClosed {y : Torus2 | ‖f y‖ₑ ≤ W} :=
    isClosed_le hf.enorm continuous_const
  have hAE : {y : Torus2 | ‖f y‖ₑ ≤ W} =ᵐ[(volume : Measure Torus2)] univ := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with y hy
    exact propext (iff_true_intro (hy.trans hW))
  have hx : x ∈ {y : Torus2 | ‖f y‖ₑ ≤ W} := by
    rw [(hClosed.ae_eq_univ_iff_eq).mp hAE]
    exact mem_univ _
  exact hx

-- Finite-measure integral Minkowski with a uniform bound on the spatial slices.
private theorem heatLp_integral_le_of_uniform_bound {μ : Measure ℝ} [IsFiniteMeasure μ]
    {q W : ℝ≥0∞} (hq : 1 ≤ q) {G : ℝ → Torus2 → E}
    (hG : AEStronglyMeasurable (Function.uncurry G) (μ.prod volume))
    (hW : ∀ᵐ s ∂μ, eLpNorm (G s) q volume ≤ W)
    (hc : ∀ᵐ s ∂μ, Continuous (G s)) :
    eLpNorm (fun x => ∫ s, G s x ∂μ) q volume ≤ μ univ * W := by
  have hI : AEStronglyMeasurable (fun x => ∫ s, G s x ∂μ) volume :=
    hG.prod_swap.integral_prod_right'
  by_cases htop : q = ⊤
  · subst q
    rw [eLpNorm_exponent_top hI]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    exact ae_of_all _ fun x => (enorm_integral_le_lintegral_enorm _).trans <| by
      calc
        _ ≤ ∫⁻ _s, W ∂μ := lintegral_mono_ae (by
          filter_upwards [hW, hc] with s hs hcs
          exact heatLp_pointwise_of_top_le hcs hs x)
        _ = _ := by rw [lintegral_const, mul_comm]
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  let p := q.toReal
  have hp : 1 ≤ p := by simpa [p] using ENNReal.toReal_mono htop hq
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp' : 0 ≤ p - 1 := sub_nonneg.mpr hp
  have hpow {X : Type} [MeasurableSpace X] {ν : Measure X} {f : X → E}
      (hf : AEStronglyMeasurable f ν) : (eLpNorm f q ν) ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂ν := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 htop hf, ← ENNReal.rpow_mul]
    change (∫⁻ x, ‖f x‖ₑ ^ p ∂ν) ^ (1 / p * p) = _
    rw [one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have hpt : ∀ᵐ x ∂(volume : Measure Torus2), ‖∫ s, G s x ∂μ‖ₑ ^ p ≤
      (∫⁻ s, ‖G s x‖ₑ ^ p ∂μ) * μ univ ^ (p - 1) := by
    filter_upwards [hG.prod_swap.prodMk_left] with x hx
    change AEStronglyMeasurable (fun s => G s x) μ at hx
    have hle := (enorm_integral_le_lintegral_enorm (G · x)).trans
      ((lintegral_enorm_le_eLpNorm_one (μ := μ)).trans
        (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hx))
    have h := ENNReal.rpow_le_rpow hle hp0.le
    simpa only [ENNReal.toReal_one, div_one, ← show p = q.toReal from rfl,
      ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      hpow hx, ← ENNReal.rpow_mul, show (1 - 1 / p) * p = p - 1 by field_simp] using h
  have hmeas : AEMeasurable (fun z : ℝ × Torus2 => ‖G z.1 z.2‖ₑ ^ p) (μ.prod volume) :=
    hG.enorm.pow_const p
  apply (ENNReal.rpow_le_rpow_iff hp0).mp
  rw [hpow hI, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  calc
    _ ≤ ∫⁻ x, (∫⁻ s, ‖G s x‖ₑ ^ p ∂μ) * μ univ ^ (p - 1) := lintegral_mono_ae hpt
    _ = (∫⁻ s, ∫⁻ x, ‖G s x‖ₑ ^ p ∂volume ∂μ) * μ univ ^ (p - 1) := by
      rw [lintegral_mul_const'' _ hmeas.lintegral_prod_left',
        lintegral_lintegral_swap hmeas.prod_swap]
    _ ≤ (W ^ p * μ univ) * μ univ ^ (p - 1) := by
      apply mul_le_mul' ?_ le_rfl
      rw [← lintegral_const]
      apply lintegral_mono_ae
      filter_upwards [hG.prodMk_left, hW] with s hs hWs
      change AEStronglyMeasurable (G s) volume at hs
      rw [← hpow hs]
      exact ENNReal.rpow_le_rpow hWs hp0.le
    _ = _ := by
      have h := ENNReal.rpow_add_of_nonneg (x := μ univ) 1 (p - 1) zero_le_one hp'
      rw [show 1 + (p - 1) = p by ring, ENNReal.rpow_one] at h
      rw [mul_assoc, ← h, mul_comm]

-- Put the scalar envelope into the time measure. Tonelli also proves that the
-- original vector integral exists for almost every spatial point.
private theorem heatLp_intervalIntegral_le_of_envelope {t : ℝ} (ht : 0 < t)
    {q W : ℝ≥0∞} (hq : 1 ≤ q) (hW : W ≠ ⊤) {F : ℝ → Torus2 → E} {w : ℝ → ℝ}
    (hF : Continuous (fun z : Ioo (0 : ℝ) t × Torus2 => F z.1 z.2))
    (hw : ContinuousOn w (Ioo 0 t)) (hwI : IntervalIntegrable w volume 0 t)
    (hwpos : ∀ s ∈ Ioo 0 t, 0 < w s)
    (hbound : ∀ s ∈ Ioo 0 t, eLpNorm (F s) q volume ≤ ENNReal.ofReal (w s) * W) :
    (∀ᵐ x ∂(volume : Measure Torus2), IntervalIntegrable (fun s => F s x) volume 0 t) ∧
    eLpNorm (fun x => ∫ s in 0..t, F s x) q volume ≤
      ENNReal.ofReal (∫ s in 0..t, w s) * W := by
  let ν := (volume : Measure ℝ).restrict (Ioo 0 t)
  let μ := ν.withDensity (fun s => ENNReal.ofReal (w s))
  let G (s : ℝ) (x : Torus2) := (w s)⁻¹ • F s x
  have hν : ∀ᵐ s ∂ν, s ∈ Ioo 0 t := ae_restrict_mem measurableSet_Ioo
  have hμν : μ ≪ ν := withDensity_absolutelyContinuous _ _
  have hm : μ univ = ENNReal.ofReal (∫ s in 0..t, w s) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).1 hwI)
        (hν.mono fun s hs => (hwpos s hs).le),
      intervalIntegral.integral_of_le ht.le, ← restrict_Ioo_eq_restrict_Ioc]
  have : IsFiniteMeasure μ := ⟨hm ▸ ENNReal.ofReal_lt_top⟩
  have hμ : ∀ᵐ s ∂μ, s ∈ Ioo 0 t := hν.filter_mono hμν.ae_le
  have hGc : Continuous (fun z : Ioo (0 : ℝ) t × Torus2 => G z.1 z.2) := by
    refine (((continuousOn_iff_continuous_domRestrict.mp hw).comp continuous_fst).inv₀ ?_).smul hF
    exact fun z => (hwpos z.1 z.1.property).ne'
  have hG : AEStronglyMeasurable (Function.uncurry G) (μ.prod volume) :=
    (heatLp_measurable_uncurry hGc).mono_ac (hμν.prod Measure.AbsolutelyContinuous.rfl)
  have hb : ∀ᵐ s ∂μ, eLpNorm (G s) q volume ≤ W := hμ.mono fun s hs => by
    rw [show G s = (w s)⁻¹ • F s from rfl, eLpNorm_const_smul,
      Real.enorm_of_nonneg (inv_nonneg.mpr (hwpos s hs).le)]
    exact (mul_le_mul' le_rfl (hbound s hs)).trans_eq (by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (hwpos s hs).le),
        inv_mul_cancel₀ (hwpos s hs).ne', ENNReal.ofReal_one, one_mul])
  have hwmeas : AEMeasurable (fun s => (w s).toNNReal) ν :=
    (hw.aemeasurable measurableSet_Ioo).real_toNNReal
  have hcancel (x : Torus2) : (fun s => (w s).toNNReal • G s x) =ᵐ[ν] fun s => F s x :=
    hν.mono fun s hs => by
      change (w s).toNNReal • G s x = F s x
      rw [NNReal.smul_def, Real.coe_toNNReal _ (hwpos s hs).le]
      simp [G, smul_smul, (hwpos s hs).ne']
  have heq (x : Torus2) : (∫ s, G s x ∂μ) = ∫ s in 0..t, F s x := by
    rw [show μ = ν.withDensity (fun s => (w s).toNNReal) by simp [μ, ENNReal.ofReal],
      integral_withDensity_eq_integral_smul₀ hwmeas,
      intervalIntegral.integral_of_le ht.le, ← restrict_Ioo_eq_restrict_Ioc]
    exact integral_congr_ae (hcancel x)
  refine ⟨?_, ?_⟩
  · have hGi : Integrable (Function.uncurry G) (μ.prod volume) := by
      apply memLp_one_iff_integrable.mp
      rw [memLp_iff, eLpNorm_one_eq_lintegral_enorm hG, lintegral_prod _ hG.enorm]
      let L := (volume : Measure Torus2) univ ^ (1 - 1 / q.toReal)
      refine (lintegral_mono_ae (g := fun _ => W * L) ?_).trans_lt ?_
      · filter_upwards [hG.prodMk_left, hb] with s hs hbs
        change AEStronglyMeasurable (G s) volume at hs
        exact (lintegral_enorm_le_eLpNorm_one (f := G s)).trans <| by
          simpa only [ENNReal.toReal_one, div_one] using
            (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hs).trans (mul_le_mul' hbs le_rfl)
      · rw [lintegral_const]
        refine ENNReal.mul_lt_top (ENNReal.mul_lt_top hW.lt_top ?_) (measure_lt_top _ _)
        exact ENNReal.rpow_lt_top_of_nonneg (by
          by_cases hqtop : q = ⊤
          · simp [hqtop]
          · have hqreal : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqtop hq
            linarith [one_div_le_one_div_of_le zero_lt_one hqreal]) (measure_ne_top _ _)
    filter_upwards [hGi.swap.prod_right_ae] with x hx
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le]
    apply Integrable.congr _ (hcancel x)
    apply (integrable_withDensity_iff_integrable_smul₀ hwmeas).1
    simpa [μ, ENNReal.ofReal] using hx
  · simpa only [heq, hm] using heatLp_integral_le_of_uniform_bound hq hG hb
      (hμ.mono fun s hs => heatLp_continuous_slice hGc hs)

omit [FiniteDimensional ℝ 𝔤] in
private theorem heatLp_continuous_kernel_action
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {T t : ℝ} (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act T B p) {f : ℝ → Torus2 → E}
    (hf : Continuous (fun z : Ioo (0 : ℝ) t × Torus2 => f z.1 z.2)) :
    Continuous (fun z : Ioo (0 : ℝ) t × Torus2 => ∫ y, p z.1 y t z.2 (f z.1 y)) := by
  let I := Ioo (0 : ℝ) t
  have hQ : IsOpenQuotientMap (Prod.map (id : I → I) (Prod.map torusProj torusProj)) :=
    IsOpenQuotientMap.id.prodMap
      (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap)
  have hK : Continuous (fun z : I × Torus2 × Torus2 => p z.1 z.2.1 t z.2.2) := by
    apply hQ.continuous_comp_iff.mp
    let R (z : I × (Fin 2 → ℝ) × (Fin 2 → ℝ)) := ((z.1 : ℝ), z.2.1, t, z.2.2)
    have hR : Continuous R :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        ((continuous_fst.comp continuous_snd).prodMk
          (continuous_const.prodMk (continuous_snd.comp continuous_snd)))
    have hfund : IsFundamentalSolOn (fun s => covLap act (B s)) T p := hp
    exact hfund.1.continuousOn.comp_continuous hR
      (fun z => ⟨z.1.property.1, z.1.property.2, ht⟩)
  have hJ : Continuous (fun z : (I × Torus2) × Torus2 =>
      p z.1.1 z.2 t z.1.2 (f z.1.1 z.2)) := by
    have h : Continuous (fun z : (I × Torus2) × Torus2 => z.1.1) :=
      continuous_fst.comp continuous_fst
    have hPerm := h.prodMk (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
    exact (hK.comp hPerm).clm_apply (hf.comp (h.prodMk continuous_snd))
  let : LocallyCompactSpace I := isOpen_Ioo.locallyCompactSpace
  simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
    (μ := (volume : Measure Torus2)) (s := univ) hJ isCompact_univ

/-- Internal (L6656–6668). Lower-order forcing with slice growth
`s ^ (-(α/2 + β))` has weighted Duhamel gain `t ^ (1 - β)`. -/
theorem exists_roughHeatLp_lowerOrderDuhamel_le {κ : ℝ} (hκ : κ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) →
      ∀ {T t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 < t → t ≤ T → ∀ {α β : ℝ}, α ∈ Icc (0 : ℝ) (1 / 2) → β ≤ (1 + κ) / 2 →
      ∀ {q M : ℝ≥0∞}, 1 ≤ q → M ≠ ⊤ → ∀ {f : ℝ → Torus2 → E},
      Continuous (fun z : Ioo (0 : ℝ) t × Torus2 => f z.1 z.2) →
      (∀ s ∈ Ioo 0 t, eLpNorm (f s) q volume ≤ ENNReal.ofReal (s ^ (-(α / 2 + β))) * M) →
      (∀ᵐ x ∂(volume : Measure Torus2),
        IntervalIntegrable (fun s => ∫ y, p s y t x (f s y)) volume 0 t) ∧
      ENNReal.ofReal (t ^ (α / 2)) *
        eLpNorm (fun x => ∫ s in 0..t, ∫ y, p s y t x (f s y)) q volume ≤
          ENNReal.ofReal (C * t ^ (1 - β)) * M := by
  let bmax := 1 / 4 + (1 + κ) / 2
  have hbmax : bmax < 1 := by dsimp [bmax]; linarith
  let C := (1 - bmax)⁻¹
  have hC : 0 < C := inv_pos.mpr (sub_pos.mpr hbmax)
  refine ⟨C, hC, ?_⟩
  intro S act hskew T t B hB p hp ht htT α β hα hβ q M hq hM f hf hbound
  let b := α / 2 + β
  have hb : b ≤ bmax := by dsimp [b, bmax]; linarith [hα.2]
  have hb1 : b < 1 := hb.trans_lt hbmax
  let w (s : ℝ) := s ^ (-b)
  have hw : ContinuousOn w (Ioo 0 t) := fun s hs =>
    (Real.continuousAt_rpow_const s (-b) (Or.inl hs.1.ne')).continuousWithinAt
  have hwI : IntervalIntegrable w volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (r := -b) (by linarith)
  obtain ⟨hI, hLp⟩ := heatLp_intervalIntegral_le_of_envelope
    (F := fun s x => ∫ y, p s y t x (f s y)) (w := w) ht hq hM
    (heatLp_continuous_kernel_action act htT hp hf) hw hwI
    (fun s hs => Real.rpow_pos_of_pos hs.1 _) (fun s hs =>
      (eLpNorm_integral_covHeatKernel_apply_le S act hskew hB hp hs.1 hs.2 htT
        ⟨_, heatLp_continuous_slice hf hs⟩ hq).trans (hbound s hs))
  refine ⟨hI, ?_⟩
  refine (mul_le_mul' le_rfl hLp).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have hEq : (∫ s in 0..t, w s) = t ^ (1 - b) / (1 - b) := by
    rw [show w = (fun s => s ^ (-b)) from rfl, integral_rpow (Or.inl (by linarith : -1 < -b)),
      Real.zero_rpow (by linarith : -b + 1 ≠ 0), sub_zero, add_comm (-b), ← sub_eq_add_neg]
  rw [hEq, div_eq_mul_inv (t ^ (1 - b)), ← mul_assoc, ← Real.rpow_add ht,
    show α / 2 + (1 - b) = 1 - β by dsimp only [b]; ring, mul_comm C]
  exact mul_le_mul_of_nonneg_left
    (inv_anti₀ (sub_pos.mpr hbmax) (sub_le_sub_left hb 1)) (Real.rpow_nonneg ht.le _)

private theorem heatLp_continuousOn_covD_lift
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {t T : ℝ} (htT : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    {f : ℝ → Torus2 → E}
    (hf : ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2))
      (Ioc 0 t ×ˢ univ)) (j : Fin 2) :
    ContinuousOn
      (fun z : ℝ × (Fin 2 → ℝ) => covD act (B z.1) j (f z.1) (torusProj z.2))
      (Ioc 0 t ×ˢ univ) := by
  apply continuousOn_of_locally_continuousOn
  intro z hz
  let a := z.1 / 2
  have ha : 0 < a := half_pos hz.1.1
  have haz : a < z.1 := half_lt_self hz.1.1
  have hat : a < t := haz.trans_le hz.1.2
  refine ⟨Ioi a ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨haz, mem_univ _⟩, ?_⟩
  have hSlab : Icc a t ⊆ Ioc (0 : ℝ) t := fun _ hs => ⟨ha.trans_le hs.1, hs.2⟩
  refine (contDiffOn_covD_torusLift act hat (m := 0)
    ((hB.of_le (by simp)).mono (prod_mono_left (hSlab.trans (Ioc_subset_Ioc_right htT))))
    (hf.mono (prod_mono_left hSlab)) j).continuousOn.mono ?_
  exact fun _ hs => ⟨⟨hs.2.1.le, hs.1.1.2⟩, hs.1.2⟩

/-- Internal (L6656–6668). The source divergence costs half a time derivative.
The loss uses the order-one curvature norm, and the constant is uniform in `α` and `q`. -/
theorem exists_roughHeatLp_sourceDivergenceDuhamel_le {κ : ℝ} (hκ : κ < 1 / 2)
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 < t → t ≤ T → t ≤ 1 → curvNorm S B (fun s => curvature S (B s)) 0 T 1 ≠ ⊤ →
      ∀ {α : ℝ}, α ∈ Icc (0 : ℝ) (1 / 2) →
      ∀ {q M : ℝ≥0∞}, 1 ≤ q → M ≠ ⊤ → ∀ {f : Fin 2 → ℝ → Torus2 → E},
      (∀ j, ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => f j z.1 (torusProj z.2))
        (Ioc 0 t ×ˢ univ)) →
      (∀ s ∈ Ioo 0 t, ∑ j, eLpNorm (f j s) q volume ≤ ENNReal.ofReal (s ^ (-((α + κ) / 2))) * M) →
      let F := fun s y => ∑ j, covD act (B s) j (f j s) y
      (∀ᵐ x ∂(volume : Measure Torus2),
        IntervalIntegrable (fun s => ∫ y, p s y t x (F s y)) volume 0 t) ∧
      ENNReal.ofReal (t ^ (α / 2)) *
        eLpNorm (fun x => ∫ s in 0..t, ∫ y, p s y t x (F s y)) q volume ≤
          ENNReal.ofReal (C * t ^ ((1 - κ) / 2)) *
            (1 + curvNorm S B (fun s => curvature S (B s)) 0 T 1) * M := by
  let bmax := (1 / 2 + κ) / 2
  have hbmax : bmax < 1 / 2 := by dsimp [bmax]; linarith
  obtain ⟨D, hD, hSlice⟩ := exists_eLpNorm_sum_sourceDerivative_integral_le
    (n := n) (𝔤 := 𝔤) (E := E) (V := V)
  obtain ⟨A, hA, hCtrl⟩ := schauderSourceGradientControl_le_curvNorm S act
  obtain ⟨L, hL, hTime⟩ := exists_sourceTimeWeight_integral_le hbmax
  refine ⟨L * (D * A), by positivity, ?_⟩
  intro T t B hB p hp ht htT ht₁ hFin α hα q M hq hM f hf hbound F
  let b := (α + κ) / 2
  have hb : b ≤ bmax := by dsimp [b, bmax]; linarith [hα.2]
  let a := t ^ (bmax - b)
  have ha : 0 < a := Real.rpow_pos_of_pos ht _
  let w₀ (s : ℝ) := s ^ (-bmax) / Real.sqrt (min s (t - s))
  let w (s : ℝ) := a * w₀ s
  have hw₀ : ContinuousOn w₀ (Ioo 0 t) := by
    apply ContinuousOn.div
    · exact fun s hs =>
        (Real.continuousAt_rpow_const s (-bmax) (Or.inl hs.1.ne')).continuousWithinAt
    · exact (Real.continuous_sqrt.comp
        (continuous_id.min (continuous_const.sub continuous_id))).continuousOn
    · exact fun s hs => (Real.sqrt_pos.2 (lt_min hs.1 (sub_pos.2 hs.2))).ne'
  have hw : ContinuousOn w (Ioo 0 t) := hw₀.const_mul _
  have hwI : IntervalIntegrable w volume 0 t := (hTime t ht).1.const_mul a
  let N := curvNorm S B (fun s => curvature S (B s)) 0 T 1
  let W := ENNReal.ofReal (D * A) * (1 + N) * M
  have hW : W ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hFin⟩)) hM
  have hslice (s : ℝ) (hs : s ∈ Ioo 0 t) :
      eLpNorm (fun x => ∫ y, p s y t x (F s y)) q volume ≤ ENNReal.ofReal (w s) * W := by
    let d := Real.sqrt (min s (t - s))
    let R := Real.sqrt (1 + sourceCovariantGradientControlSq S act B s t)
    have hd : 0 < d := Real.sqrt_pos.2 (lt_min hs.1 (sub_pos.2 hs.2))
    have hpow : s ^ (-b) ≤ a * s ^ (-bmax) := calc
      _ = s ^ (bmax - b) * s ^ (-bmax) := by
        rw [← Real.rpow_add hs.1, show bmax - b + -bmax = -b by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hs.1.le hs.2.le (sub_nonneg.mpr hb)) (Real.rpow_nonneg hs.1.le _)
    have henv : s ^ (-b) / d ≤ w s := by
      dsimp only [w, w₀, d]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hpow hd.le
    have hc : ENNReal.ofReal R ≤ ENNReal.ofReal A * (1 + N) := hCtrl hB hs.1 hs.2 htT
    calc
      _ ≤ ENNReal.ofReal (D * R / d) * ∑ j, eLpNorm (f j s) q volume :=
        hSlice S act hLie hskew hB hp hs.1 hs.2 htT
          ((sub_le_self _ hs.1.le).trans ht₁)
          (fun j => contDiff_torusLift_slice (hf j) (Ioo_subset_Ioc_self hs)) hq
      _ ≤ ENNReal.ofReal (D * R / d) * (ENNReal.ofReal (s ^ (-b)) * M) :=
        mul_le_mul' le_rfl (hbound s hs)
      _ = ENNReal.ofReal (s ^ (-b) / d) *
          (ENNReal.ofReal D * ENNReal.ofReal R * M) := by
        simp only [← mul_assoc]
        apply congrArg (· * M)
        have hR : 0 ≤ R := Real.sqrt_nonneg _
        have he : 0 ≤ s ^ (-b) / d := div_nonneg (Real.rpow_nonneg hs.1.le _) hd.le
        rw [← ENNReal.ofReal_mul (div_nonneg (mul_nonneg hD.le hR) hd.le),
          ← ENNReal.ofReal_mul he, ← ENNReal.ofReal_mul (mul_nonneg he hD.le)]
        congr 1
        ring
      _ ≤ _ := by
        apply mul_le_mul' (ENNReal.ofReal_le_ofReal henv)
        exact (mul_le_mul' (mul_le_mul' le_rfl hc) le_rfl).trans_eq (by
          dsimp only [W]
          rw [ENNReal.ofReal_mul hD.le, ← mul_assoc])
  have hF : Continuous (fun z : Ioo (0 : ℝ) t × Torus2 => F z.1 z.2) := by
    apply continuous_torusLift_slab (f := F)
    refine continuousOn_finsetSum _ fun j _ => ?_
    exact (heatLp_continuousOn_covD_lift act htT hB.1 (hf j) j).mono
      (prod_mono_left Ioo_subset_Ioc_self)
  obtain ⟨hI, hLp⟩ := heatLp_intervalIntegral_le_of_envelope
    (F := fun s x => ∫ y, p s y t x (F s y)) ht hq hW
    (heatLp_continuous_kernel_action act htT hp hF)
    hw hwI (fun s hs => mul_pos ha
      (div_pos (Real.rpow_pos_of_pos hs.1 _) (Real.sqrt_pos.2 (lt_min hs.1 (sub_pos.2 hs.2)))))
    hslice
  have htime : t ^ (α / 2) * (∫ s in 0..t, w s) ≤ L * t ^ ((1 - κ) / 2) := calc
    _ = (t ^ (α / 2) * a) * (∫ s in 0..t, w₀ s) := by
      rw [intervalIntegral.integral_const_mul, mul_assoc]
    _ ≤ (t ^ (α / 2) * a) * (L * t ^ (1 / 2 - bmax)) :=
      mul_le_mul_of_nonneg_left (hTime t ht).2 (by positivity)
    _ = _ := by
      dsimp only [a]
      rw [← Real.rpow_add ht, mul_left_comm, ← Real.rpow_add ht]
      congr 2
      dsimp only [b]
      ring
  refine ⟨hI, (mul_le_mul' le_rfl hLp).trans ?_⟩
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal htime) le_rfl).trans_eq ?_
  dsimp only [W, N]
  simp only [ENNReal.ofReal_mul hL.le, ENNReal.ofReal_mul hD.le,
    ENNReal.ofReal_mul (mul_nonneg hL.le (mul_nonneg hD.le hA.le))]
  ac_rfl

private theorem heatLp_continuous_terminal_kernel
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {A : Torus2 → OneFormVal 𝔤} (hA : Continuous A)
    {K : Torus2 → Torus2 → E →L[ℝ] E}
    (hK : ContDiff ℝ 1
      (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) => K (torusProj z.1) (torusProj z.2)))
    (j : Fin 2) :
    Continuous (fun z : Torus2 × Torus2 =>
      covariantDerivativeKernelWord act A (K z.1) [j] z.2) := by
  let lift (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := K (torusProj z.1) (torusProj z.2)
  let e : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (0, Pi.single j 1)
  have hpart : Continuous (fun z : Torus2 × Torus2 => torusPartial j (K z.1) z.2) := by
    apply (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
    have hD := (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) e).continuous.comp
      (contDiff_one_iff_fderiv.mp hK).2
    apply hD.congr
    intro z
    have hLine := (hK.differentiable (by simp) z).hasFDerivAt.comp z.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
    change HasFDerivAt (K (torusProj z.1) ∘ torusProj) _ z.2 at hLine
    change fderiv ℝ lift z e = torusPartial j (K (torusProj z.1)) (torusProj z.2)
    rw [torusPartial_torusProj hLine.differentiableAt, hLine.fderiv]
    rfl
  have hKc : Continuous (fun z : Torus2 × Torus2 => K z.1 z.2) :=
    (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
      hK.continuous
  have hAc : Continuous (fun z : Torus2 × Torus2 =>
      (kernelTerminalAction act).toContinuousBilinearMap (A z.2 j)) :=
    (kernelTerminalAction act).toContinuousBilinearMap.continuous.comp
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).continuous.comp
      (hA.comp continuous_snd))
  have hc := hpart.add (hAc.clm_apply hKc)
  apply hc.congr
  intro z
  change torusPartial j (K z.1) z.2 +
    (kernelTerminalAction act).toContinuousBilinearMap (A z.2 j) (K z.1 z.2) =
      covariantDerivativeKernelWord act A (K z.1) [j] z.2
  rw [LinearMap.toContinuousBilinearMap_apply]
  rfl

/-- Internal (L6681–6698). One terminal covariant derivative at a positive time
is controlled by the weighted midpoint value, uniformly in `α` and `q`. -/
theorem exists_roughHeatLp_midpointCovD_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 < t → t ≤ T → t ≤ 1 → curvNorm S B (fun s => curvature S (B s)) 0 T 0 ≠ ⊤ →
      ∀ {u : ℝ → Torus2 → E}, IsClassicalSolOn (fun s => covLap act (B s)) (Ioc 0 T) u →
      ∀ {α : ℝ}, α ∈ Icc (0 : ℝ) (1 / 2) → ∀ {q : ℝ≥0∞}, 1 ≤ q → ∀ j : Fin 2,
      ENNReal.ofReal (t ^ ((1 + α) / 2)) * eLpNorm (covD act (B t) j (u t)) q volume ≤
        ENNReal.ofReal C * (1 + curvNorm S B (fun s => curvature S (B s)) 0 T 0) *
          (ENNReal.ofReal ((t / 2) ^ (α / 2)) * eLpNorm (u (t / 2)) q volume) := by
  obtain ⟨c, hc, hGaussian⟩ := scalar_kernel_terminal_gaussian_posSource S act hLie hskew
  obtain ⟨D, hD, hBound⟩ := hGaussian 1 (by decide)
  let A := D * (2 * Real.pi / c)
  have hA : 0 < A := mul_pos hD (div_pos (mul_pos (by norm_num) Real.pi_pos) hc)
  refine ⟨2 * A, by positivity, ?_⟩
  intro T t B hB p hp ht htT ht₁ hFin u hu α hα q hq j
  let s := t / 2
  have hs : 0 < s := half_pos ht
  have hst : s < t := half_lt_self ht
  have hd : t - s = s := by dsimp [s]; ring
  let r := s / (2 * c)
  have hr : 0 < r := div_pos hs (by positivity)
  let F := fun v => curvature S (B v)
  let Q := 1 + (curvNorm S B F 0 T 0).toReal
  have hQ : 0 < Q := add_pos_of_pos_of_nonneg zero_lt_one ENNReal.toReal_nonneg
  have hQeq : ENNReal.ofReal Q = 1 + curvNorm S B F 0 T 0 := by
    dsimp only [Q]
    rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal hFin]
  let N := A * Q * s ^ (-(1 / 2 : ℝ))
  have hN : 0 < N := mul_pos (mul_pos hA hQ) (Real.rpow_pos_of_pos hs _)
  let K (y x : Torus2) := covariantDerivativeKernelWord act (B t) (p s y t) [j] x
  have hKbound (y x : Torus2) : ‖K y x‖ ≤ N * torusHeatKernel r (x - y) := by
    have hlag : t - s ≤ 1 := (sub_le_self _ hs.le).trans ht₁
    have h := hBound hB hp hs hst htT hlag y x [j] rfl
    change ENNReal.ofReal ‖K y x‖ ≤ _ at h
    simp only [Nat.sub_self, pow_one, Nat.cast_one] at h
    let g := s ^ (-(3 / 2 : ℝ)) * Real.exp (-c * dist x y ^ 2 / s)
    have hg : 0 ≤ g := mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_nonneg _)
    have hReal : ‖K y x‖ ≤ D * Q * g := by
      apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hD.le hQ.le) hg)).mp
      rw [ENNReal.ofReal_mul (mul_nonneg hD.le hQ.le), ENNReal.ofReal_mul hD.le, hQeq]
      rw [hd, show -((1 : ℝ) + 2) / 2 = -(3 / 2 : ℝ) by norm_num] at h
      exact h.trans (mul_le_mul' (mul_le_mul' le_rfl (add_le_add_right
        (curvNorm_mono_interval S B F hs.le htT 0) 1)) le_rfl)
    refine hReal.trans ?_
    have hExp : -(‖x - y‖ ^ 2) / (2 * r) = -c * dist x y ^ 2 / s := by
      rw [dist_eq_norm]
      dsimp only [r]
      field_simp [hs.ne', hc.ne']
    have hScale : N * (4 * Real.pi * r)⁻¹ = D * Q * s ^ (-(3 / 2 : ℝ)) := by
      dsimp only [N, A, r]
      rw [show -(3 / 2 : ℝ) = -(1 / 2 : ℝ) + (-1) by norm_num, Real.rpow_add hs,
        Real.rpow_neg_one]
      field_simp [hs.ne', hc.ne', Real.pi_ne_zero]
      ring
    calc
      D * Q * g = N * ((4 * Real.pi * r)⁻¹ * Real.exp (-(‖x - y‖ ^ 2) / (2 * r))) := by
        rw [hExp, ← mul_assoc N, hScale]
        exact (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (gaussian_le_torusHeatKernel hr _) hN.le
  have hfund : IsFundamentalSolOn (fun v => covLap act (B v)) T p := hp
  have hP : ContDiff ℝ ∞ (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      p s (torusProj z.1) t (torusProj z.2)) :=
    hfund.1.comp_contDiff
      (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
      (fun _ => ⟨hs, hst, htT⟩)
  have hBt := contDiff_torusLift_slice hB.1 ⟨ht, htT⟩
  have hBtc := continuous_of_continuous_comp_torusProj hBt.continuous
  have hKc : ∀ i : Fin 2, Continuous (fun z : Torus2 × Torus2 =>
      covariantDerivativeKernelWord act (B t) (p s z.1 t) [i] z.2) :=
    fun i => heatLp_continuous_terminal_kernel act hBtc (K := fun y x => p s y t x)
      (hP.of_le (by simp)) i
  let g : C(Torus2, E) := ⟨u s, continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice hu.1 ⟨hs, hst.le.trans htT⟩).continuous⟩
  have hSub : Icc s t ⊆ Ioc 0 T := fun _ hv => ⟨hs.trans_le hv.1, hv.2.trans htT⟩
  have hu' : IsClassicalSolOn (fun v => covLap act (B v)) (Icc s t) u :=
    ⟨hu.1.mono (prod_mono_left hSub), fun v hv => hu.2 v (interior_mono hSub hv)⟩
  have hu0 : IsClassicalSolOn (fun v f y => covLap act (B v) f y + 0) (Icc s t) u := by
    simpa only [add_zero] using hu'
  have hRep : u t = fun x => ∫ y, p s y t x (g y) := by
    funext x
    change u t x = ∫ y, p s y t x (u s y)
    simpa only [map_zero, integral_zero, intervalIntegral.integral_zero, add_zero] using
      eq_integral_isCovHeatKernel_add_duhamel_of_isClassicalSolOn_act S act hskew
        hB hp hs hst htT (f := fun _ _ => 0) continuousOn_const hu0 x
  have hApply (y x : Torus2) (i : Fin 2) :
      (covariantDerivativeKernelWord act (B t) (p s y t) [i] x) (g y) =
        covD act (B t) i (fun z => p s y t z (g y)) x := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective y
    exact covariantDerivativeKernelWord_apply_of_contDiff act hBt
      (K := p s (torusProj ξ) t) (hP.comp (contDiff_const (c := ξ) |>.prodMk contDiff_id))
      [i] x (g (torusProj ξ))
  have hRepD : covD act (B t) j (u t) = fun x => ∫ y, K y x (g y) := by
    funext x
    have hI : Integrable (fun y => covariantGradient act (B t) (fun z => p s y t z (g y)) x)
        volume := by
      apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => E)).comp
      apply continuous_pi
      intro i
      exact (((hKc i).comp (continuous_id.prodMk (continuous_const (y := x)))).clm_apply
        g.continuous).congr fun y => hApply y x i
    rw [hRep]
    let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) j
    change L (covariantGradient act (B t) (fun z => ∫ y, p s y t z (g y)) x) = _
    rw [covariantGradient_integral_covHeatKernel_apply S act hB hp hs hst htT g x,
      ← L.integral_comp_comm hI]
    exact integral_congr_ae (ae_of_all _ fun y => (hApply y x j).symm)
  let K' (y x : Torus2) := N⁻¹ • K y x
  have hK' : Continuous (fun z : Torus2 × Torus2 => K' z.1 z.2) :=
    (hKc j).const_smul N⁻¹
  have hK'le (y x : Torus2) : ‖K' y x‖ ≤ torusHeatKernel r (x - y) := by
    dsimp only [K']
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN.le)]
    exact (mul_le_mul_of_nonneg_left (hKbound y x) (inv_nonneg.mpr hN.le)).trans_eq (by
      rw [← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul])
  have hNorm := eLpNorm_integral_le_of_norm_le_torusHeatKernel hr hK' hK'le g hq
  have hScale : covD act (B t) j (u t) = N • (fun x => ∫ y, K' y x (g y)) := by
    funext x
    rw [hRepD, Pi.smul_apply, ← integral_smul]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      simp [K', smul_smul, hN.ne']
  rw [hScale, eLpNorm_const_smul, Real.enorm_of_nonneg hN.le]
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hNorm)).trans ?_
  have htScale : t ^ ((1 + α) / 2) * N ≤ 2 * A * Q * s ^ (α / 2) := by
    have hts : t = 2 * s := by dsimp only [s]; ring
    have hpow : (2 : ℝ) ^ ((1 + α) / 2) ≤ 2 := calc
      _ ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hα.2])
      _ = _ := Real.rpow_one _
    calc
      _ = (2 : ℝ) ^ ((1 + α) / 2) * (A * Q * s ^ (α / 2)) := by
        rw [hts, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hs.le]
        dsimp only [N]
        rw [show α / 2 = (1 + α) / 2 + -(1 / 2 : ℝ) by ring, Real.rpow_add hs]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hpow (by positivity)).trans_eq (by ring)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal htScale) le_rfl).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * A * Q),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * A), hQeq]
  simp only [mul_assoc]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem heatLp_continuousOn_spatial_norm {T : ℝ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {f : ℝ → Torus2 → E} (hf : Continuous (fun z : Ioc (0 : ℝ) T × Torus2 => f z.1 z.2)) :
    ContinuousOn (fun t => eLpNorm (f t) q volume) (Ioc 0 T) := by
  let : Fact (1 ≤ q) := ⟨hq⟩
  let F : C(Ioc (0 : ℝ) T × Torus2, E) := ⟨_, hf⟩
  let L := ContinuousMap.toLp (E := E) q (volume : Measure Torus2) ℝ
  rw [continuousOn_iff_continuous_domRestrict]
  refine (continuous_enorm.comp (L.continuous.comp F.curry.continuous)).congr fun t => ?_
  change ‖L (F.curry t)‖ₑ = eLpNorm (f t) q volume
  rw [Lp.enorm_def]
  exact eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := q) volume (F.curry t))

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
/-- Internal. A bound in the weighted time-essential supremum of one spatial word
holds on every positive slice, including the terminal slice, for a continuous field. -/
theorem roughHeatLp_weightedWordMixedNorm_le_iff
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤)
    {T : ℝ} (hT : 0 < T) {q : ℝ≥0∞} (hq : 1 ≤ q) (w : List (Fin 2))
    (weight : ℝ → ℝ) (u : ℝ → Torus2 → E)
    (hu : Continuous (fun z : Ioc (0 : ℝ) T × Torus2 =>
      weight z.1 • covariantDerivativeWord act (B z.1) (u z.1) w z.2)) {M : ℝ≥0∞} :
    weightedWordMixedNorm act B T ⊤ q weight u w ≤ M ↔
      ∀ t ∈ Ioc (0 : ℝ) T,
        eLpNorm (fun x => weight t • covariantDerivativeWord act (B t) (u t) w x) q volume ≤ M := by
  let f (t : ℝ) (x : Torus2) := weight t • covariantDerivativeWord act (B t) (u t) w x
  let g (t : ℝ) := eLpNorm (f t) q volume
  let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
  have hg : ContinuousOn g (Ioc 0 T) := heatLp_continuousOn_spatial_norm hq hu
  change eLpNorm g ⊤ μ ≤ M ↔ ∀ t ∈ Ioc 0 T, g t ≤ M
  rw [eLpNorm_exponent_top (hg.aestronglyMeasurable measurableSet_Ioc)]
  constructor
  · intro h t ht
    have hae : ∀ᵐ s ∂μ, g s ≤ M := (ae_le_eLpNormEssSup (f := g)).mono fun _ hs =>
      hs.trans h
    have heq : (fun s => max (g s) M) =ᵐ[(volume : Measure ℝ).restrict (Ioo 0 T)]
        fun _ => M := by
      rw [restrict_Ioo_eq_restrict_Ioc]
      exact hae.mono fun _ hs => max_eq_right hs
    have hEqOn := Measure.eqOn_open_of_ae_eq heq isOpen_Ioo
      ((hg.mono Ioo_subset_Ioc_self).sup continuousOn_const) continuousOn_const
    have : NeBot (𝓝[Ioo (0 : ℝ) T] t) := mem_closure_iff_nhdsWithin_neBot.mp
      (show t ∈ closure (Ioo (0 : ℝ) T) by
        rw [closure_Ioo hT.ne]
        exact Ioc_subset_Icc_self ht)
    exact isClosed_Iic.mem_of_tendsto ((hg t ht).mono Ioo_subset_Ioc_self)
      (eventually_mem_nhdsWithin.mono fun s hs => (le_max_left (g s) M).trans_eq (hEqOn hs))
  · intro h
    exact eLpNormEssSup_le_of_ae_enorm_bound ((ae_restrict_mem measurableSet_Ioc).mono h)

/-- Internal (L6681–6698). The sum of the first-order weighted mixed norms
of a curvature-free heat solution is controlled by its zeroth-order mixed norm. -/
theorem exists_roughHeatLp_midpoint_mixedNorm_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 < T → T ≤ 1 → curvNorm S B (fun s => curvature S (B s)) 0 T 0 ≠ ⊤ →
      ∀ {u : ℝ → Torus2 → E}, IsClassicalSolOn (fun s => covLap act (B s)) (Ioc 0 T) u →
      ∀ {α : ℝ}, α ∈ Icc (0 : ℝ) (1 / 2) → ∀ {q : ℝ≥0∞}, 1 ≤ q →
      weightedDerivativeMixedNorm act B T ⊤ q (fun s => s ^ ((1 + α) / 2)) u 1 ≤
        ENNReal.ofReal C * (1 + curvNorm S B (fun s => curvature S (B s)) 0 T 0) *
          weightedDerivativeMixedNorm act B T ⊤ q (fun s => s ^ (α / 2)) u 0 := by
  obtain ⟨C, hC, hmid⟩ := exists_roughHeatLp_midpointCovD_le S act hLie hskew
  refine ⟨2 * C, by positivity, ?_⟩
  intro T B hB p hp hT hT₁ hFin u hu α hα q hq
  let N := weightedWordMixedNorm act B T ⊤ q (fun s => s ^ (α / 2)) u []
  let R := ENNReal.ofReal C * (1 + curvNorm S B (fun s => curvature S (B s)) 0 T 0)
  have hw (b : ℝ) : Continuous (fun z : Ioc (0 : ℝ) T × Torus2 => (z.1 : ℝ) ^ b) := by
    apply (continuous_subtype_val.comp continuous_fst).rpow_const
    exact fun z => Or.inl z.1.property.1.ne'
  have huC := continuous_torusLift_slab (f := u) hu.1.continuousOn
  have hVal := (roughHeatLp_weightedWordMixedNorm_le_iff act B hT hq []
    (fun s => s ^ (α / 2)) u ((hw _).smul huC) (M := N)).mp le_rfl
  have hGrad (j : Fin 2) :
      weightedWordMixedNorm act B T ⊤ q (fun s => s ^ ((1 + α) / 2)) u [j] ≤ R * N := by
    have hDc := continuous_torusLift_slab (f := fun s => covD act (B s) j (u s))
      (heatLp_continuousOn_covD_lift act le_rfl hB.1 (hu.1.of_le (by simp)) j)
    apply (roughHeatLp_weightedWordMixedNorm_le_iff act B hT hq [j]
      (fun s => s ^ ((1 + α) / 2)) u ((hw _).smul hDc)).mpr
    intro t ht
    have hm : t / 2 ∈ Ioc (0 : ℝ) T := ⟨half_pos ht.1, (half_lt_self ht.1).le.trans ht.2⟩
    have h := hVal (t / 2) hm
    change eLpNorm ((t / 2) ^ (α / 2) • u (t / 2)) q volume ≤ N at h
    change eLpNorm (t ^ ((1 + α) / 2) • covD act (B t) j (u t)) q volume ≤ _
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg (Real.rpow_nonneg ht.1.le _)] at ⊢
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg (Real.rpow_nonneg hm.1.le _)] at h
    exact (hmid hB hp ht.1 ht.2 (ht.2.trans hT₁) hFin hu hα hq j).trans
      (mul_le_mul' le_rfl h)
  simp only [weightedDerivativeMixedNorm, covariantDerivativeWords, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero]
  change _ + _ ≤ ENNReal.ofReal (2 * C) *
    (1 + curvNorm S B (fun s => curvature S (B s)) 0 T 0) * N
  refine (add_le_add (hGrad 0) (hGrad 1)).trans_eq ?_
  rw [← two_mul, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  simp only [R, mul_assoc]

end YangMillsGlobal.Proofs

end
