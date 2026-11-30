/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Deterministic.System
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import YangMillsGlobal.Deterministic.HiggsEvolution
import YangMillsGlobal.Heat.KernelUniqueness

/-!
# Uniqueness of the large Higgs component

The squared L² norm of a difference decreases at positive times and tends to zero at the
common Lʳ initial trace (`Yang-Mills_Global.tex`, L6747–6749, L7310, L7524).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs

section Trace

variable {V : Type*} [NormedAddCommGroup V]

private theorem tendsto_largeHiggs_difference_energy {r T : ℝ} (hr : 2 ≤ r)
    {h h' : ℝ → Torus2 → V} {h₀ : Torus2 → V}
    (hh : Tendsto (fun t => eLpNorm (h t - h₀) (ENNReal.ofReal r) volume)
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0))
    (hh' : Tendsto (fun t => eLpNorm (h' t - h₀) (ENNReal.ofReal r) volume)
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0))
    (hc : ∀ t ∈ Ioc 0 T, Continuous (h t - h' t)) :
    Tendsto (fun t => ∫ x, ‖h t x - h' t x‖ ^ 2) (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
  let q := ENNReal.ofReal r
  have hq : 2 ≤ q := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hr
  have hsum : Tendsto (fun t => eLpNorm (h t - h₀) q volume + eLpNorm (h' t - h₀) q volume)
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    simpa only [add_zero] using hh.add hh'
  have hqTrace : Tendsto (fun t => eLpNorm (h t - h' t) q volume)
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun t => ?_)
    rw [← sub_sub_sub_cancel_right (h t) (h' t) h₀]
    exact eLpNorm_sub_le (one_le_two.trans hq)
  let M := (volume (univ : Set Torus2)) ^ (1 / (2 : ℝ≥0∞).toReal - 1 / q.toReal)
  have hM : M ≠ ⊤ := by
    apply ENNReal.rpow_ne_top_of_nonneg _ (measure_ne_top _ _)
    rw [ENNReal.toReal_ofNat, ENNReal.toReal_ofReal ((by norm_num : (0 : ℝ) ≤ 2).trans hr)]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hr)
  have hbound : Tendsto (fun t => eLpNorm (h t - h' t) q volume * M)
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hqTrace (Or.inr hM)
  have h₂Trace : Tendsto (fun t => eLpNorm (h t - h' t) 2 volume)
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Eventually.of_forall fun _ => zero_le) ?_
    exact Eventually.of_forall fun _ =>
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hq (by norm_num)
  have hreal : Tendsto (fun t => (eLpNorm (h t - h' t) 2 volume).toReal)
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h₂Trace
  have hsq : Tendsto (fun t => (eLpNorm (h t - h' t) 2 volume).toReal ^ 2)
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hreal.pow 2
  apply hsq.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hmem : MemLp (h t - h' t) 2 volume :=
    ((hc t ht).memLp_top_of_hasCompactSupport (.of_compactSpace _) volume).mono_exponent le_top
  rw [hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div (2 : ℝ), ← Real.sqrt_eq_rpow]
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  rfl

end Trace

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private theorem inner_higgsCube_sub_nonneg (u v : V) :
    0 ≤ inner ℝ (higgsCube u - higgsCube v) (u - v) := by
  have hd : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * inner ℝ u v := by
    rw [← real_inner_self_eq_norm_sq (u - v), inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm v u, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have h := mul_nonneg (add_nonneg (sq_nonneg ‖u‖) (sq_nonneg ‖v‖)) (sq_nonneg ‖u - v‖)
  rw [hd] at h
  simp only [higgsCube, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  rw [real_inner_comm u v]
  nlinarith only [h, sq_nonneg (‖u‖ ^ 2 - ‖v‖ ^ 2)]

private theorem hasDerivAt_largeHiggs_difference_sq (S : YMHSetting n 𝔤 V) {r T : ℝ}
    {B C : ℝ → Torus2 → OneFormVal 𝔤} {h h' : ℝ → Torus2 → V} {h₀ : Torus2 → V}
    (hh : IsLargeHiggs S r T B C h₀ h) (hh' : IsLargeHiggs S r T B C h₀ h')
    {t : ℝ} (ht : t ∈ interior (Ioc 0 T)) (x : Torus2)
    (hA : ContDiff ℝ 1 ((B t + C t) ∘ torusProj)) :
    HasDerivAt (fun s => ‖h s x - h' s x‖ ^ 2)
      (2 * (inner ℝ (covLap (higgsAct S) (B t + C t) (h t - h' t) x) (h t x - h' t x) -
        inner ℝ (higgsCube (h t x) - higgsCube (h' t x)) (h t x - h' t x))) t := by
  have hs := interior_subset ht
  have h₂ : ContDiff ℝ 2 (h t ∘ torusProj) :=
    contDiff_torus_slice_of_contDiffOn_lift (hh.1.1.of_le (by simp)) hs
  have h₂' : ContDiff ℝ 2 (h' t ∘ torusProj) :=
    contDiff_torus_slice_of_contDiffOn_lift (hh'.1.1.of_le (by simp)) hs
  let w := h t x - h' t x
  let P := S.ρStar (backgroundCovDivergence S (B t) (C t) x)
  have hskew := S.inner_rhoStar_left (backgroundCovDivergence S (B t) (C t) x) w w
  have hzero : inner ℝ w (P w) = 0 := by
    change inner ℝ (P w) w = -inner ℝ w (P w) at hskew
    rw [real_inner_comm w (P w)] at hskew
    linarith
  have hd := (hh.1.2 t ht x).sub (hh'.1.2 t ht x)
  have hdiff : HasDerivAt (fun s => h s x - h' s x)
      (covLap (higgsAct S) (B t + C t) (h t - h' t) x - P w -
        (higgsCube (h t x) - higgsCube (h' t x))) t := by
    rw [covLap_sub_of_contDiff (higgsAct S) hA h₂ h₂', Pi.sub_apply]
    change HasDerivAt _ (_ - P (h t x - h' t x) - _) _
    rw [map_sub]
    convert hd using 1
    simp only [deterministicHiggsOperator, P]
    abel
  have hnorm := hdiff.norm_sq
  change HasDerivAt _ (2 * inner ℝ w (_ - P w - _)) t at hnorm
  rw [inner_sub_right, inner_sub_right, hzero, sub_zero,
    real_inner_comm (covLap (higgsAct S) (B t + C t) (h t - h' t) x) w,
    real_inner_comm (higgsCube (h t x) - higgsCube (h' t x)) w] at hnorm
  exact hnorm

private theorem antitoneOn_largeHiggs_difference_energy (S : YMHSetting n 𝔤 V) {r T : ℝ}
    {B C : ℝ → Torus2 → OneFormVal 𝔤} {h h' : ℝ → Torus2 → V} {h₀ : Torus2 → V}
    (hA : ∀ t ∈ Ioc 0 T, ContDiff ℝ 1 ((B t + C t) ∘ torusProj))
    (hh : IsLargeHiggs S r T B C h₀ h) (hh' : IsLargeHiggs S r T B C h₀ h') :
    AntitoneOn (fun t => ∫ x, ‖h t x - h' t x‖ ^ 2) (Ioc 0 T) := by
  let w (t : ℝ) := h t - h' t
  have hw : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => w z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ) :=
    hh.1.1.sub hh'.1.1
  have hcont := continuousOn_torus_integral (f := fun s x => ‖w s x‖ ^ 2)
    ((continuous_torus_slab_of_continuousOn_lift hw.continuousOn).norm.pow 2)
  have hd (t : ℝ) (ht : t ∈ interior (Ioc 0 T)) :
      HasDerivAt (fun s => ∫ x, ‖w s x‖ ^ 2)
        (∫ x, deriv (fun s => ‖w s x‖ ^ 2) t) t := by
    have hw₁ : ContDiffOn ℝ 1
        (fun z : ℝ × (Fin 2 → ℝ) => w z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ) :=
      hw.of_le (by simp)
    have hf : ContDiffOn ℝ 1
        (fun z : ℝ × (Fin 2 → ℝ) => ‖w z.1 (torusProj z.2)‖ ^ 2) (Ioo 0 T ×ˢ univ) :=
      (hw₁.norm_sq ℝ).mono fun _ hz => ⟨Ioo_subset_Ioc_self hz.1, hz.2⟩
    have h := hasDerivAt_torus_integral_rpow_of_contDiffOn le_rfl
      (f := fun s x => ‖w s x‖ ^ 2) hf (by rwa [interior_Ioc] at ht)
    simpa only [Real.rpow_one, sub_self, Real.rpow_zero, one_mul] using h
  change AntitoneOn (fun t => ∫ x, ‖w t x‖ ^ 2) (Ioc 0 T)
  refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 T) hcont
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  have ht' := interior_subset ht
  have hAt := hA t ht'
  have hwt : ContDiff ℝ 2 (w t ∘ torusProj) :=
    contDiff_torus_slice_of_contDiffOn_lift (hw.of_le (by simp)) ht'
  have hLap := integral_inner_covLap_nonpos (higgsAct S) S.inner_rhoStar_left hAt hwt
  have hwc := continuous_of_continuous_comp_torusProj hwt.continuous
  have hlc : Continuous (covLap (higgsAct S) (B t + C t) (w t)) := by
    apply continuous_of_continuous_comp_torusProj
    apply (contDiff_covLap_comp_torusProj (higgsAct S) (m := 0) hAt ?_).continuous
    simpa only [zero_add, one_add_one_eq_two] using hwt
  have hhc := continuous_of_continuous_comp_torusProj
    (contDiff_torus_slice_of_contDiffOn_lift hh.1.1 ht').continuous
  have hhc' := continuous_of_continuous_comp_torusProj
    (contDiff_torus_slice_of_contDiffOn_lift hh'.1.1 ht').continuous
  have hCube : Continuous (fun x => higgsCube (h t x) - higgsCube (h' t x)) :=
    (hhc.norm.pow 2 |>.smul hhc).sub (hhc'.norm.pow 2 |>.smul hhc')
  have hCube_nonneg : 0 ≤ ∫ x, inner ℝ (higgsCube (h t x) - higgsCube (h' t x)) (w t x) :=
    integral_nonneg fun x => inner_higgsCube_sub_nonneg (h t x) (h' t x)
  rw [(hd t ht).deriv]
  have hRate (x : Torus2) := (hasDerivAt_largeHiggs_difference_sq S hh hh' ht x hAt).deriv
  change (∫ x : Torus2, deriv (fun s => ‖h s x - h' s x‖ ^ 2) t) ≤ 0
  simp_rw [hRate]
  change (∫ x, 2 * (inner ℝ (covLap (higgsAct S) (B t + C t) (w t) x) (w t x) -
    inner ℝ (higgsCube (h t x) - higgsCube (h' t x)) (w t x))) ≤ 0
  rw [integral_const_mul, integral_sub (integrable_torus_of_continuous (hlc.inner hwc))
    (integrable_torus_of_continuous (hCube.inner hwc))]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr (hLap.trans hCube_nonneg))

/-- Internal (L6747–6749, L7310, L7524).
G1 (new companion). The large Higgs component of L6747–6749 is unique in the
strong-trace class: the difference has zero L² trace and nonincreasing L² norm, since the
action is skew and u ↦ |u|²u is monotone. -/
theorem largeHiggs_eqOn (S : YMHSetting n 𝔤 V) :
    ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let r := rOf ϰ
      ∀ {T : ℝ}, 0 < T → T ≤ 1 →
      ∀ {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
        {H h h' : ℝ → Torus2 → V} {H₀ : TestDual V} {h₀ : Torus2 → V},
        IsDeterministicBackground S κ T B₀ B → IsDeterministicSystemSol S T B C H H₀ →
        IsLargeHiggs S r T B C h₀ h → IsLargeHiggs S r T B C h₀ h' →
        ∀ t ∈ Ioc 0 T, h t = h' t := by
  have hsmall : ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), ϰ < 1 / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, hsmall] with ϰ hϰ hϰsmall
  have hpos : 0 < ϰ := hϰ
  have hr : 2 ≤ rOf ϰ := by
    rw [rOf, show (-128 : ℤ) = -(128 : ℤ) by rfl, zpow_neg]
    change 2 ≤ (ϰ ^ (128 : ℕ))⁻¹
    have hpow : ϰ ^ (128 : ℕ) ≤ 1 / 2 := calc
      ϰ ^ (128 : ℕ) = ϰ ^ (127 : ℕ) * ϰ := pow_succ _ _
      _ ≤ 1 * ϰ := mul_le_mul_of_nonneg_right (pow_le_one₀ hpos.le (by linarith)) hpos.le
      _ ≤ 1 / 2 := by simpa only [one_mul] using hϰsmall.le
    simpa using one_div_le_one_div_of_le (pow_pos hpos 128) hpow
  dsimp only
  intro T hT _ B₀ B C H h h' H₀ h₀ hB hC hh hh' t ht
  have hA (s : ℝ) (hs : s ∈ Ioc 0 T) : ContDiff ℝ 1 ((B s + C s) ∘ torusProj) :=
    (contDiff_torus_slice_of_contDiffOn_lift (hB.1.2.1.1.of_le (by simp)) hs).add
      (contDiff_torus_slice_of_contDiffOn_lift (hC.2.1.1.of_le (by simp)) hs)
  have hc (s : ℝ) (hs : s ∈ Ioc 0 T) : Continuous (h s - h' s) :=
    continuous_of_continuous_comp_torusProj
      (contDiff_torus_slice_of_contDiffOn_lift (f := fun t => h t - h' t)
        (hh.1.1.sub hh'.1.1) hs).continuous
  have hAnti := antitoneOn_largeHiggs_difference_energy S hA hh hh'
  have hlim := tendsto_largeHiggs_difference_energy hr hh.2.2 hh'.2.2 hc
  have : (𝓝[Ioc 0 T] (0 : ℝ)).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT hT]
    infer_instance
  have hle : (∫ x, ‖h t x - h' t x‖ ^ 2) ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht.1)] with s hs hst
    exact hAnti hs ht hst.le
  have hn : Continuous (fun x => ‖h t x - h' t x‖ ^ 2) := (hc t ht).norm.pow 2
  have hzero := le_antisymm hle (integral_nonneg fun _ => sq_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (integrable_torus_of_continuous hn)).mp hzero
  have heq := (hn.ae_eq_iff_eq (volume : Measure Torus2) continuous_zero).mp hae
  funext x
  exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff (by decide)).mp (congrFun heq x)))

end YangMillsGlobal.Proofs
