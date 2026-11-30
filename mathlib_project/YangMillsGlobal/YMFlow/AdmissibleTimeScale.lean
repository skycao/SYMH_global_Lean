/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-! # Continuity and absorption for the admissible-time bootstrap -/

public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace YangMillsGlobal

private theorem intervalIntegrable_volterraUnit_left {a b : ℝ} (hb : b < 1) :
    IntervalIntegrable (fun s : ℝ => s ^ (-b) * (1 - s) ^ (-a)) volume 0 (1 / 2) := by
  apply (intervalIntegral.intervalIntegrable_rpow' (r := -b)
    (by linarith only [hb])).mul_continuousOn
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  apply continuousOn_of_forall_continuousAt
  intro s hs
  exact (continuousAt_const.sub continuousAt_id).rpow_const
    (Or.inl (by linarith only [hs.2] : 1 - s ≠ 0))

private theorem intervalIntegrable_volterraUnit {a b : ℝ} (ha : a < 1) (hb : b < 1) :
    IntervalIntegrable (fun s : ℝ => s ^ (-b) * (1 - s) ^ (-a)) volume 0 1 := by
  apply (intervalIntegrable_volterraUnit_left hb).trans
  have h := ((intervalIntegrable_volterraUnit_left (a := b) ha).comp_sub_left 1).symm
  convert h using 1
  · ext s
    rw [sub_sub_cancel, mul_comm]
  · norm_num
  · norm_num

private theorem volterraPower_rescale {a b t s : ℝ} (ht : 0 < t) (hs : s ∈ Icc 0 1) :
    (t * s) ^ (-b) * (t - t * s) ^ (-a) =
      t ^ (-a - b) * (s ^ (-b) * (1 - s) ^ (-a)) := by
  rw [show t - t * s = t * (1 - s) by ring, Real.mul_rpow ht.le hs.1,
    Real.mul_rpow ht.le (sub_nonneg.mpr hs.2), show -a - b = -a + -b by ring, Real.rpow_add ht]
  ring

/-- Both time singularities in a power-law Volterra kernel are integrable
when their individual orders are below one. The integral scales by the
exact power of the terminal time. -/
theorem exists_volterraPower_integral {a b : ℝ} (ha : a < 1) (hb : b < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      IntervalIntegrable (fun s : ℝ => s ^ (-b) * (t - s) ^ (-a)) volume 0 t ∧
      (∫ s in 0..t, s ^ (-b) * (t - s) ^ (-a)) = C * t ^ (1 - a - b) := by
  let C := ∫ s in (0 : ℝ)..1, s ^ (-b) * (1 - s) ^ (-a)
  have hC : 0 ≤ C := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro s hs
    exact mul_nonneg (Real.rpow_nonneg hs.1 _) (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
  refine ⟨C, hC, fun t ht => ⟨?_, ?_⟩⟩
  · let f (s : ℝ) := s ^ (-b) * (t - s) ^ (-a)
    have h : IntervalIntegrable (fun s : ℝ => f (t * s)) volume 0 1 := by
      apply ((intervalIntegrable_volterraUnit ha hb).const_mul (t ^ (-a - b))).congr
      rw [uIoc_of_le zero_le_one]
      exact fun s hs => (volterraPower_rescale ht ⟨hs.1.le, hs.2⟩).symm
    apply (IntervalIntegrable.comp_mul_left_iff (f := f) (a := 0) (b := t) ht.ne').mp
    simpa only [zero_div, div_self ht.ne'] using h
  · have hscale := intervalIntegral.smul_integral_comp_mul_left
      (a := 0) (b := 1) (fun s : ℝ => s ^ (-b) * (t - s) ^ (-a)) t
    rw [mul_zero, mul_one, smul_eq_mul] at hscale
    rw [← hscale]
    have hchange : (∫ s in (0 : ℝ)..1, (t * s) ^ (-b) * (t - t * s) ^ (-a)) =
        ∫ s in (0 : ℝ)..1, t ^ (-a - b) * (s ^ (-b) * (1 - s) ^ (-a)) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      exact fun s hs => volterraPower_rescale ht hs
    rw [hchange, intervalIntegral.integral_const_mul, show 1 - a - b = 1 + (-a - b) by ring,
      Real.rpow_add ht, Real.rpow_one]
    change t * (t ^ (-a - b) * C) = C * (t * t ^ (-a - b))
    ring

/-- A Banach-valued integral dominated by the two endpoint powers has the
same time scaling. No bound on the sum of the orders is needed. -/
theorem exists_norm_volterraIntegral_le {a b : ℝ} (ha : a < 1) (hb : b < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {M t : ℝ}, 0 < t → ∀ {f : ℝ → E}, ContinuousOn f (Ioo 0 t) →
      (∀ s ∈ Ioo 0 t, ‖f s‖ ≤ M * (s ^ (-b) * (t - s) ^ (-a))) →
      IntervalIntegrable f volume 0 t ∧ ‖∫ s in 0..t, f s‖ ≤ M * C * t ^ (1 - a - b) := by
  obtain ⟨C, hC, h⟩ := exists_volterraPower_integral ha hb
  refine ⟨C, hC, ?_⟩
  intro E _ _ _ M t ht f hf hbound
  obtain ⟨hI, hEq⟩ := h t ht
  have hDom := hI.const_mul M
  have hInt : IntervalIntegrable f volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le] at hDom ⊢
    apply hDom.mono' (hf.aestronglyMeasurable measurableSet_Ioo)
    exact (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hbound)
  refine ⟨hInt, (intervalIntegral.norm_integral_le_integral_norm ht.le).trans ?_⟩
  calc
    _ ≤ ∫ s in 0..t, M * (s ^ (-b) * (t - s) ^ (-a)) :=
      intervalIntegral.integral_mono_on_of_le_Ioo ht.le hInt.norm hDom hbound
    _ = _ := by rw [intervalIntegral.integral_const_mul, hEq, mul_assoc]

/-- A weighted Volterra integral extends continuously by zero when the two
individual singularities are integrable and the total weighted power is
positive. In particular the unweighted integral can have a negative scaling
exponent, as happens for the gradient of the rough quadratic forcing. -/
theorem continuousOn_weightedVolterraIntegral_of_norm_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b c M T : ℝ} (ha : a < 1) (hb : b < 1) (hc : 0 < 1 + c - a - b) (hM : 0 ≤ M)
    {F : ℝ × ℝ → E} (hF : ContinuousOn F {p | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 ≤ T})
    (hBound : ∀ t s : ℝ, 0 < s → s < t → t ≤ T → ‖F (t, s)‖ ≤ M * (s ^ (-b) * (t - s) ^ (-a))) :
    ContinuousOn (fun t => if 0 < t then t ^ c • ∫ s in 0..t, F (t, s) else 0) (Icc 0 T) := by
  let I := Icc (0 : ℝ) T
  let γ := 1 + c - a - b
  let w (s : ℝ) := s ^ (-b) * (1 - s) ^ (-a)
  let G (t : I) (s : ℝ) := if 0 < (t : ℝ) then (t : ℝ) ^ (1 + c) • F (t, t * s) else 0
  have hw (s : ℝ) (hs : s ∈ Ioo 0 1) : 0 ≤ w s :=
    mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
  have hLt (t : ℝ) (ht : 0 < t) (s : ℝ) (hs : s ∈ Ioo 0 1) : t * s < t :=
    (mul_lt_mul_of_pos_left hs.2 ht).trans_eq (mul_one _)
  have hG (t : I) (s : ℝ) (hs : s ∈ Ioo 0 1) : ‖G t s‖ ≤ M * (t : ℝ) ^ γ * w s := by
    by_cases ht : 0 < (t : ℝ)
    · simp only [G, ite_eq_left ht, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
      calc
        _ ≤ (t : ℝ) ^ (1 + c) * (M * (((t : ℝ) * s) ^ (-b) * ((t : ℝ) - t * s) ^ (-a))) :=
          mul_le_mul_of_nonneg_left (hBound t (t * s) (mul_pos ht hs.1) (hLt t ht s hs)
            t.property.2) (Real.rpow_nonneg ht.le _)
        _ = _ := by
          rw [volterraPower_rescale ht ⟨hs.1.le, hs.2.le⟩,
            show γ = (1 + c) + (-a - b) by dsimp only [γ]; ring,
            Real.rpow_add ht (1 + c) (-a - b)]
          change _ = M * ((t : ℝ) ^ (1 + c) * (t : ℝ) ^ (-a - b)) *
            (s ^ (-b) * (1 - s) ^ (-a))
          ring
    · simp only [G, ite_eq_right ht, norm_zero]
      exact mul_nonneg (mul_nonneg hM (Real.rpow_nonneg t.property.1 _)) (hw s hs)
  have hGMeas (t : I) : AEStronglyMeasurable (G t) (volume.restrict (uIoc 0 1)) := by
    rw [uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
    by_cases ht : 0 < (t : ℝ)
    · simp only [G, ite_eq_left ht]
      have hmap : MapsTo (fun s : ℝ => ((t : ℝ), (t : ℝ) * s)) (Ioo 0 1)
          {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 ≤ T} :=
        fun s hs => ⟨mul_pos ht hs.1, hLt t ht s hs, t.property.2⟩
      exact (hF.comp (continuousOn_const.prodMk (continuousOn_const.mul continuousOn_id))
        hmap).const_smul _
    · simp only [G, ite_eq_right ht, continuousOn_const]
  have hGCont (s : ℝ) (hs : s ∈ Ioo 0 1) : Continuous (fun t : I => G t s) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    by_cases ht : 0 < (t : ℝ)
    · let J := {r : I | 0 < (r : ℝ)}
      have hopen : IsOpen J := isOpen_Ioi.preimage continuous_subtype_val
      have hpow : ContinuousOn (fun r : I => (r : ℝ) ^ (1 + c)) J := by
        intro r hr
        exact ((Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hr))).comp
          continuous_subtype_val.continuousAt).continuousWithinAt
      have huv : ContinuousOn (fun r : I => F (r, r * s)) J :=
        hF.comp ((continuous_subtype_val.prodMk (continuous_subtype_val.mul
          continuous_const)).continuousOn)
          (fun r hr => ⟨mul_pos hr hs.1, hLt r hr s hs, r.property.2⟩)
      have hh : ContinuousOn (fun r : I => G r s) J :=
        (hpow.smul huv).congr fun r hr => ite_eq_left hr
      exact hh.continuousAt (hopen.mem_nhds (show t ∈ J from ht))
    · have ht0 : (t : ℝ) = 0 := le_antisymm (le_of_not_gt ht) t.property.1
      change Tendsto (fun r : I => G r s) (𝓝 t) (𝓝 (G t s))
      rw [show G t s = 0 from ite_eq_right ht]
      apply squeeze_zero_norm (fun r => hG r s hs)
      have hh : Continuous (fun r : I => M * (r : ℝ) ^ γ * w s) :=
        (((Real.continuous_rpow_const hc.le).comp continuous_subtype_val).const_mul M).mul
          continuous_const
      have hγ : γ ≠ 0 := hc.ne'
      simpa only [ht0, Real.zero_rpow hγ, mul_zero, zero_mul] using hh.tendsto t
  have hn (s : ℝ) (hs : s ∈ Ioo 0 1) (t : I) : ‖G t s‖ ≤ M * T ^ γ * w s :=
    (hG t s hs).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow t.property.1 t.property.2 hc.le) hM) (hw s hs))
  have hC : Continuous (fun t : I => ∫ s in (0 : ℝ)..1, G t s) := by
    refine intervalIntegral.continuous_of_dominated_interval (bound := fun s => M * T ^ γ * w s)
      hGMeas ?_ ((intervalIntegrable_volterraUnit ha hb).const_mul (M * T ^ γ)) ?_
    · intro t
      filter_upwards [volume.ae_ne (1 : ℝ)] with s hs hmem
      rw [uIoc_of_le zero_le_one] at hmem
      exact hn s ⟨hmem.1, lt_of_le_of_ne hmem.2 hs⟩ t
    · filter_upwards [volume.ae_ne (1 : ℝ)] with s hs hmem
      rw [uIoc_of_le zero_le_one] at hmem
      exact hGCont s ⟨hmem.1, lt_of_le_of_ne hmem.2 hs⟩
  rw [continuousOn_iff_continuous_domRestrict]
  apply hC.congr
  intro t
  change (∫ s in (0 : ℝ)..1, G t s) =
    if 0 < (t : ℝ) then (t : ℝ) ^ c • ∫ s in 0..(t : ℝ), F (t, s) else 0
  by_cases ht : 0 < (t : ℝ)
  · simp only [G, ite_eq_left ht, intervalIntegral.integral_smul, Real.rpow_add ht, Real.rpow_one]
    have hscale := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun s : ℝ => F (t, s)) (t : ℝ)
    rw [mul_zero, mul_one] at hscale
    rw [mul_comm (t : ℝ), mul_smul, hscale]
  · simp only [G, ite_eq_right ht, intervalIntegral.integral_zero]

/-- The supremum of a continuous field over the time interval from zero
to the observation time varies continuously. The spatial carrier can also
include a finite index of derivative orders. -/
theorem continuousOn_runningSup {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {T : ℝ} {f : ℝ × X → ℝ} (hf : ContinuousOn f (Icc 0 T ×ˢ univ)) :
    ContinuousOn (fun t => sSup (f '' (Icc 0 t ×ˢ univ))) (Icc 0 T) := by
  let I := Icc (0 : ℝ) T
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let g (t : I) (q : I × X) := f (min (t : ℝ) q.1, q.2)
  have hmin : Continuous (fun p : I × (I × X) =>
      (min (p.1 : ℝ) p.2.1, p.2.2)) :=
    ((continuous_subtype_val.comp continuous_fst).min
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd)
  have hg : Continuous (Function.uncurry g) :=
    hf.comp_continuous hmin fun p => ⟨⟨le_min p.1.property.1 p.2.1.property.1,
      (min_le_left _ _).trans p.1.property.2⟩, mem_univ _⟩
  have hC := isCompact_univ.continuous_sSup (f := g) hg
  rw [continuousOn_iff_continuous_domRestrict]
  apply hC.congr
  intro t
  change sSup (g t '' (univ : Set (I × X))) = sSup (f '' (Icc 0 (t : ℝ) ×ˢ univ))
  congr 1
  ext y
  constructor
  · rintro ⟨⟨s, x⟩, _, rfl⟩
    exact ⟨(min (t : ℝ) (s : ℝ), x),
      ⟨⟨le_min t.property.1 s.property.1, min_le_left _ _⟩, mem_univ _⟩, rfl⟩
  · rintro ⟨⟨s, x⟩, hs, rfl⟩
    refine ⟨(⟨s, hs.1.1, hs.1.2.trans t.property.2⟩, x), mem_univ _, ?_⟩
    change f (min (t : ℝ) s, x) = f (s, x)
    rw [min_eq_right hs.1.2]

private theorem quadratic_cubic_bound {C M a K z : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) (ha : 0 ≤ a)
    (hsmall : a * K ≤ 1) (hz : 0 ≤ z) (hz₁ : z ≤ 2 * K) :
    C * M * (a * z ^ 2 + a ^ 2 * z ^ 3) ≤ 12 * (C * M) * a * K ^ 2 := by
  have hz2 : z ^ 2 ≤ (2 * K) ^ 2 := pow_le_pow_left₀ hz hz₁ 2
  have hz3 : z ^ 3 ≤ (2 * K) ^ 3 := pow_le_pow_left₀ hz hz₁ 3
  have hg := mul_le_mul_of_nonneg_right hsmall (mul_nonneg ha (sq_nonneg K))
  calc
    _ ≤ C * M * (a * (2 * K) ^ 2 + a ^ 2 * (2 * K) ^ 3) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hz2 ha)
        (mul_le_mul_of_nonneg_left hz3 (sq_nonneg a))) (mul_nonneg hC hM)
    _ = (C * M) * (4 * (a * K ^ 2) + 8 * (a * K * (a * K ^ 2))) := by ring
    _ ≤ (C * M) * (4 * (a * K ^ 2) + 8 * (1 * (a * K ^ 2))) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hg (by norm_num))) (mul_nonneg hC hM)
    _ = _ := by ring

/-- The continuous quadratic/cubic bootstrap used to propagate the
short-time DeTurck estimate. The final bound keeps the time at which the
inequality is applied. -/
theorem quadratic_cubic_bootstrap_on_Icc {C M K α T : ℝ}
    (hC : 0 ≤ C) (hM : 1 ≤ M) (hK : 0 < K) (hα : 0 ≤ α)
    (hsmall : (C + 1) * M * T ^ α * K ≤ 1 / 10000)
    {z : ℝ → ℝ} (hCont : ContinuousOn z (Icc 0 T)) (hInit : z 0 ≤ K)
    (hNonneg : ∀ t ∈ Icc 0 T, 0 ≤ z t)
    (hZ : ∀ t ∈ Icc 0 T,
      z t ≤ K + C * M * (t ^ α * z t ^ 2 + (t ^ α) ^ 2 * z t ^ 3)) :
    ∀ t ∈ Icc 0 T, z t < 2 * K ∧
      C * M * (t ^ α * z t ^ 2 + (t ^ α) ^ 2 * z t ^ 3) ≤ 12 * (C * M) * t ^ α * K ^ 2 := by
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hC₁ : 0 ≤ C + 1 := add_nonneg hC zero_le_one
  have hFactor : 1 ≤ (C + 1) * M := by
    simpa only [one_mul] using mul_le_mul (le_add_of_nonneg_left hC) hM zero_le_one hC₁
  have hSmall_t (t : ℝ) (ht : t ∈ Icc 0 T) :
      (C + 1) * M * t ^ α * K ≤ 1 / 10000 := by
    apply le_trans _ hsmall
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ht.1 ht.2 hα) (mul_nonneg hC₁ hM₀)) hK.le
  have hScale (t : ℝ) (ht : t ∈ Icc 0 T) : t ^ α * K ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFactor
      (Real.rpow_nonneg ht.1 α)) hK.le
    rw [one_mul] at h
    exact h.trans ((hSmall_t t ht).trans (by norm_num))
  have hCM (t : ℝ) (ht : t ∈ Icc 0 T) : C * M * t ^ α * K ≤ 1 / 10000 := by
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hM₀)
      (Real.rpow_nonneg ht.1 α)) hK.le).trans (hSmall_t t ht)
  have hImprove (t : ℝ) (ht : t ∈ Icc 0 T) (hzt : z t ≤ 2 * K) :
      z t < 2 * K := by
    have hB := quadratic_cubic_bound hC hM₀ (Real.rpow_nonneg ht.1 α)
      (hScale t ht) (hNonneg t ht) hzt
    have hEnd : 12 * (C * M) * t ^ α * K ^ 2 ≤ 12 * (1 / 10000) * K := by
      have h := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hCM t ht) hK.le) (show (0 : ℝ) ≤ 12 by norm_num)
      convert h using 1 <;> ring
    linarith only [(hZ t ht).trans (add_le_add le_rfl (hB.trans hEnd)), hK]
  intro t ht
  have hz : z t < 2 * K := by
    by_contra! h
    have hI : (2 * K : ℝ) ∈ Icc (z 0) (z t) :=
      ⟨hInit.trans (by linarith only [hK]), h⟩
    obtain ⟨s, hs, hz⟩ := intermediate_value_Icc ht.1
      (hCont.mono (Icc_subset_Icc le_rfl ht.2)) hI
    exact (hImprove s ⟨hs.1, hs.2.trans ht.2⟩ hz.le).ne hz
  exact ⟨hz, quadratic_cubic_bound hC hM₀ (Real.rpow_nonneg ht.1 α)
    (hScale t ht) (hNonneg t ht) hz.le⟩

end YangMillsGlobal

end
