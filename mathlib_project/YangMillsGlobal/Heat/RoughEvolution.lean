/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.PositiveTimeRegularity
public import YangMillsGlobal.Frozen.Analysis.NegHolderSpace
import YangMillsGlobal.Gauge.GaugeActionApproximation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.MetricSpace.Contracting

/-! # Singular Volterra estimates for rough heat evolution -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

private noncomputable def unitVolterraWeight (a b : ℝ) (r : ℝ) : ℝ :=
  (1 - r) ^ (-a) * r ^ (-b)

private theorem unitVolterraWeight_nonneg (a b : ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    0 ≤ unitVolterraWeight a b r :=
  mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hr.2) _) (Real.rpow_nonneg hr.1 _)

private theorem continuousOn_unitVolterraWeight (a b : ℝ) :
    ContinuousOn (unitVolterraWeight a b) (Ioo (0 : ℝ) 1) := by
  have hDelay : ContinuousOn (fun r : ℝ => 1 - r) (Ioo (0 : ℝ) 1) :=
    continuousOn_const.sub continuousOn_id
  have hElapsed : ContinuousOn (fun r : ℝ => r) (Ioo (0 : ℝ) 1) := continuousOn_id
  exact (hDelay.rpow_const
    (fun _ hr => Or.inl (sub_pos.mpr hr.2).ne')).mul
    (hElapsed.rpow_const (fun _ hr => Or.inl hr.1.ne'))

private theorem aestronglyMeasurable_restrict_Ioc_of_continuousOn_Ioo
    {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {a b : ℝ}
    (hf : ContinuousOn f (Ioo a b)) :
    AEStronglyMeasurable f (volume.restrict (Ioc a b)) := by
  rw [← restrict_Ioo_eq_restrict_Ioc]
  exact hf.aestronglyMeasurable measurableSet_Ioo

private theorem intervalIntegrable_unitVolterraWeight {a b : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hb₀ : 0 ≤ b) (hb₁ : b < 1) :
    IntervalIntegrable (unitVolterraWeight a b) volume 0 1 := by
  let m : ℝ := 1 / 2
  have hm₀ : 0 < m := by norm_num [m]
  have hm₁ : m < 1 := by norm_num [m]
  have hHalf : 1 - m = m := by norm_num [m]
  have hLeftDom := (intervalIntegral.intervalIntegrable_rpow' (r := -b)
    (a := 0) (b := m) (by linarith only [hb₁])).const_mul (m ^ (-a))
  have hRightDom : IntervalIntegrable (fun r => m ^ (-b) * (1 - r) ^ (-a)) volume m 1 := by
    simpa only [sub_zero, sub_sub_cancel] using
      ((intervalIntegral.intervalIntegrable_rpow' (r := -a)
        (a := 0) (b := 1 - m) (by linarith only [ha₁])).comp_sub_left 1).symm.const_mul (m ^ (-b))
  have hCont := continuousOn_unitVolterraWeight a b
  have hL : IntervalIntegrable (unitVolterraWeight a b) volume 0 m := by
    refine hLeftDom.mono_fun' ?_ ?_
    · rw [uIoc_of_le hm₀.le]
      exact aestronglyMeasurable_restrict_Ioc_of_continuousOn_Ioo
        (hCont.mono (Ioo_subset_Ioo_right hm₁.le))
    · rw [uIoc_of_le hm₀.le]
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 m) measurableSet_Ioc] with r hr
      have hr₁ := hr.2.trans hm₁.le
      rw [Real.norm_of_nonneg (unitVolterraWeight_nonneg a b ⟨hr.1.le, hr₁⟩), unitVolterraWeight]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hm₀
        (hHalf ▸ sub_le_sub_left hr.2 1) (neg_nonpos.mpr ha₀))
        (Real.rpow_nonneg hr.1.le _)
  have hR : IntervalIntegrable (unitVolterraWeight a b) volume m 1 := by
    refine hRightDom.mono_fun' ?_ ?_
    · rw [uIoc_of_le hm₁.le]
      exact aestronglyMeasurable_restrict_Ioc_of_continuousOn_Ioo
        (hCont.mono (Ioo_subset_Ioo_left hm₀.le))
    · rw [uIoc_of_le hm₁.le]
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc m 1) measurableSet_Ioc] with r hr
      have hr₀ := hm₀.trans hr.1
      rw [Real.norm_of_nonneg (unitVolterraWeight_nonneg a b ⟨hr₀.le, hr.2⟩), unitVolterraWeight]
      calc
        _ ≤ (1 - r) ^ (-a) * m ^ (-b) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hm₀ hr.1.le (neg_nonpos.mpr hb₀))
          (Real.rpow_nonneg (sub_nonneg.mpr hr.2) _)
        _ = _ := mul_comm _ _
  exact hL.trans hR

/-- The finite integral of the rescaled time kernel with two integrable
power singularities. -/
@[expose] noncomputable def roughVolterraConstant (a b : ℝ) : ℝ :=
  ∫ r in Ioo (0 : ℝ) 1, (1 - r) ^ (-a) * r ^ (-b)

theorem roughVolterraConstant_nonneg (a b : ℝ) : 0 ≤ roughVolterraConstant a b := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (0 : ℝ) 1) measurableSet_Ioo] with r hr
  exact unitVolterraWeight_nonneg a b (Ioo_subset_Icc_self hr)

section Volterra

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- The unweighted Volterra integral with the instantaneous scalar or
differentiated heat propagator (K). -/
@[expose] noncomputable def roughHeatVolterraIntegral (K : ℝ → X →L[ℝ] X)
    (f : ℝ → X) (t : ℝ) : X :=
  ∫ r in 0..t, K (t - r) (f r)

omit [CompleteSpace X] in
@[simp] theorem roughHeatVolterraIntegral_zero (K : ℝ → X →L[ℝ] X) (f : ℝ → X) :
    roughHeatVolterraIntegral K f 0 = 0 := by simp [roughHeatVolterraIntegral]

private noncomputable def normalizedVolterraIntegrand (K : ℝ → X →L[ℝ] X)
    (f : ℝ → X) (t s : ℝ) : X :=
  t • K (t * (1 - s)) (f (t * s))

omit [CompleteSpace X] in
private theorem roughHeatVolterraIntegral_eq_normalized (K : ℝ → X →L[ℝ] X)
    (f : ℝ → X) (t : ℝ) :
    roughHeatVolterraIntegral K f t =
      ∫ s in Ioo (0 : ℝ) 1, normalizedVolterraIntegrand K f t s := by
  have h := intervalIntegral.smul_integral_comp_mul_left
    (a := 0) (b := 1) (fun r => K (t - r) (f r)) t
  simpa only [roughHeatVolterraIntegral, normalizedVolterraIntegrand, mul_zero, mul_one,
    mul_sub, integral_smul,
    intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
    restrict_Ioo_eq_restrict_Ioc] using h.symm

omit [CompleteSpace X] in
private theorem normalizedVolterraIntegrand_bound
    (K : ℝ → X →L[ℝ] X) (f : ℝ → X) {a b C M T : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hK : ∀ r, 0 < r → ‖K r‖ ≤ C * r ^ (-a))
    (hf : ∀ r ∈ Ioc 0 T, ‖f r‖ ≤ M * r ^ (-b))
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Ioo (0 : ℝ) 1) :
    ‖normalizedVolterraIntegrand K f t s‖ ≤ C * M * t ^ (1 - a - b) * unitVolterraWeight a b s := by
  rcases ht.1.eq_or_lt with h₀ | ht₀
  · subst t
    rw [normalizedVolterraIntegrand, zero_smul, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC hM) (Real.rpow_nonneg le_rfl _))
      (unitVolterraWeight_nonneg a b (Ioo_subset_Icc_self hs))
  have hLeft : 0 < t * (1 - s) := mul_pos ht₀ (sub_pos.mpr hs.2)
  have hRight : t * s ∈ Ioc 0 T :=
    ⟨mul_pos ht₀ hs.1, (mul_le_of_le_one_right ht₀.le hs.2.le).trans ht.2⟩
  have hPower : t * (t ^ (-a) * t ^ (-b)) = t ^ (1 - a - b) := by
    conv_lhs => lhs; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht₀, ← Real.rpow_add ht₀]
    congr 1
    ring
  rw [normalizedVolterraIntegrand, norm_smul, Real.norm_of_nonneg ht₀.le]
  calc
    _ ≤ t * (‖K (t * (1 - s))‖ * ‖f (t * s)‖) :=
      mul_le_mul_of_nonneg_left ((K _).le_opNorm _) ht₀.le
    _ ≤ t * ((C * (t * (1 - s)) ^ (-a)) * (M * (t * s) ^ (-b))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (hK _ hLeft) (hf _ hRight) (norm_nonneg _)
          (mul_nonneg hC (Real.rpow_nonneg hLeft.le _))) ht₀.le
    _ = _ := by
      rw [Real.mul_rpow ht₀.le (sub_nonneg.mpr hs.2.le),
        Real.mul_rpow ht₀.le hs.1.le, unitVolterraWeight, ← hPower]
      ring

omit [CompleteSpace X] in
private theorem continuousOn_normalizedVolterraIntegrand_positive
    (K : ℝ → X →L[ℝ] X) (f : ℝ → X) {T : ℝ}
    (hK : Continuous (fun p : Ioi (0 : ℝ) × X => K p.1 p.2))
    (hf : ContinuousOn f (Ioc 0 T)) :
    ContinuousOn (fun p : ℝ × ℝ => normalizedVolterraIntegrand K f p.1 p.2)
      (Ioc 0 T ×ˢ Ioo (0 : ℝ) 1) := by
  let I := Ioc (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1
  let delay (p : I) : Ioi (0 : ℝ) :=
    ⟨p.1.1 * (1 - p.1.2), mul_pos p.2.1.1 (sub_pos.mpr p.2.2.2)⟩
  let elapsed (p : I) : Ioc (0 : ℝ) T :=
    ⟨p.1.1 * p.1.2, mul_pos p.2.1.1 p.2.2.1,
      (mul_le_of_le_one_right p.2.1.1.le p.2.2.2.le).trans p.2.1.2⟩
  have h₁ : Continuous (fun p : I => p.1.1) := continuous_fst.comp continuous_subtype_val
  have h₂ : Continuous (fun p : I => p.1.2) := continuous_snd.comp continuous_subtype_val
  have hd : Continuous delay := (h₁.mul (continuous_const.sub h₂)).subtype_mk _
  have he : Continuous elapsed := (h₁.mul h₂).subtype_mk _
  have hb : Continuous (fun p : I => f (elapsed p)) :=
    (continuousOn_iff_continuous_domRestrict.mp hf).comp he
  exact continuousOn_iff_continuous_domRestrict.mpr (h₁.smul (hK.comp (hd.prodMk hb)))

omit [CompleteSpace X] in
private theorem continuousOn_normalizedVolterraIntegrand_time
    (K : ℝ → X →L[ℝ] X) (f : ℝ → X) {a b C M T : ℝ}
    (hK : Continuous (fun p : Ioi (0 : ℝ) × X => K p.1 p.2))
    (hf : ContinuousOn f (Ioc 0 T)) (hC : 0 ≤ C) (hM : 0 ≤ M) (hab : a + b < 1)
    (hBoundK : ∀ r, 0 < r → ‖K r‖ ≤ C * r ^ (-a))
    (hBoundF : ∀ r ∈ Ioc 0 T, ‖f r‖ ≤ M * r ^ (-b))
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (fun t => normalizedVolterraIntegrand K f t s) (Icc 0 T) := by
  have hPos := (continuousOn_normalizedVolterraIntegrand_positive K f hK hf).comp
    (continuous_id.prodMk (continuous_const (y := s))).continuousOn
    (fun t (ht : t ∈ Ioc 0 T) => ⟨ht, hs⟩)
  intro t ht
  rcases ht.1.eq_or_lt with h₀ | ht₀
  · subst t
    have hExp : 0 < 1 - a - b := by linarith only [hab]
    have hB : Continuous (fun t : ℝ => C * M * t ^ (1 - a - b) * unitVolterraWeight a b s) :=
      (continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr hExp.le))).mul_const _
    have hB₀ : C * M * (0 : ℝ) ^ (1 - a - b) * unitVolterraWeight a b s = 0 := by
      simp only [Real.zero_rpow hExp.ne', mul_zero, zero_mul]
    rw [ContinuousWithinAt, show normalizedVolterraIntegrand K f 0 s = 0 from zero_smul _ _]
    refine squeeze_zero_norm'
      (a := fun t => C * M * t ^ (1 - a - b) * unitVolterraWeight a b s)
      (eventually_mem_nhdsWithin.mono fun t ht => ?_) ?_
    · exact normalizedVolterraIntegrand_bound K f hC hM hBoundK hBoundF ht hs
    · have hLim := hB.continuousWithinAt (s := Icc 0 T) (x := (0 : ℝ))
      simpa only [ContinuousWithinAt, hB₀] using hLim
  · have hOpen : Ioi (0 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds ht₀
    apply (continuousWithinAt_inter hOpen).mp
    have hMem : t ∈ Ioc 0 T := ⟨ht₀, ht.2⟩
    exact (hPos t hMem).mono fun _ hr => ⟨hr.2, hr.1.2⟩

omit [CompleteSpace X] in
/-- A Volterra term with delay exponent (a) and source exponent (b)
extends continuously to zero when (a+b<1). Its unweighted norm is bounded
by the exact rescaled power (t^{1-a-b}). -/
theorem continuousOn_norm_roughHeatVolterraIntegral
    (K : ℝ → X →L[ℝ] X) (f : ℝ → X) {a b C M T : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < 1) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hK : Continuous (fun p : Ioi (0 : ℝ) × X => K p.1 p.2))
    (hf : ContinuousOn f (Ioc 0 T))
    (hBoundK : ∀ r, 0 < r → ‖K r‖ ≤ C * r ^ (-a))
    (hBoundF : ∀ r ∈ Ioc 0 T, ‖f r‖ ≤ M * r ^ (-b)) :
    ContinuousOn (roughHeatVolterraIntegral K f) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, IntervalIntegrable (fun r => K (t - r) (f r)) volume 0 t ∧
        ‖roughHeatVolterraIntegral K f t‖ ≤
          C * M * t ^ (1 - a - b) * roughVolterraConstant a b := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 1)
  let F (t s : ℝ) := normalizedVolterraIntegrand K f t s
  have hExp : 0 < 1 - a - b := by linarith only [hab]
  have hβ : Integrable (unitVolterraWeight a b) μ := by
    have h := (intervalIntegrable_iff.mp (intervalIntegrable_unitVolterraWeight ha
      (by linarith only [hab, hb]) hb (by linarith only [hab, ha])))
    rwa [uIoc_of_le zero_le_one, IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc] at h
  have hMem : ∀ᵐ s ∂μ, s ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hMeas (t : ℝ) (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (F t) μ := by
    rcases ht.1.eq_or_lt with h₀ | ht₀
    · subst t
      have hZ : F 0 = fun _ => 0 := funext fun _ => zero_smul _ _
      rw [hZ]
      exact aestronglyMeasurable_const
    · have h := (continuousOn_normalizedVolterraIntegrand_positive K f hK hf).comp
        (continuous_const.prodMk continuous_id).continuousOn
        (fun r (hr : r ∈ Ioo (0 : ℝ) 1) => ⟨⟨ht₀, ht.2⟩, hr⟩)
      exact h.aestronglyMeasurable measurableSet_Ioo
  have hBound (t : ℝ) (ht : t ∈ Icc 0 T) :
      ∀ᵐ s ∂μ, ‖F t s‖ ≤ (C * M * t ^ (1 - a - b)) * unitVolterraWeight a b s :=
    hMem.mono (fun _ hs => normalizedVolterraIntegrand_bound K f hC hM hBoundK hBoundF ht hs)
  constructor
  · have hCont : ContinuousOn (fun t => ∫ s, F t s ∂μ) (Icc 0 T) := by
      refine MeasureTheory.continuousOn_of_dominated hMeas ?_
        (hβ.const_mul (C * M * T ^ (1 - a - b))) (hMem.mono
          (fun _ hs => continuousOn_normalizedVolterraIntegrand_time
            K f hK hf hC hM hab hBoundK hBoundF hs))
      intro t ht
      filter_upwards [hBound t ht, hMem] with s hs hs₀
      exact hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ht.1 ht.2 hExp.le) (mul_nonneg hC hM))
        (unitVolterraWeight_nonneg a b (Ioo_subset_Icc_self hs₀)))
    exact hCont.congr fun t _ => roughHeatVolterraIntegral_eq_normalized K f t
  · intro t ht
    have hβt := hβ.const_mul (C * M * t ^ (1 - a - b))
    constructor
    · rcases ht.1.eq_or_lt with h₀ | ht₀
      · subst t
        exact IntervalIntegrable.refl
      · have hInt : IntervalIntegrable (F t) volume 0 1 := by
          rw [intervalIntegrable_iff, uIoc_of_le zero_le_one, IntegrableOn,
            ← restrict_Ioo_eq_restrict_Ioc]
          exact hβt.mono' (hMeas t ht) (hBound t ht)
        have h := (hInt.smul t⁻¹).comp_mul_left (c := t⁻¹)
        have hEq (r : ℝ) : t⁻¹ • F t (t⁻¹ * r) = K (t - r) (f r) := by
          change t⁻¹ • (t • K (t * (1 - t⁻¹ * r)) (f (t * (t⁻¹ * r)))) = _
          rw [smul_smul, inv_mul_cancel₀ ht₀.ne', one_smul, mul_sub, mul_one,
            ← mul_assoc, mul_inv_cancel₀ ht₀.ne', one_mul]
        simpa only [zero_div, div_inv_eq_mul, one_mul, zero_mul, Pi.smul_apply, hEq] using h
    · rw [roughHeatVolterraIntegral_eq_normalized]
      change ‖∫ s, F t s ∂μ‖ ≤ _
      exact (MeasureTheory.norm_integral_le_of_norm_le hβt (hBound t ht)).trans_eq
        (integral_const_mul _ _)

end Volterra

section WeightedPath

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Recover the actual positive-time path from a compact-slab path
weighted by (t^{γ}). -/
@[expose] noncomputable def roughHeatUnweight {T : ℝ} (hT : 0 ≤ T) (γ : ℝ)
    (u : C(Icc (0 : ℝ) T, X)) (t : ℝ) : X :=
  t ^ (-γ) • IccExtend hT u t

omit [CompleteSpace X] in
private theorem continuousOn_roughHeatUnweight {T : ℝ} (hT : 0 ≤ T) (γ : ℝ)
    (u : C(Icc (0 : ℝ) T, X)) :
    ContinuousOn (roughHeatUnweight hT γ u) (Ioc 0 T) := by
  have ht : ContinuousOn (fun s : ℝ => s ^ (-γ)) (Ioc 0 T) :=
    continuousOn_id.rpow_const (fun _ hs => Or.inl hs.1.ne')
  exact ht.smul (u.continuous.Icc_extend' (h := hT)).continuousOn

omit [CompleteSpace X] in
private theorem coeff_roughHeatUnweight_bound {T γ b M : ℝ} (hT : 0 ≤ T)
    (hM : 0 ≤ M) (P : ℝ → X →L[ℝ] X)
    (hP : ∀ s ∈ Ioc 0 T, ‖P s‖ ≤ M * s ^ (-b))
    (u : C(Icc (0 : ℝ) T, X)) (s : ℝ) (hs : s ∈ Ioc 0 T) :
    ‖P s (roughHeatUnweight hT γ u s)‖ ≤ (M * ‖u‖) * s ^ (-(b + γ)) := by
  have hU : ‖IccExtend hT u s‖ ≤ ‖u‖ := u.norm_coe_le_norm (projIcc 0 T hT s)
  have hsγ := Real.rpow_nonneg hs.1.le (-γ)
  have hActual : ‖roughHeatUnweight hT γ u s‖ ≤ s ^ (-γ) * ‖u‖ := by
    rw [roughHeatUnweight, norm_smul, Real.norm_of_nonneg hsγ]
    exact mul_le_mul_of_nonneg_left hU hsγ
  calc
    _ ≤ ‖P s‖ * ‖roughHeatUnweight hT γ u s‖ := (P s).le_opNorm _
    _ ≤ (M * s ^ (-b)) * (s ^ (-γ) * ‖u‖) :=
      mul_le_mul (hP s hs) hActual (norm_nonneg _) (mul_nonneg hM (Real.rpow_nonneg hs.1.le _))
    _ = _ := by rw [neg_add, Real.rpow_add hs.1]; ring

omit [CompleteSpace X] in
/-- Construct the bounded linear Volterra contribution to the weighted
rough heat path, including its continuous extension across time zero. -/
theorem exists_roughHeatWeightedVolterraCLM
    {T γ a b C M : ℝ} (hT : 0 ≤ T)
    (hγ : 0 ≤ γ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + (b + γ) < 1)
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (K P : ℝ → X →L[ℝ] X)
    (hK : Continuous (fun p : Ioi (0 : ℝ) × X => K p.1 p.2))
    (hP : ContinuousOn P (Ioc 0 T))
    (hNormK : ∀ r, 0 < r → ‖K r‖ ≤ C * r ^ (-a))
    (hNormP : ∀ s ∈ Ioc 0 T, ‖P s‖ ≤ M * s ^ (-b)) :
    ∃ A : C(Icc (0 : ℝ) T, X) →L[ℝ] C(Icc (0 : ℝ) T, X),
      ‖A‖ ≤ C * M * roughVolterraConstant a (b + γ) * T ^ (1 - a - b) ∧
      ∀ u t, A u t =
        (t : ℝ) ^ γ • roughHeatVolterraIntegral K
          (fun s => P s (roughHeatUnweight hT γ u s)) t := by
  let G (u : C(Icc (0 : ℝ) T, X)) (s : ℝ) := P s (roughHeatUnweight hT γ u s)
  have hEst (u : C(Icc (0 : ℝ) T, X)) :=
    continuousOn_norm_roughHeatVolterraIntegral K (G u) ha (add_nonneg hb hγ) hab hC
      (mul_nonneg hM (norm_nonneg u)) hK (hP.clm_apply (continuousOn_roughHeatUnweight hT γ u))
      hNormK (coeff_roughHeatUnweight_bound hT hM P hNormP u)
  let D := C * M * roughVolterraConstant a (b + γ) * T ^ (1 - a - b)
  have hD : 0 ≤ D := mul_nonneg
    (mul_nonneg (mul_nonneg hC hM) (roughVolterraConstant_nonneg _ _)) (Real.rpow_nonneg hT _)
  let W (u : C(Icc (0 : ℝ) T, X)) : C(Icc (0 : ℝ) T, X) :=
    ⟨fun t => (t : ℝ) ^ γ • roughHeatVolterraIntegral K (G u) t,
      (continuous_subtype_val.rpow_const (fun _ => Or.inr hγ)).smul
        (continuousOn_iff_continuous_domRestrict.mp (hEst u).1)⟩
  have hGa (u v : C(Icc (0 : ℝ) T, X)) (s : ℝ) : G (u + v) s = G u s + G v s := by
    simp only [G, roughHeatUnweight, IccExtend, Function.comp_apply, ContinuousMap.add_apply,
      smul_add, map_add]
  have hGs (r : ℝ) (u : C(Icc (0 : ℝ) T, X)) (s : ℝ) :
      G (r • u) s = r • G u s := by
    simp only [G, roughHeatUnweight, IccExtend, Function.comp_apply, ContinuousMap.smul_apply,
      smul_comm (s ^ (-γ)) r, map_smul]
  let L : C(Icc (0 : ℝ) T, X) →ₗ[ℝ] C(Icc (0 : ℝ) T, X) :=
    { toFun := W
      map_add' := fun u v => by
        apply ContinuousMap.ext
        intro t
        change (t : ℝ) ^ γ • roughHeatVolterraIntegral K (G (u + v)) t =
          (t : ℝ) ^ γ • roughHeatVolterraIntegral K (G u) t +
            (t : ℝ) ^ γ • roughHeatVolterraIntegral K (G v) t
        simp only [roughHeatVolterraIntegral, hGa, map_add,
          intervalIntegral.integral_add ((hEst u).2 t t.property).1 ((hEst v).2 t t.property).1,
          smul_add]
      map_smul' := fun r u => by
        apply ContinuousMap.ext
        intro t
        change (t : ℝ) ^ γ • roughHeatVolterraIntegral K (G (r • u)) t =
          r • (t : ℝ) ^ γ • roughHeatVolterraIntegral K (G u) t
        simp only [roughHeatVolterraIntegral, hGs, map_smul, intervalIntegral.integral_smul,
          smul_comm ((t : ℝ) ^ γ) r] }
  have hL (u : C(Icc (0 : ℝ) T, X)) : ‖L u‖ ≤ D * ‖u‖ := by
    refine (ContinuousMap.norm_le _ (mul_nonneg hD (norm_nonneg u))).mpr fun t => ?_
    change ‖(t : ℝ) ^ γ • roughHeatVolterraIntegral K (G u) t‖ ≤ _
    rcases t.property.1.eq_or_lt with h₀ | ht₀
    · rw [← h₀, roughHeatVolterraIntegral_zero, smul_zero, norm_zero]
      exact mul_nonneg hD (norm_nonneg u)
    · have hPower : (t : ℝ) ^ γ * (t : ℝ) ^ (1 - a - (b + γ)) =
          (t : ℝ) ^ (1 - a - b) := by
        rw [← Real.rpow_add ht₀]
        congr 1
        ring
      have htγ := Real.rpow_nonneg ht₀.le γ
      rw [norm_smul, Real.norm_of_nonneg htγ]
      calc
        _ ≤ (t : ℝ) ^ γ * (C * (M * ‖u‖) * (t : ℝ) ^ (1 - a - (b + γ)) *
            roughVolterraConstant a (b + γ)) :=
          mul_le_mul_of_nonneg_left ((hEst u).2 t t.property).2 htγ
        _ = (C * M * roughVolterraConstant a (b + γ)) *
            ((t : ℝ) ^ γ * (t : ℝ) ^ (1 - a - (b + γ))) * ‖u‖ := by ring
        _ ≤ _ := by
          rw [hPower]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow ht₀.le t.property.2 (by linarith only [hab, hγ]))
            (mul_nonneg (mul_nonneg hC hM) (roughVolterraConstant_nonneg _ _))) (norm_nonneg u)
  exact ⟨L.mkContinuous D hL, L.mkContinuous_norm_le hD hL, fun _ _ => rfl⟩

/-- Every positive horizon contains a positive slab on which the weighted
Volterra operator bound is at most one half. -/
theorem exists_short_roughHeatSlab {ι : Type*} [Fintype ι] {T γ : ℝ}
    (hT : 0 < T) (hγ : 0 ≤ γ) (a b C M : ι → ℝ)
    (hab : ∀ i, a i + (b i + γ) < 1) :
    ∃ τ ∈ Ioc 0 T,
      (∑ i, C i * M i * roughVolterraConstant (a i) (b i + γ) * τ ^ (1 - a i - b i)) ≤ 1 / 2 := by
  classical
  let N (τ : ℝ) := ∑ i, C i * M i * roughVolterraConstant (a i) (b i + γ) *
    τ ^ (1 - a i - b i)
  have hp (i : ι) : 0 < 1 - a i - b i := by linarith only [hab i, hγ]
  have hcont : Continuous N :=
    continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr (hp i).le))
  have hN : N 0 = 0 := by simp only [N, Real.zero_rpow (hp _).ne', mul_zero, Finset.sum_const_zero]
  have hSmall : {τ | N τ < 1 / 2} ∈ 𝓝 (0 : ℝ) := by
    change N ⁻¹' Iio (1 / 2 : ℝ) ∈ 𝓝 (0 : ℝ)
    apply hcont.continuousAt
    rw [hN]
    exact Iio_mem_nhds (by norm_num)
  obtain ⟨ε, hε, hB⟩ := Metric.mem_nhds_iff.mp hSmall
  let τ := min (ε / 2) T
  have hτ : 0 < τ := lt_min (half_pos hε) hT
  have hmin : τ ≤ ε / 2 := min_le_left _ _
  have hball : τ ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ]
    linarith only [hmin, hε]
  exact ⟨τ, ⟨hτ, min_le_right _ _⟩, (show N τ < 1 / 2 from hB hball).le⟩

/-- A short slab of the weighted mild equation has a unique path for every
weighted free term. The unweighted correction extends continuously to zero
and vanishes there. -/
theorem existsUnique_roughHeatWeightedMild {ι : Type*} [Fintype ι]
    {T γ : ℝ} (hT : 0 ≤ T) (hγ : 0 ≤ γ)
    (K P : ι → ℝ → X →L[ℝ] X) (a b C M : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hab : ∀ i, a i + (b i + γ) < 1) (hC : ∀ i, 0 ≤ C i) (hM : ∀ i, 0 ≤ M i)
    (hK : ∀ i, Continuous (fun p : Ioi (0 : ℝ) × X => K i p.1 p.2))
    (hP : ∀ i, ContinuousOn (P i) (Ioc 0 T))
    (hNormK : ∀ i r, 0 < r → ‖K i r‖ ≤ C i * r ^ (-a i))
    (hNormP : ∀ i s, s ∈ Ioc 0 T → ‖P i s‖ ≤ M i * s ^ (-b i))
    (hShort : (∑ i, C i * M i * roughVolterraConstant (a i) (b i + γ) * T ^ (1 - a i - b i))
      ≤ 1 / 2)
    (F : C(Icc (0 : ℝ) T, X)) :
    ∃! u : C(Icc (0 : ℝ) T, X),
      u ⟨0, le_rfl, hT⟩ = F ⟨0, le_rfl, hT⟩ ∧
        (∀ t, u t = F t + ∑ i, (t : ℝ) ^ γ • roughHeatVolterraIntegral (K i)
          (fun s => P i s (roughHeatUnweight hT γ u s)) t) ∧
        ∃ R : C(Icc (0 : ℝ) T, X), R ⟨0, le_rfl, hT⟩ = 0 ∧
          ∀ (t : Icc (0 : ℝ) T), 0 < (t : ℝ) →
            roughHeatUnweight hT γ u t = (t : ℝ) ^ (-γ) • F t + R t := by
  classical
  choose A hA eA using fun i => exists_roughHeatWeightedVolterraCLM hT hγ (ha i) (hb i)
    (hab i) (hC i) (hM i) (K i) (P i) (hK i) (hP i) (hNormK i) (hNormP i)
  let L := ∑ i, A i
  have hL : ‖L‖ ≤ 1 / 2 :=
    (norm_sum_le Finset.univ A).trans ((Finset.sum_le_sum fun i _ => hA i).trans hShort)
  let Φ (u : C(Icc (0 : ℝ) T, X)) := F + L u
  have hΦ : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hDiff : Φ u - Φ v = L (u - v) := by
      dsimp only [Φ]
      rw [map_sub]
      abel
    rw [hDiff]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  have hEval (u : C(Icc (0 : ℝ) T, X)) (t : Icc (0 : ℝ) T) :
      Φ u t = F t + ∑ i, (t : ℝ) ^ γ • roughHeatVolterraIntegral (K i)
        (fun s => P i s (roughHeatUnweight hT γ u s)) t := by
    simp only [Φ, L, ContinuousMap.add_apply, sum_apply, ContinuousMap.sum_apply, eA]
  let u := hΦ.fixedPoint Φ
  have hEq (t : Icc (0 : ℝ) T) : u t = F t +
      ∑ i, (t : ℝ) ^ γ • roughHeatVolterraIntegral (K i)
        (fun s => P i s (roughHeatUnweight hT γ u s)) t := by
    rw [← hEval]
    exact congrArg (fun v : C(Icc (0 : ℝ) T, X) => v t) hΦ.fixedPoint_isFixedPt.symm
  have hInit : u ⟨0, le_rfl, hT⟩ = F ⟨0, le_rfl, hT⟩ := by
    simpa only [roughHeatVolterraIntegral_zero, smul_zero, Finset.sum_const_zero, add_zero] using
      hEq ⟨0, le_rfl, hT⟩
  let G (i : ι) (s : ℝ) := P i s (roughHeatUnweight hT γ u s)
  have hCont (i : ι) : ContinuousOn (roughHeatVolterraIntegral (K i) (G i)) (Icc 0 T) :=
    (continuousOn_norm_roughHeatVolterraIntegral (K i) (G i) (ha i)
      (add_nonneg (hb i) hγ) (hab i) (hC i) (mul_nonneg (hM i) (norm_nonneg u)) (hK i)
      ((hP i).clm_apply (continuousOn_roughHeatUnweight hT γ u)) (hNormK i)
      (coeff_roughHeatUnweight_bound hT (hM i) (P i) (hNormP i) u)).1
  let R₀ (i : ι) : C(Icc (0 : ℝ) T, X) :=
    ⟨fun t => roughHeatVolterraIntegral (K i) (G i) t,
      continuousOn_iff_continuous_domRestrict.mp (hCont i)⟩
  let R := ∑ i, R₀ i
  have hR_eval (t : Icc (0 : ℝ) T) : R t = ∑ i, roughHeatVolterraIntegral (K i) (G i) t := by
    simp only [R, ContinuousMap.sum_apply]
    rfl
  have hR₀ : R ⟨0, le_rfl, hT⟩ = 0 := by
    simp only [hR_eval, roughHeatVolterraIntegral_zero, Finset.sum_const_zero]
  refine ⟨u, ⟨hInit, hEq, R, hR₀, ?_⟩, fun v hv => ?_⟩
  · intro t ht
    rw [roughHeatUnweight, IccExtend_of_mem hT u t.property, hEq t, smul_add, Finset.smul_sum]
    simp only [smul_smul, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, one_smul, hR_eval, G]
  · apply hΦ.fixedPoint_unique
    apply ContinuousMap.ext
    intro t
    rw [hEval, ← hv.2.1 t]

end WeightedPath

section TorusHeat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private noncomputable def roughDivergenceHeatKernel (i : Option (Fin 2)) (r : ℝ) :
    C(Torus2, E) →L[ℝ] C(Torus2, E) :=
  i.elim (flatHeatEvolution (Real.toNNReal r)) (fun j => flatHeatEvolutionPartial j r)

private theorem continuous_roughDivergenceHeatKernel_apply (i : Option (Fin 2)) :
    Continuous (fun p : Ioi (0 : ℝ) × C(Torus2, E) => roughDivergenceHeatKernel i p.1 p.2) := by
  cases i with
  | none =>
    exact continuous_flatHeatEvolution_apply.comp
      ((continuous_real_toNNReal.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        continuous_snd)
  | some j => exact continuous_flatHeatEvolutionPartial_apply j

private theorem exists_norm_roughDivergenceHeatKernel_le (i : Option (Fin 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 < r →
      ‖roughDivergenceHeatKernel (E := E) i r‖ ≤ C * r ^ (-(i.elim 0 fun _ => 1 / 2 : ℝ)) := by
  cases i with
  | none =>
    refine ⟨1, zero_le_one, fun r _ => ?_⟩
    simpa only [roughDivergenceHeatKernel, Option.elim_none, neg_zero, Real.rpow_zero, mul_one]
      using norm_flatHeatEvolution_le_one (E := E) (Real.toNNReal r)
  | some j => exact exists_norm_flatHeatEvolutionPartial_le (E := E) j

/-- The flat semigroup and its first spatial derivatives give the actual
short-time divergence-form Volterra equation with singular connection and
potential operators acting on continuous torus fields. -/
theorem exists_short_roughDivergenceHeatWeightedMild
    {κ δ T C : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T)
    (hδ : 0 ≤ δ) (hδκ : δ + κ / 2 < 1) (hC : 0 ≤ C)
    (B : Fin 2 → ℝ → C(Torus2, E) →L[ℝ] C(Torus2, E))
    (c : ℝ → C(Torus2, E) →L[ℝ] C(Torus2, E))
    (hB : ∀ j, ContinuousOn (B j) (Ioc 0 T)) (hc : ContinuousOn c (Ioc 0 T))
    (hNormB : ∀ j t, t ∈ Ioc 0 T → ‖B j t‖ ≤ C * t ^ (-(κ / 2)))
    (hNormc : ∀ t ∈ Ioc 0 T, ‖c t‖ ≤ C * t ^ (-δ))
    (F : C(Icc (0 : ℝ) T, C(Torus2, E))) :
    ∃ τ, ∃ hτ : τ ∈ Ioc 0 T, ∃! u : C(Icc (0 : ℝ) τ, C(Torus2, E)),
      u ⟨0, le_rfl, hτ.1.le⟩ = F ⟨0, le_rfl, hT.le⟩ ∧
        (∀ t : Icc (0 : ℝ) τ,
          u t = F ⟨t, t.property.1, t.property.2.trans hτ.2⟩ +
            ((t : ℝ) ^ (κ / 2) • roughHeatVolterraIntegral
              (fun r => flatHeatEvolution (Real.toNNReal r))
              (fun s => c s (roughHeatUnweight hτ.1.le (κ / 2) u s)) t +
            ∑ j : Fin 2, (t : ℝ) ^ (κ / 2) • roughHeatVolterraIntegral (flatHeatEvolutionPartial j)
              (fun s => B j s (roughHeatUnweight hτ.1.le (κ / 2) u s)) t)) ∧
        ∃ R : C(Icc (0 : ℝ) τ, C(Torus2, E)), R ⟨0, le_rfl, hτ.1.le⟩ = 0 ∧
          ∀ (t : Icc (0 : ℝ) τ), 0 < (t : ℝ) →
            roughHeatUnweight hτ.1.le (κ / 2) u t =
              (t : ℝ) ^ (-(κ / 2)) • F ⟨t, t.property.1, t.property.2.trans hτ.2⟩ + R t := by
  let γ := κ / 2
  let a (i : Option (Fin 2)) : ℝ := i.elim 0 fun _ => 1 / 2
  let b (i : Option (Fin 2)) : ℝ := i.elim δ fun _ => γ
  let P (i : Option (Fin 2)) : ℝ → C(Torus2, E) →L[ℝ] C(Torus2, E) := i.elim c B
  have hγ : 0 ≤ γ := (half_pos hκ).le
  have ha (i : Option (Fin 2)) : 0 ≤ a i := by cases i <;> norm_num [a]
  have hb (i : Option (Fin 2)) : 0 ≤ b i := by cases i <;> simp only [b, Option.elim_none,
      Option.elim_some, hδ, hγ]
  have hab (i : Option (Fin 2)) : a i + (b i + γ) < 1 := by
    cases i with
    | none => simpa only [a, b, γ, Option.elim_none, zero_add] using hδκ
    | some j => dsimp only [a, b, γ, Option.elim_some]; linarith only [hκ']
  choose K hK hNormK using fun i : Option (Fin 2) =>
    exists_norm_roughDivergenceHeatKernel_le (E := E) i
  obtain ⟨τ, hτ, hShort⟩ := exists_short_roughHeatSlab hT hγ a b K (fun _ => C) hab
  have hSub : Ioc 0 τ ⊆ Ioc 0 T := Ioc_subset_Ioc_right hτ.2
  have hP (i : Option (Fin 2)) : ContinuousOn (P i) (Ioc 0 τ) := by
    cases i with
    | none => exact hc.mono hSub
    | some j => exact (hB j).mono hSub
  have hNormP (i : Option (Fin 2)) (t : ℝ) (ht : t ∈ Ioc 0 τ) : ‖P i t‖ ≤ C * t ^ (-b i) := by
    cases i with
    | none => exact hNormc t (hSub ht)
    | some j => exact hNormB j t (hSub ht)
  let f : C(Icc (0 : ℝ) τ, C(Torus2, E)) :=
    ⟨fun t => F ⟨t, t.property.1, t.property.2.trans hτ.2⟩,
      F.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  obtain ⟨u, hu, hUnique⟩ := existsUnique_roughHeatWeightedMild (X := C(Torus2, E))
    hτ.1.le hγ (roughDivergenceHeatKernel (E := E)) P a b K (fun _ => C)
    ha hb hab hK (fun _ => hC) continuous_roughDivergenceHeatKernel_apply
    hP hNormK hNormP hShort f
  refine ⟨τ, hτ, u, ⟨hu.1, fun t => ?_, hu.2.2⟩, fun v hv => ?_⟩
  · have h := hu.2.1 t
    rw [Fintype.sum_option] at h
    exact h
  · apply hUnique
    refine ⟨hv.1, fun t => ?_, hv.2.2⟩
    rw [Fintype.sum_option]
    exact hv.2.1 t

end TorusHeat

section FreeHeatDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The weighted frozen Fourier heat path of a datum in the little negative
Hölder space lies in the compact-slab path space used by the rough fixed
point. Smooth density gives its zero value at the weighted initial face. -/
theorem exists_weighted_flatHeatDatum {κ T : ℝ} (hκ : 0 < κ) (hT : 0 ≤ T) (hT₁ : T ≤ 1)
    {u₀ : TestDual E} (hu₀ : u₀ ∈ negHolderSpace (-κ)) :
    ∃ F : C(Icc (0 : ℝ) T, C(Torus2, E)), F ⟨0, le_rfl, hT⟩ = 0 ∧
      ∀ (t : Icc (0 : ℝ) T) (x : Torus2),
        F t x = (t : ℝ) ^ (κ / 2) • heatFlow t u₀ x := by
  obtain ⟨hDist, f, v, hf, hTrace⟩ := hu₀
  let H (n : ℕ) : C(Torus2, E) :=
    ⟨f n, continuous_of_continuous_comp_torusProj (hf n).1.continuous⟩
  have hRep (n : ℕ) : IsRepresentedBy (v n) (H n) := (hf n).2
  have hD (n : ℕ) : IsDistribution (v n) :=
    (hRep n).isDistribution ((H n).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  let γ := κ / 2
  have hγ : 0 < γ := half_pos hκ
  have hLag : Continuous (fun t : Icc (0 : ℝ) T => Real.toNNReal (t : ℝ)) :=
    continuous_real_toNNReal.comp continuous_subtype_val
  have hWeight : Continuous (fun t : Icc (0 : ℝ) T => (t : ℝ) ^ γ) :=
    continuous_subtype_val.rpow_const fun _ => Or.inr hγ.le
  let W (n : ℕ) : C(Icc (0 : ℝ) T, C(Torus2, E)) :=
    ⟨fun t => (t : ℝ) ^ γ • flatHeatEvolution (Real.toNNReal (t : ℝ)) (H n),
      hWeight.smul (continuous_flatHeatEvolution_apply.comp (hLag.prodMk continuous_const))⟩
  let G (t : Icc (0 : ℝ) T) (x : Torus2) := (t : ℝ) ^ γ • heatFlow t u₀ x
  have hApprox (n : ℕ) (t : Icc (0 : ℝ) T) (x : Torus2) :
      ENNReal.ofReal ‖W n t x - G t x‖ ≤ negHolderNorm (-κ) (u₀ - v n) := by
    rcases t.property.1.eq_or_lt with h₀ | ht₀
    · change ENNReal.ofReal ‖((t : ℝ) ^ γ • flatHeatEvolution (Real.toNNReal (t : ℝ)) (H n)) x -
        (t : ℝ) ^ γ • heatFlow t u₀ x‖ ≤ _
      simp only [← h₀, Real.zero_rpow hγ.ne', zero_smul,
        ContinuousMap.zero_apply, sub_self, norm_zero, ENNReal.ofReal_zero, zero_le]
    · have ht : (t : ℝ) ∈ Ioc 0 1 := ⟨ht₀, t.property.2.trans hT₁⟩
      have hEq : W n t x = (t : ℝ) ^ γ • heatFlow t (v n) x := by
        change (t : ℝ) ^ γ • flatHeatEvolution (Real.toNNReal (t : ℝ)) (H n) x = _
        rw [flatHeatEvolution_eq_heatFlow ht₀ (H n) (hRep n) x]
      have hSub : heatFlow t (u₀ - v n) x = heatFlow t u₀ x - heatFlow t (v n) x := by
        simpa only [sub_eq_add_neg, heatFlow_neg] using
          heatFlow_add_of_isDistribution hDist (hD n).neg ht₀ x
      dsimp only [G]
      rw [hEq, norm_sub_rev, ← smul_sub, ← hSub, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg ht₀.le _),
        ENNReal.ofReal_mul (Real.rpow_nonneg ht₀.le _), ofReal_norm]
      simpa only [neg_neg, γ] using
        le_negHolderNorm_of_isDistribution (neg_lt_zero.mpr hκ) (hDist.sub (hD n)) ht x
  have hSmall {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ t x, ‖W n t x - G t x‖ < ε := by
    have hε' : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
    filter_upwards [hTrace.eventually (Iio_mem_nhds hε')] with n hn t x
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp ((hApprox n t x).trans_lt hn)
  have hCauchy : CauchySeq W := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hSmall (show 0 < ε / 4 by positivity))
    refine ⟨N, fun n hn m hm => ?_⟩
    rw [dist_eq_norm]
    apply lt_of_le_of_lt _ (show ε / 2 < ε by linarith only [hε])
    refine (ContinuousMap.norm_le _ (half_pos hε).le).mpr fun t => ?_
    refine (ContinuousMap.norm_le _ (half_pos hε).le).mpr fun x => ?_
    simp only [ContinuousMap.sub_apply]
    calc
      ‖W n t x - W m t x‖ = ‖(W n t x - G t x) - (W m t x - G t x)‖ := by
        rw [sub_sub_sub_cancel_right]
      _ ≤ ‖W n t x - G t x‖ + ‖W m t x - G t x‖ := norm_sub_le _ _
      _ ≤ ε / 2 := by linarith only [hN n hn t x, hN m hm t x]
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hEval (t : Icc (0 : ℝ) T) (x : Torus2) : F t x = G t x := by
    have hPoint : Tendsto (fun n => W n t x) atTop (𝓝 (G t x)) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      exact (hSmall hε).mono fun n hn => by simpa only [dist_eq_norm] using hn t x
    let eval : C(Icc (0 : ℝ) T, C(Torus2, E)) →L[ℝ] E :=
      (ContinuousMap.evalCLM ℝ x).comp (ContinuousMap.evalCLM ℝ t)
    exact tendsto_nhds_unique (eval.continuous.continuousAt.tendsto.comp hF) hPoint
  refine ⟨F, ?_, hEval⟩
  apply ContinuousMap.ext
  intro x
  rw [hEval]
  simp only [G, Real.zero_rpow hγ.ne', zero_smul, ContinuousMap.zero_apply]

end FreeHeatDatum

end YangMillsGlobal

end
