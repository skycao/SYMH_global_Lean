/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Order.ProjIcc

/-! # Time convolution on a closed solution interval

An integrable operator kernel maps a continuous forcing into a continuous path even when
the kernel is singular on the time diagonal. The operator norm is bounded by its L¹ mass.
-/

public section

open MeasureTheory Set Filter
open scoped Topology NNReal

namespace YangMillsGlobal

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {T : ℝ} (hT : 0 ≤ T) (K : ℝ → X →L[ℝ] Y)
  (hK : IntegrableOn K (Ioc 0 T))

private noncomputable def timeIntegrand (f : C(Icc 0 T, X)) (t s : ℝ) : Y :=
  (Iic t).indicator (fun r => K r (f (projIcc 0 T hT (t - r)))) s

include hK in
private theorem measurable_timeIntegrand (f : C(Icc 0 T, X)) (t : ℝ) :
    AEStronglyMeasurable (timeIntegrand hT K f t) (volume.restrict (Ioc 0 T)) := by
  apply AEStronglyMeasurable.indicator _ measurableSet_Iic
  apply (ContinuousLinearMap.id ℝ (X →L[ℝ] Y)).aestronglyMeasurable_comp₂ hK.1
  exact (f.continuous.comp (continuous_projIcc.comp (continuous_sub_left t))).aestronglyMeasurable

private theorem norm_timeIntegrand_le (f : C(Icc 0 T, X)) (t s : ℝ) :
    ‖timeIntegrand hT K f t s‖ ≤ ‖K s‖ * ‖f‖ := by
  by_cases hs : s ∈ Iic t
  · rw [timeIntegrand, indicator_of_mem hs]
    exact ((K s).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _))
  · simp [timeIntegrand, hs, mul_nonneg]

include hK

private theorem integrable_timeIntegrand (f : C(Icc 0 T, X)) (t : ℝ) :
    IntegrableOn (timeIntegrand hT K f t) (Ioc 0 T) :=
  (hK.norm.mul_const ‖f‖).mono' (measurable_timeIntegrand hT K hK f t)
    (Eventually.of_forall (norm_timeIntegrand_le hT K f t))

private theorem continuous_timeIntegral (f : C(Icc 0 T, X)) :
    Continuous fun t => ∫ s in Ioc 0 T, timeIntegrand hT K f t s := by
  rw [continuous_iff_continuousAt]
  intro t
  apply continuousAt_of_dominated (bound := fun s => ‖K s‖ * ‖f‖)
    (Eventually.of_forall (measurable_timeIntegrand hT K hK f))
    (Eventually.of_forall fun u => Eventually.of_forall (norm_timeIntegrand_le hT K f u))
    (hK.norm.mul_const _)
  filter_upwards [ae_restrict_of_ae (volume.ae_ne t)] with s hs
  rcases lt_or_gt_of_ne hs with h | h
  · have heq : (fun u => timeIntegrand hT K f u s) =ᶠ[𝓝 t]
        fun u => K s (f (projIcc 0 T hT (u - s))) := by
      filter_upwards [Ioi_mem_nhds h] with u hu using
        indicator_of_mem (show s ∈ Iic u from le_of_lt hu) _
    exact (((K s).continuous.comp (f.continuous.comp
      (continuous_projIcc.comp (continuous_sub_right s)))).continuousAt).congr_of_eventuallyEq heq
  · have heq : (fun u => timeIntegrand hT K f u s) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with u hu using indicator_of_notMem (not_le_of_gt hu) _
    exact continuousAt_const.congr_of_eventuallyEq heq

/-- Duhamel time convolution with an operator kernel integrable up to the diagonal. -/
noncomputable def duhamelTimeConvolution (f : C(Icc 0 T, X)) : C(Icc 0 T, Y) :=
  ⟨fun t => ∫ s in Ioc 0 T, timeIntegrand hT K f t s,
    (continuous_timeIntegral hT K hK f).comp continuous_subtype_val⟩

theorem duhamelTimeConvolution_apply (f : C(Icc 0 T, X)) (t : Icc 0 T) :
    duhamelTimeConvolution hT K hK f t =
      ∫ s in Ioc 0 t.val, K s (f (projIcc 0 T hT (t.val - s))) := by
  change (∫ s in Ioc 0 T, (Iic t.val).indicator _ s) = _
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioc_of_le t.property.2]

theorem norm_duhamelTimeConvolution_le (f : C(Icc 0 T, X)) :
    ‖duhamelTimeConvolution hT K hK f‖ ≤ (∫ s in Ioc 0 T, ‖K s‖) * ‖f‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (integral_nonneg fun _ => norm_nonneg _)
    (norm_nonneg _))).2
  intro t
  calc
    _ ≤ ∫ s in Ioc 0 T, ‖timeIntegrand hT K f t s‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ioc 0 T, ‖K s‖ * ‖f‖ := integral_mono (integrable_timeIntegrand hT K hK f t).norm
      (hK.norm.mul_const _) (norm_timeIntegrand_le hT K f t)
    _ = _ := integral_mul_const _ _

private theorem duhamelTimeConvolution_sub (f g : C(Icc 0 T, X)) :
    duhamelTimeConvolution hT K hK (f - g) =
      duhamelTimeConvolution hT K hK f - duhamelTimeConvolution hT K hK g := by
  ext t
  change (∫ s in Ioc 0 T, timeIntegrand hT K (f - g) t s) =
    (∫ s in Ioc 0 T, timeIntegrand hT K f t s) - ∫ s in Ioc 0 T, timeIntegrand hT K g t s
  rw [← integral_sub (integrable_timeIntegrand hT K hK f t) (integrable_timeIntegrand hT K hK g t)]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs : s ∈ Iic (t : ℝ) <;> simp [timeIntegrand, hs]

private noncomputable def duhamelTimeLinear : C(Icc 0 T, X) →ₗ[ℝ] C(Icc 0 T, Y) where
  toFun := duhamelTimeConvolution hT K hK
  map_add' f g := by
    have hh := duhamelTimeConvolution_sub hT K hK (f+g) g
    rw [add_sub_cancel_right] at hh
    exact (eq_sub_iff_add_eq.mp hh).symm
  map_smul' r f := by
    ext t
    change (∫ s in Ioc 0 T, timeIntegrand hT K (r • f) t s) =
      r • ∫ s in Ioc 0 T, timeIntegrand hT K f t s
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards with s
    by_cases hs : s ∈ Iic (t : ℝ) <;> simp [timeIntegrand, hs]

noncomputable def duhamelTimeCLM : C(Icc 0 T, X) →L[ℝ] C(Icc 0 T, Y) :=
  (duhamelTimeLinear hT K hK).mkContinuous _ (norm_duhamelTimeConvolution_le hT K hK)

theorem duhamelTimeCLM_apply (f : C(Icc 0 T, X)) :
    duhamelTimeCLM hT K hK f = duhamelTimeConvolution hT K hK f := by
  unfold duhamelTimeCLM duhamelTimeLinear
  rfl

theorem norm_duhamelTimeCLM_le : ‖duhamelTimeCLM hT K hK‖ ≤ ∫ s in Ioc 0 T, ‖K s‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ => norm_nonneg _)
  exact norm_duhamelTimeConvolution_le hT K hK

/-- A bounded symmetry commuting with the kernel also commutes with its time integral. -/
theorem duhamelTimeCLM_commute [CompleteSpace Y] (L : X →L[ℝ] X) (M : Y →L[ℝ] Y)
    (hc : ∀ s x, M (K s x) = K s (L x)) (f : C(Icc 0 T, X)) :
    (M.compLeftContinuous ℝ _) (duhamelTimeCLM hT K hK f) =
      duhamelTimeCLM hT K hK ((L.compLeftContinuous ℝ _) f) := by
  ext t : 1
  simp only [duhamelTimeCLM_apply]
  change M (∫ s in Ioc 0 T, timeIntegrand hT K f t s) = ∫ s in Ioc 0 T, _
  rw [← M.integral_comp_comm (integrable_timeIntegrand hT K hK f t)]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs : s ∈ Iic (t : ℝ)
  · simp only [timeIntegrand, indicator_of_mem hs, ContinuousLinearMap.compLeftContinuous_apply]
    exact hc s _
  · simp only [timeIntegrand, indicator_of_notMem hs, map_zero]

/-- The contraction argument on the path ball for a mild equation `u = a + K * N(u)`.
The forcing estimate and Lipschitz constant only need to hold at states of norm at most `R`. -/
theorem exists_mildPath [CompleteSpace Y] (a : C(Icc 0 T, Y)) (N : C(Y, X))
    {R M L : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hN : ∀ v, ‖v‖ ≤ R → ‖N v‖ ≤ M)
    (hLip : ∀ u v, ‖u‖ ≤ R → ‖v‖ ≤ R → ‖N u - N v‖ ≤ L * ‖u - v‖)
    (hball : ‖a‖ + (∫ s in Ioc 0 T, ‖K s‖) * M ≤ R)
    (hsmall : (∫ s in Ioc 0 T, ‖K s‖) * L < 1) :
    ∃ u : C(Icc 0 T, Y), ‖u‖ ≤ R ∧ u = a + duhamelTimeConvolution hT K hK (N.comp u) := by
  let m := ∫ s in Ioc 0 T, ‖K s‖
  have hm : 0 ≤ m := integral_nonneg fun _ => norm_nonneg _
  let Φ (u : C(Icc 0 T, Y)) := a + duhamelTimeConvolution hT K hK (N.comp u)
  let D := Metric.closedBall (0 : C(Icc 0 T, Y)) R
  have memD (u : C(Icc 0 T, Y)) : u ∈ D ↔ ‖u‖ ≤ R := by simp [D, Metric.mem_closedBall]
  have point {u} (hu : u ∈ D) (t : Icc 0 T) := (u.norm_coe_le_norm t).trans ((memD u).mp hu)
  have maps : MapsTo Φ D D := by
    intro u hu
    apply (memD _).2
    calc
      ‖Φ u‖ ≤ ‖a‖ + ‖duhamelTimeConvolution hT K hK (N.comp u)‖ := norm_add_le _ _
      _ ≤ ‖a‖ + m * M := by
        apply add_le_add_right
        exact (norm_duhamelTimeConvolution_le hT K hK _).trans
          (mul_le_mul_of_nonneg_left ((ContinuousMap.norm_le _ hM).2 fun t => hN _ (point hu t)) hm)
      _ ≤ R := hball
  let k : ℝ≥0 := ⟨m * L, mul_nonneg hm hL⟩
  have hc : ContractingWith k (maps.restrict Φ D D) := by
    refine ⟨show m * L < 1 from hsmall, LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    change dist (Φ u.val) (Φ v.val) ≤ (m * L) * dist u.val v.val
    simp only [Φ, dist_eq_norm, add_sub_add_left_eq_sub, ← duhamelTimeConvolution_sub]
    calc
      _ ≤ m * ‖N.comp u.val - N.comp v.val‖ := norm_duhamelTimeConvolution_le hT K hK _
      _ ≤ m * (L * ‖u.val - v.val‖) := by
        apply mul_le_mul_of_nonneg_left _ hm
        apply (ContinuousMap.norm_le _ (mul_nonneg hL (norm_nonneg _))).2
        intro t
        exact (hLip _ _ (point u.property t) (point v.property t)).trans
          (mul_le_mul_of_nonneg_left ((u.val - v.val).norm_coe_le_norm t) hL)
      _ = _ := (mul_assoc ..).symm
  obtain ⟨u, hu, hfix, _⟩ := ContractingWith.exists_fixedPoint'
    (s := D) Metric.isClosed_closedBall.isComplete maps hc ((memD 0).2 (by simpa using hR))
    (edist_ne_top _ _)
  exact ⟨u, (memD u).mp hu, hfix.symm⟩

end YangMillsGlobal

end
