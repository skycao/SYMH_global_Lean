module

public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Frozen.Renorm.SigmaSq
public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel

import YangMillsGlobal.Heat.KernelRowBounds
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Flat covariance normalization for the renormalization counterterm

The periodized squared heat row has the same leading term `(8πr)⁻¹` as the planar row.
The diagonal defect and the logarithmic cutoff tail are the deterministic parts of
`eq:resonance-torus-to-plane` and `eq:sigma-varep-approximation` (L11054–11161).
-/

public section

namespace YangMillsGlobal

open MeasureTheory Set Filter
open scoped Topology Interval

private theorem rhoEps_mem_Icc {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ}
    (hε : 0 < ε) {s : ℝ} (hs : 0 ≤ s) : rhoEps ρ ε s ∈ Icc (0 : ℝ) 1 :=
  hρ.2.1 _ (mul_nonneg (zpow_nonneg hε.le _) hs)

private theorem continuous_rhoEps {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ε : ℝ) :
    Continuous (rhoEps ρ ε) :=
  hρ.1.continuous.comp (continuous_const.mul continuous_id)

/-- The `σ²` integrand (L1761) is interval integrable on intervals of `[0, ∞)`. -/
theorem intervalIntegrable_sigmaSq_integrand {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ}
    (hε : 0 < ε) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun s => rhoEps ρ ε s ^ 2 / (8 * Real.pi * s)) volume a b := by
  have h2 : 0 < ε ^ 2 := by positivity
  have hg : Continuous fun s => rhoEps ρ ε s ^ 2 / (8 * Real.pi * max s (ε ^ 2)) :=
    ((continuous_rhoEps hρ ε).pow 2).div
      (continuous_const.mul (continuous_id.max continuous_const)) fun s =>
        mul_ne_zero (by positivity) (lt_max_of_lt_right h2).ne'
  rw [intervalIntegrable_iff]
  refine (intervalIntegrable_iff.mp (hg.intervalIntegrable a b)).congr_fun ?_ measurableSet_uIoc
  intro s hs
  have hs0 : 0 < s := lt_of_le_of_lt (le_min ha hb) hs.1
  rcases le_total s (ε ^ 2) with hle | hle
  · simp [rhoEps_eq_zero_of_mem_Icc_lag hρ hε ⟨hs0.le, hle⟩]
  · simp only [max_eq_left hle]

/-- Splitting `σ²_{ρ,ε}` at `t ≥ 0`. -/
theorem sigmaSq_eq_integral_add_tail {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ}
    (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) :
    sigmaSq ρ ε = (∫ s in (0 : ℝ)..t, rhoEps ρ ε s ^ 2 / (8 * Real.pi * s)) +
      ∫ s in t..1, rhoEps ρ ε s ^ 2 / (8 * Real.pi * s) :=
  (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sigmaSq_integrand hρ hε le_rfl ht)
    (intervalIntegrable_sigmaSq_integrand hρ hε ht zero_le_one)).symm

private theorem integral_flat_log {t : ℝ} (ht : 0 < t) :
    (∫ s in t..1, (8 * Real.pi)⁻¹ * s⁻¹) = -Real.log t / (8 * Real.pi) := by
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ht one_pos, one_div,
    Real.log_inv]
  ring

private theorem intervalIntegrable_flat_log {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (fun s : ℝ => (8 * Real.pi)⁻¹ * s⁻¹) volume t 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  refine continuousOn_const.mul (continuousOn_id.inv₀ fun s hs => ?_)
  exact (lt_of_lt_of_le (lt_min ht one_pos) hs.1).ne'

/-- Tail bound that holds uniformly in `ε` (L11159). -/
theorem abs_sigmaSq_tail_le {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) :
    |∫ s in t..1, rhoEps ρ ε s ^ 2 / (8 * Real.pi * s)| ≤ |Real.log t| / (8 * Real.pi) := by
  have hpt : ∀ᵐ s : ℝ ∂volume, s ∈ Ioc t 1 →
      ‖rhoEps ρ ε s ^ 2 / (8 * Real.pi * s)‖ ≤ (8 * Real.pi)⁻¹ * s⁻¹ := by
    refine Eventually.of_forall fun s hs => ?_
    have hs0 : 0 < s := ht.trans hs.1
    obtain ⟨h0, h1⟩ := rhoEps_mem_Icc hρ hε hs0.le
    have hden : 0 < 8 * Real.pi * s := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hden.le), ← mul_inv,
      ← one_div]
    exact div_le_div_of_nonneg_right (pow_le_one₀ h0 h1) hden.le
  have h := intervalIntegral.norm_integral_le_of_norm_le ht1 hpt (intervalIntegrable_flat_log ht)
  rw [Real.norm_eq_abs, integral_flat_log ht] at h
  rw [abs_of_nonpos (Real.log_nonpos ht.le ht1)]
  exact h

/-- Once `2ε² ≤ min t 1`, the tail equals the flat logarithm exactly. -/
theorem sigmaSq_tail_eq_neg_log {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε t : ℝ}
    (hε : 0 < ε) (ht : 0 < t) (hεt : 2 * ε ^ 2 ≤ min t 1) :
    (∫ s in t..1, rhoEps ρ ε s ^ 2 / (8 * Real.pi * s)) = -Real.log t / (8 * Real.pi) := by
  rw [← integral_flat_log ht]
  refine intervalIntegral.integral_congr fun s hs => ?_
  have hs' : min t 1 ≤ s := hs.1
  simp only [rhoEps_eq_one_of_two_sq_le_lag hρ hε (hεt.trans hs'), one_pow, one_div, mul_inv]

/-- Pointwise in `t > 0` (L11155): the tail is eventually constant as `ε → 0`. -/
theorem tendsto_sigmaSq_tail {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ε => ∫ s in t..1, rhoEps ρ ε s ^ 2 / (8 * Real.pi * s)) (𝓝[>] 0)
      (𝓝 (-Real.log t / (8 * Real.pi))) := by
  have hc : Tendsto (fun ε : ℝ => 2 * ε ^ 2) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun ε : ℝ => 2 * ε ^ 2) := (continuous_pow 2).const_mul 2
    convert h.tendsto (0 : ℝ) using 1
    norm_num
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 2 * ε ^ 2 < min t 1 :=
    (hc.eventually (gt_mem_nhds (lt_min ht one_pos))).filter_mono nhdsWithin_le_nhds
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [hev, self_mem_nhdsWithin] with ε hε hε0
  exact (sigmaSq_tail_eq_neg_log hρ hε0 ht hε.le).symm


namespace Proofs

/-- The flat torus diagonal at twice the lag equals the planar squared-row value
`(8πr)⁻¹` up to an `O(r¹⁰)` periodic-image defect (`eq:resonance-torus-to-plane`). -/
theorem exists_abs_torusHeatKernel_two_mul_zero_sub_inv_le :
    ∃ C > 0, ∀ r : ℝ, 0 < r → r ≤ 1 →
      |torusHeatKernel (2 * r) 0 - (8 * Real.pi * r)⁻¹| ≤ C * r ^ 10 := by
  have hsum : Summable fun n : ℤ => Real.exp (-|(n : ℝ)|) := by
    rw [summable_int_iff_summable_nat_and_neg]
    simpa using Real.summable_exp_neg_nat
  obtain ⟨A, hA⟩ := hsum
  have hA0 : 0 ≤ A := hA.nonneg fun _ => (Real.exp_pos _).le
  set K := (Nat.factorial 11 : ℝ)
  have hK : 0 < K := by positivity
  refine ⟨K * A * (A + 2) / (8 * Real.pi) + 1,
    add_pos_of_nonneg_of_pos
      (div_nonneg (mul_nonneg (mul_nonneg hK.le hA0) (by linarith)) (by positivity)) one_pos,
    ?_⟩
  intro r hr hr1
  have hτ : 0 < 2 * r := by positivity
  set E := Real.exp (-r⁻¹)
  have hE1 : E ≤ 1 :=
    (Real.exp_le_exp.mpr (neg_nonpos.mpr (inv_nonneg.mpr hr.le))).trans_eq Real.exp_zero
  have hexp : E ≤ K * r ^ 11 := by
    have h := Real.pow_div_factorial_le_exp r⁻¹ (inv_nonneg.2 hr.le) 11
    calc Real.exp (-r⁻¹) = (Real.exp r⁻¹)⁻¹ := Real.exp_neg _
      _ ≤ (r⁻¹ ^ 11 / (Nat.factorial 11 : ℝ))⁻¹ := inv_anti₀ (by positivity) h
      _ = (Nat.factorial 11 : ℝ) * r ^ 11 := by rw [inv_div, inv_pow, div_inv_eq_mul]
  let g (n : ℤ) := Real.exp (-((n : ℝ) * (2 * Real.pi)) ^ 2 / (4 * (2 * r)))
  have hg0 : g 0 = 1 := by simp [g]
  have hpi : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hterm (n : ℤ) (hn : n ≠ 0) : g n ≤ E * Real.exp (-|(n : ℝ)|) := by
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have hkey : r⁻¹ + |(n : ℝ)| ≤ ((n : ℝ) * (2 * Real.pi)) ^ 2 / (4 * (2 * r)) := by
      rw [le_div_iff₀ (by positivity)]
      have hsq : ((n : ℝ) * (2 * Real.pi)) ^ 2 = 4 * (Real.pi ^ 2 * |(n : ℝ)| ^ 2) := by
        rw [mul_pow, sq_abs]; ring
      have e : (r⁻¹ + |(n : ℝ)|) * (4 * (2 * r)) = 8 * (r⁻¹ * r) + 8 * (r * |(n : ℝ)|) := by
        ring
      rw [hsq, e, inv_mul_cancel₀ hr.ne']
      have h1 : r * |(n : ℝ)| ≤ |(n : ℝ)| := mul_le_of_le_one_left (abs_nonneg _) hr1
      have h2 : |(n : ℝ)| ≤ |(n : ℝ)| ^ 2 := by nlinarith
      have h3 : 9 * |(n : ℝ)| ^ 2 ≤ Real.pi ^ 2 * |(n : ℝ)| ^ 2 :=
        mul_le_mul_of_nonneg_right hpi (sq_nonneg _)
      linarith
    calc g n = Real.exp (-(((n : ℝ) * (2 * Real.pi)) ^ 2 / (4 * (2 * r)))) := by
          simp only [g, neg_div]
      _ ≤ Real.exp (-(r⁻¹ + |(n : ℝ)|)) := Real.exp_le_exp.mpr (neg_le_neg hkey)
      _ = E * Real.exp (-|(n : ℝ)|) := by rw [neg_add, Real.exp_add]
  have hg_le (n : ℤ) :
      g n ≤ (if n = 0 then (1 : ℝ) else 0) + E * Real.exp (-|(n : ℝ)|) := by
    by_cases hn : n = 0
    · subst hn
      rw [ite_eq_left rfl, hg0]
      exact le_add_of_nonneg_right (by positivity)
    · rw [ite_eq_right hn, zero_add]
      exact hterm n hn
  have hB : HasSum (fun n : ℤ => (if n = 0 then (1 : ℝ) else 0) + E * Real.exp (-|(n : ℝ)|))
      (1 + E * A) := (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).add (hA.mul_left E)
  have hg : Summable g := hB.summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) hg_le
  have hS1 : 1 ≤ ∑' n, g n := by
    simpa only [hg0] using hg.le_tsum 0 fun _ _ => Real.exp_nonneg _
  have hS2 : (∑' n, g n) ≤ 1 + E * A := (hg.tsum_le_tsum hg_le hB.summable).trans_eq hB.tsum_eq
  have hc : circleHeatKernel (2 * r) (0 : AddCircle (2 * Real.pi)) =
      (Real.sqrt (4 * Real.pi * (2 * r)))⁻¹ * ∑' n, g n := by
    change circleHeatKernel (2 * r) (↑(0 : ℝ) : AddCircle (2 * Real.pi)) = _
    rw [circleHeatKernel_coe (2 * r) 0 hτ]
    simp only [g, zero_add]
  have hT : torusHeatKernel (2 * r) 0 = (∑' n, g n) ^ 2 * (8 * Real.pi * r)⁻¹ := by
    rw [torusHeatKernel, Fin.prod_univ_two]
    change circleHeatKernel (2 * r) 0 * circleHeatKernel (2 * r) 0 = _
    rw [← pow_two, hc, mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [hT]
  generalize ∑' n, g n = S at hS1 hS2 ⊢
  have hP : 0 < (8 * Real.pi * r)⁻¹ := by positivity
  have hD : S - 1 ≤ K * r ^ 11 * A :=
    (by linarith : S - 1 ≤ E * A).trans (mul_le_mul_of_nonneg_right hexp hA0)
  have hD2 : S + 1 ≤ A + 2 := by
    have : E * A ≤ A := mul_le_of_le_one_left hA0 hE1
    linarith
  rw [show S ^ 2 * (8 * Real.pi * r)⁻¹ - (8 * Real.pi * r)⁻¹ =
      (S - 1) * (S + 1) * (8 * Real.pi * r)⁻¹ by ring,
    abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hP.le)]
  calc (S - 1) * (S + 1) * (8 * Real.pi * r)⁻¹
      ≤ (K * r ^ 11 * A) * (A + 2) * (8 * Real.pi * r)⁻¹ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hD hD2 (by linarith) (mul_nonneg (by positivity) hA0)) hP.le
    _ = K * A * (A + 2) / (8 * Real.pi) * r ^ 10 * (r * r⁻¹) := by ring
    _ = K * A * (A + 2) / (8 * Real.pi) * r ^ 10 := by rw [mul_inv_cancel₀ hr.ne', mul_one]
    _ ≤ (K * A * (A + 2) / (8 * Real.pi) + 1) * r ^ 10 :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

/-- Row form: the squared flat row integral is `(8πr)⁻¹ + O(r¹⁰)`. -/
theorem exists_abs_integral_torusHeatKernel_sub_sq_sub_inv_le :
    ∃ C > 0, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x : Torus2,
      |(∫ y, torusHeatKernel r (x - y) ^ 2) - (8 * Real.pi * r)⁻¹| ≤ C * r ^ 10 := by
  obtain ⟨C, hC, h⟩ := exists_abs_torusHeatKernel_two_mul_zero_sub_inv_le
  exact ⟨C, hC, fun r hr hr1 x => by rw [integral_torusHeatKernel_sub_sq hr x]; exact h r hr hr1⟩

end Proofs

/-- The difference between the periodic and planar squared flat heat rows. -/
@[expose] noncomputable def flatHeatVarianceDefect (r : ℝ) : ℝ :=
  torusHeatKernel (2 * r) 0 - (8 * Real.pi * r)⁻¹

/-- The flat variance defect is integrable up to zero lag. -/
theorem intervalIntegrable_flatHeatVarianceDefect {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    IntervalIntegrable flatHeatVarianceDefect volume 0 t := by
  obtain ⟨C, _, hC⟩ := Proofs.exists_abs_torusHeatKernel_two_mul_zero_sub_inv_le
  have hk : ContinuousOn (fun r : ℝ => torusHeatKernel (2 * r) 0) (Ioc 0 t) := by
    let q (r : ℝ) := (2 * r, (0 : Fin 2 → ℝ))
    have hq : Continuous q :=
      (continuous_const.mul continuous_id).prodMk continuous_const
    have hmap : MapsTo q (Ioc 0 t) (Ioi (0 : ℝ) ×ˢ univ) :=
      fun _ hr => ⟨mul_pos (by norm_num) hr.1, mem_univ _⟩
    have hzero : torusProj (0 : Fin 2 → ℝ) = 0 := by ext i; simp [torusProj]
    simpa only [q, Function.comp_def, hzero] using
      contDiffOn_torusHeatKernel_lift.continuousOn.comp hq.continuousOn hmap
  have hc : ContinuousOn flatHeatVarianceDefect (Ioc 0 t) :=
    hk.sub ((continuousOn_const.mul continuousOn_id).inv₀ fun r hr =>
      (mul_pos (by positivity) hr.1).ne')
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have hi : IntervalIntegrable (fun r : ℝ => C * r ^ 10) volume 0 t :=
    (continuous_const.mul (continuous_id.pow 10)).intervalIntegrable _ _
  refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hi).mono'
    (hc.aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact hC r hr.1 (hr.2.trans ht1)

private theorem intervalIntegrable_cutoff_flatHeatVarianceDefect {ρ : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) (ε : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    IntervalIntegrable (fun r => rhoEps ρ ε r ^ 2 * flatHeatVarianceDefect r) volume 0 t :=
  (intervalIntegrable_flatHeatVarianceDefect ht ht1).continuousOn_mul
    (((continuous_rhoEps hρ ε).pow 2).continuousOn)

/-- The deterministic flat covariance minus the counterterm is the negative logarithmic
tail plus the cutoff-weighted periodic defect (L11149–11152). -/
theorem integral_flatVariance_sub_sigmaSq_eq {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (∫ r in (0 : ℝ)..t, rhoEps ρ ε r ^ 2 * torusHeatKernel (2 * r) 0) - sigmaSq ρ ε =
      -(∫ r in t..1, rhoEps ρ ε r ^ 2 / (8 * Real.pi * r)) +
        ∫ r in (0 : ℝ)..t, rhoEps ρ ε r ^ 2 * flatHeatVarianceDefect r := by
  have hEq (r : ℝ) : rhoEps ρ ε r ^ 2 * torusHeatKernel (2 * r) 0 =
      rhoEps ρ ε r ^ 2 * flatHeatVarianceDefect r + rhoEps ρ ε r ^ 2 / (8 * Real.pi * r) := by
    unfold flatHeatVarianceDefect
    rw [div_eq_mul_inv]
    ring
  simp_rw [hEq]
  rw [intervalIntegral.integral_add (intervalIntegrable_cutoff_flatHeatVarianceDefect hρ ε ht ht1)
    (intervalIntegrable_sigmaSq_integrand hρ hε le_rfl ht), sigmaSq_eq_integral_add_tail hρ hε ht]
  ring

/-- The integrated periodic defect converges uniformly, with a bound independent of the
mollifier. Above the lag `2ε²`, the cutoff is exactly one. -/
theorem exists_abs_integral_cutoff_flatHeatVarianceDefect_sub_le :
    ∃ C > 0, ∀ ρ ∈ mollifierClass, ∀ ε > 0, ∀ t ∈ Icc (0 : ℝ) 1,
      |(∫ r in (0 : ℝ)..t, rhoEps ρ ε r ^ 2 * flatHeatVarianceDefect r) -
        (∫ r in (0 : ℝ)..t, flatHeatVarianceDefect r)| ≤ C * (2 * ε ^ 2) ^ 10 := by
  obtain ⟨C, hC0, hC⟩ := Proofs.exists_abs_torusHeatKernel_two_mul_zero_sub_inv_le
  refine ⟨C, hC0, ?_⟩
  intro ρ hρ ε hε t ht
  rw [← intervalIntegral.integral_sub
    (intervalIntegrable_cutoff_flatHeatVarianceDefect hρ ε ht.1 ht.2)
    (intervalIntegrable_flatHeatVarianceDefect ht.1 ht.2), ← Real.norm_eq_abs]
  have hbound (r : ℝ) (hr : r ∈ Ioc 0 t) :
      ‖rhoEps ρ ε r ^ 2 * flatHeatVarianceDefect r - flatHeatVarianceDefect r‖ ≤
        C * (2 * ε ^ 2) ^ 10 := by
    rcases le_or_gt (2 * ε ^ 2) r with hlarge | hsmall
    · simp only [rhoEps_eq_one_of_two_sq_le_lag hρ hε hlarge, one_pow, one_mul,
        sub_self, norm_zero]
      positivity
    · obtain ⟨hl, hh⟩ := rhoEps_mem_Icc hρ hε hr.1.le
      have hρ1 : rhoEps ρ ε r ^ 2 ≤ 1 := pow_le_one₀ hl hh
      have hmul : rhoEps ρ ε r ^ 2 * flatHeatVarianceDefect r - flatHeatVarianceDefect r =
          (rhoEps ρ ε r ^ 2 - 1) * flatHeatVarianceDefect r := by ring
      rw [Real.norm_eq_abs, hmul, abs_mul, abs_of_nonpos (sub_nonpos.mpr hρ1)]
      calc
        _ ≤ |flatHeatVarianceDefect r| :=
          mul_le_of_le_one_left (abs_nonneg _) (by linarith [sq_nonneg (rhoEps ρ ε r)])
        _ ≤ C * r ^ 10 := hC r hr.1 (hr.2.trans ht.2)
        _ ≤ C * (2 * ε ^ 2) ^ 10 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.le hsmall.le 10) hC0.le
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := t) (C := C * (2 * ε ^ 2) ^ 10)
    (f := fun r => rhoEps ρ ε r ^ 2 * flatHeatVarianceDefect r - flatHeatVarianceDefect r)
    (fun r hr => hbound r (uIoc_of_le ht.1 ▸ hr))
  rw [sub_zero, abs_of_nonneg ht.1] at h
  exact h.trans (mul_le_of_le_one_right (by positivity) ht.2)

end YangMillsGlobal

end
