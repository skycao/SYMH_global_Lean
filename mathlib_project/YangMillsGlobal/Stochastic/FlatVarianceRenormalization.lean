/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Frozen.Renorm.SigmaSq
public import YangMillsGlobal.Stochastic.RhoEpsDyadicCutoffConvolution
public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import YangMillsGlobal.Heat.KernelRowBounds
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.YMFlow.FlatHeat.GradientCovariance
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Flat covariance normalization for the renormalization counterterm

The periodized squared heat row has the same leading term `(8πr)⁻¹` as the planar row.
The diagonal defect and the logarithmic cutoff tail are the deterministic parts of
`eq:resonance-torus-to-plane` and `eq:sigma-varep-approximation` (L11054–11161).
-/

public section

namespace YangMillsGlobal

open MeasureTheory Set Filter
open scoped ENNReal Topology Interval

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
`(8πr)⁻¹` up to a periodic-image defect of arbitrary polynomial order
(`eq:resonance-torus-to-plane`). -/
theorem exists_abs_torusHeatKernel_two_mul_zero_sub_inv_le_pow (k : ℕ) :
    ∃ C > 0, ∀ r : ℝ, 0 < r → r ≤ 1 →
      |torusHeatKernel (2 * r) 0 - (8 * Real.pi * r)⁻¹| ≤ C * r ^ k := by
  have hsum : Summable fun n : ℤ => Real.exp (-|(n : ℝ)|) := by
    rw [summable_int_iff_summable_nat_and_neg]
    simpa using Real.summable_exp_neg_nat
  obtain ⟨A, hA⟩ := hsum
  have hA0 : 0 ≤ A := hA.nonneg fun _ => (Real.exp_pos _).le
  set K := (Nat.factorial (k + 1) : ℝ)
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
  have hexp : E ≤ K * r ^ (k + 1) := by
    have h := Real.pow_div_factorial_le_exp r⁻¹ (inv_nonneg.2 hr.le) (k + 1)
    calc Real.exp (-r⁻¹) = (Real.exp r⁻¹)⁻¹ := Real.exp_neg _
      _ ≤ (r⁻¹ ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))⁻¹ := inv_anti₀ (by positivity) h
      _ = (Nat.factorial (k + 1) : ℝ) * r ^ (k + 1) := by rw [inv_div, inv_pow, div_inv_eq_mul]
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
  have hD : S - 1 ≤ K * r ^ (k + 1) * A :=
    (by linarith : S - 1 ≤ E * A).trans (mul_le_mul_of_nonneg_right hexp hA0)
  have hD2 : S + 1 ≤ A + 2 := by
    have : E * A ≤ A := mul_le_of_le_one_left hA0 hE1
    linarith
  rw [show S ^ 2 * (8 * Real.pi * r)⁻¹ - (8 * Real.pi * r)⁻¹ =
      (S - 1) * (S + 1) * (8 * Real.pi * r)⁻¹ by ring,
    abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hP.le)]
  calc (S - 1) * (S + 1) * (8 * Real.pi * r)⁻¹
      ≤ (K * r ^ (k + 1) * A) * (A + 2) * (8 * Real.pi * r)⁻¹ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hD hD2 (by linarith) (mul_nonneg (by positivity) hA0)) hP.le
    _ = K * A * (A + 2) / (8 * Real.pi) * r ^ k * (r * r⁻¹) := by rw [pow_succ]; ring
    _ = K * A * (A + 2) / (8 * Real.pi) * r ^ k := by rw [mul_inv_cancel₀ hr.ne', mul_one]
    _ ≤ (K * A * (A + 2) / (8 * Real.pi) + 1) * r ^ k :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

/-- The flat torus diagonal defect at the tenth power of the lag. -/
theorem exists_abs_torusHeatKernel_two_mul_zero_sub_inv_le :
    ∃ C > 0, ∀ r : ℝ, 0 < r → r ≤ 1 →
      |torusHeatKernel (2 * r) 0 - (8 * Real.pi * r)⁻¹| ≤ C * r ^ 10 :=
  exists_abs_torusHeatKernel_two_mul_zero_sub_inv_le_pow 10

/-- The diagonal gradient covariance coefficient `-g''_{2r}(0) g_{2r}(0)` is the planar
value `(32πr²)⁻¹` up to an `O(r¹⁰)` periodic-image defect. -/
private theorem exists_abs_neg_iteratedDeriv_two_mul_circleHeatKernel_two_mul_zero_sub_le :
    ∃ C > 0, ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
      |-(iteratedDeriv 2
            (fun u : ℝ => circleHeatKernel (2 * r) (u : AddCircle (2 * Real.pi))) 0 *
          circleHeatKernel (2 * r) 0) - (32 * Real.pi * r ^ 2)⁻¹| ≤ C * r ^ 10 := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_abs_iteratedDeriv_two_circleHeatKernel_zero_add_le 11
  obtain ⟨C₂, hC₂, h₂⟩ := Proofs.exists_abs_torusHeatKernel_two_mul_zero_sub_inv_le_pow 11
  refine ⟨C₂ + 2 ^ 11 * C₁ * (1 + C₂) + 1, by positivity, fun r hr hr2 => ?_⟩
  have hr1 : r ≤ 1 := by linarith
  have hτ : 0 < 2 * r := by positivity
  have hτ1 : 2 * r ≤ 1 := by linarith
  have hT : torusHeatKernel (2 * r) 0 =
      circleHeatKernel (2 * r) 0 * circleHeatKernel (2 * r) 0 := by
    rw [torusHeatKernel, Fin.prod_univ_two]
    rfl
  have hA := h₁ (2 * r) hτ hτ1
  have hB := h₂ r hr hr1
  rw [hT] at hB
  have hg : 0 < circleHeatKernel (2 * r) 0 := circleHeatKernel_pos (2 * r) hτ 0
  generalize iteratedDeriv 2
    (fun u : ℝ => circleHeatKernel (2 * r) (u : AddCircle (2 * Real.pi))) 0 = d at hA ⊢
  generalize circleHeatKernel (2 * r) 0 = g at hA hB hg ⊢
  -- hA : |d + g / (2 * (2 * r))| ≤ C₁ * (2 * r) ^ 11 * g
  -- hB : |g * g - (8 * Real.pi * r)⁻¹| ≤ C₂ * r ^ 11
  have hid : -(d * g) - (32 * Real.pi * r ^ 2)⁻¹ =
      (g * g - (8 * Real.pi * r)⁻¹) / (4 * r) - (d + g / (2 * (2 * r))) * g := by
    ring
  have hπ : (8 * Real.pi * r)⁻¹ ≤ r⁻¹ :=
    inv_anti₀ hr (by nlinarith [Real.pi_gt_three])
  have hgg : g * g ≤ r⁻¹ + C₂ * r ^ 11 := by
    have := (abs_le.mp hB).2
    linarith
  have hE1 : |(g * g - (8 * Real.pi * r)⁻¹) / (4 * r)| ≤ C₂ * r ^ 10 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * r), div_le_iff₀ (by positivity)]
    refine hB.trans ?_
    nlinarith [mul_nonneg hC₂.le (pow_pos hr 11).le]
  have hE2 : |(d + g / (2 * (2 * r))) * g| ≤ 2 ^ 11 * C₁ * (1 + C₂) * r ^ 10 := by
    rw [abs_mul, abs_of_pos hg]
    calc |d + g / (2 * (2 * r))| * g ≤ C₁ * (2 * r) ^ 11 * g * g :=
          mul_le_mul_of_nonneg_right hA hg.le
      _ = 2 ^ 11 * C₁ * r ^ 11 * (g * g) := by ring
      _ ≤ 2 ^ 11 * C₁ * r ^ 11 * (r⁻¹ + C₂ * r ^ 11) :=
          mul_le_mul_of_nonneg_left hgg (by positivity)
      _ = 2 ^ 11 * C₁ * (r ^ 10 * (r * r⁻¹) + C₂ * r ^ 22) := by ring
      _ ≤ 2 ^ 11 * C₁ * (r ^ 10 * 1 + C₂ * r ^ 10) := by
          rw [mul_inv_cancel₀ hr.ne']
          have hPow : r ^ (22 : ℕ) ≤ r ^ (10 : ℕ) :=
            pow_le_pow_of_le_one hr.le hr1 (by norm_num)
          gcongr
      _ = 2 ^ 11 * C₁ * (1 + C₂) * r ^ 10 := by ring
  rw [hid]
  calc _ ≤ |(g * g - (8 * Real.pi * r)⁻¹) / (4 * r)| + |(d + g / (2 * (2 * r))) * g| :=
        abs_sub _ _
    _ ≤ C₂ * r ^ 10 + 2 ^ 11 * C₁ * (1 + C₂) * r ^ 10 := add_le_add hE1 hE2
    _ ≤ (C₂ + 2 ^ 11 * C₁ * (1 + C₂) + 1) * r ^ 10 := by nlinarith [pow_pos hr 10]

/-- Each squared gradient row has the planar coefficient and an `O(r¹⁰)` error for
`0 < r ≤ 1/2` (TeX L11078–11082). -/
theorem exists_abs_integral_sq_torusPartial_torusHeatKernel_sub_sub_le :
    ∃ C > 0, ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → ∀ (x : Torus2) (j : Fin 2),
      |(∫ y, torusPartial j (torusHeatKernel r) (x - y) ^ 2) - (32 * Real.pi * r ^ 2)⁻¹| ≤
        C * r ^ 10 := by
  obtain ⟨C, hC, h⟩ := exists_abs_neg_iteratedDeriv_two_mul_circleHeatKernel_two_mul_zero_sub_le
  exact ⟨C, hC, fun r hr hr2 x j => by
    rw [integral_sq_torusPartial_torusHeatKernel_sub hr x j]; exact h r hr hr2⟩

/-- The flat gradient covariance matrix has the planar diagonal coefficient and
an `O(r¹⁰)` error for `0 < r ≤ 1/2` (TeX L11078–11082). -/
theorem exists_abs_integral_torusPartial_mul_sub_ite_le :
    ∃ C > 0, ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → ∀ (x : Torus2) (k l : Fin 2),
      |(∫ y, torusPartial k (torusHeatKernel r) (x - y) *
          torusPartial l (torusHeatKernel r) (x - y)) -
        (if k = l then (32 * Real.pi * r ^ 2)⁻¹ else 0)| ≤ C * r ^ 10 := by
  obtain ⟨C, hC, h⟩ := exists_abs_neg_iteratedDeriv_two_mul_circleHeatKernel_two_mul_zero_sub_le
  refine ⟨C, hC, fun r hr hr2 x k l => ?_⟩
  rw [integral_torusPartial_torusHeatKernel_sub_mul_eq_ite hr x k l]
  split_ifs
  · exact h r hr hr2
  · rw [neg_zero, sub_zero, abs_zero]; positivity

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

/-! ### Finite-time `L^p` convergence of the logarithmic tail (L11147–11162) -/

private theorem rpow_neg_log_le {q : ℝ} (hq : 0 < q) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (-Real.log t) ^ q ≤ (2 * q) ^ q * t ^ (-(1 / 2 : ℝ)) := by
  have key : ∀ u : ℝ, 0 ≤ u → u ^ q ≤ (2 * q) ^ q * Real.exp (u / 2) := by
    intro u hu
    have h1 : u / (2 * q) ≤ Real.exp (u / (2 * q)) := by
      linarith [Real.add_one_le_exp (u / (2 * q))]
    have h2 : u ≤ 2 * q * Real.exp (u / (2 * q)) :=
      calc u = 2 * q * (u / (2 * q)) := by field_simp [hq.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : u / (2 * q) * q = u / 2 := by
      field_simp [hq.ne']
    calc u ^ q ≤ (2 * q * Real.exp (u / (2 * q))) ^ q := Real.rpow_le_rpow hu h2 hq.le
      _ = (2 * q) ^ q * Real.exp (u / (2 * q)) ^ q :=
          Real.mul_rpow (by positivity) (Real.exp_pos _).le
      _ = (2 * q) ^ q * Real.exp (u / 2) := by rw [← Real.exp_mul, h3]
  refine (key _ (neg_nonneg.2 (Real.log_nonpos ht0.le ht1))).trans_eq ?_
  rw [Real.rpow_def_of_pos ht0, show -Real.log t / 2 = Real.log t * -(1 / 2) by ring]

private theorem aestronglyMeasurable_sigmaSq_tail_add_log {ρ : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε) {T : ℝ} (hT1 : T ≤ 1) :
    AEStronglyMeasurable
      (fun t => (∫ r in t..1, rhoEps ρ ε r ^ 2 / (8 * Real.pi * r)) +
        Real.log t / (8 * Real.pi)) (volume.restrict (Ioc 0 T)) := by
  have hint := intervalIntegrable_sigmaSq_integrand hρ hε le_rfl zero_le_one
  have hc : ContinuousOn
      (fun b => ∫ x in (1 : ℝ)..b, rhoEps ρ ε x ^ 2 / (8 * Real.pi * x)) (uIcc 0 1) :=
    intervalIntegral.continuousOn_primitive_interval' hint right_mem_uIcc
  have hsub : Ioc (0 : ℝ) T ⊆ uIcc 0 1 := fun t ht => by
    rw [uIcc_of_le zero_le_one]; exact ⟨ht.1.le, ht.2.trans hT1⟩
  have h1 : ContinuousOn
      (fun t => ∫ r in t..1, rhoEps ρ ε r ^ 2 / (8 * Real.pi * r)) (Ioc 0 T) :=
    (hc.neg.mono hsub).congr fun t _ => intervalIntegral.integral_symm 1 t
  have hpos : Ioc (0 : ℝ) T ⊆ {0}ᶜ := fun _ ht => mem_compl_singleton_iff.mpr ht.1.ne'
  have h2 : ContinuousOn (fun t : ℝ => Real.log t / (8 * Real.pi)) (Ioc 0 T) :=
    (Real.continuousOn_log.mono hpos).div_const _
  exact (h1.add h2).aestronglyMeasurable measurableSet_Ioc

/-- Finite-time `L^p` convergence of the cutoff logarithmic tail (L11147–11162). -/
theorem tendsto_eLpNorm_sigmaSq_tail_add_log {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) {p : ENNReal} (hp : 1 ≤ p) (hpt : p ≠ ⊤) :
    Tendsto (fun ε : ℝ => eLpNorm
      (fun t => (∫ r in t..1, rhoEps ρ ε r ^ 2 / (8 * Real.pi * r)) +
        Real.log t / (8 * Real.pi)) p (volume.restrict (Ioc 0 T))) (𝓝[>] 0) (𝓝 0) := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) T)
  set q : ℝ := p.toReal with hqdef
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq1 : 1 ≤ q := by simpa [hqdef] using ENNReal.toReal_mono hpt hp
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  let f : ℝ → ℝ → ℝ := fun ε t =>
    (∫ r in t..1, rhoEps ρ ε r ^ 2 / (8 * Real.pi * r)) + Real.log t / (8 * Real.pi)
  change Tendsto (fun ε : ℝ => eLpNorm (f ε) p μ) (𝓝[>] 0) (𝓝 0)
  have hmeas : ∀ ε : ℝ, 0 < ε → AEStronglyMeasurable (f ε) μ := fun ε hε =>
    aestronglyMeasurable_sigmaSq_tail_add_log hρ hε hT1
  have hbound : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Ioc (0 : ℝ) T,
      |f ε t| ≤ (-Real.log t) * (4 * Real.pi)⁻¹ := by
    intro ε hε t ht
    have ht1 : t ≤ 1 := ht.2.trans hT1
    have hlog : |Real.log t| = -Real.log t := abs_of_nonpos (Real.log_nonpos ht.1.le ht1)
    have hden : 0 < 8 * Real.pi := by positivity
    calc
      |f ε t| ≤ |∫ r in t..1, rhoEps ρ ε r ^ 2 / (8 * Real.pi * r)| +
          |Real.log t / (8 * Real.pi)| := abs_add_le _ _
      _ ≤ |Real.log t| / (8 * Real.pi) + |Real.log t| / (8 * Real.pi) := by
        rw [abs_div, abs_of_nonneg hden.le]
        exact add_le_add (abs_sigmaSq_tail_le hρ hε ht.1 ht1) le_rfl
      _ = (-Real.log t) * (4 * Real.pi)⁻¹ := by rw [hlog]; ring
  set c : ℝ := (2 * q) ^ q * ((4 * Real.pi)⁻¹) ^ q with hc
  have hD : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Ioc (0 : ℝ) T,
      |f ε t| ^ q ≤ c * t ^ (-(1 / 2 : ℝ)) := by
    intro ε hε t ht
    have ht1 : t ≤ 1 := ht.2.trans hT1
    calc |f ε t| ^ q ≤ ((-Real.log t) * (4 * Real.pi)⁻¹) ^ q :=
          Real.rpow_le_rpow (abs_nonneg _) (hbound ε hε t ht) hq0.le
      _ = (-Real.log t) ^ q * ((4 * Real.pi)⁻¹) ^ q :=
          Real.mul_rpow (neg_nonneg.2 (Real.log_nonpos ht.1.le ht1)) (by positivity)
      _ ≤ (2 * q) ^ q * t ^ (-(1 / 2 : ℝ)) * ((4 * Real.pi)⁻¹) ^ q :=
          mul_le_mul_of_nonneg_right (rpow_neg_log_le hq0 ht.1 ht1) (by positivity)
      _ = c * t ^ (-(1 / 2 : ℝ)) := by rw [hc]; ring
  have hI : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) (by norm_num))
  have hFi : (∫⁻ t, ‖c * t ^ (-(1 / 2 : ℝ))‖ₑ ∂μ) < ⊤ :=
    (hI.const_mul c).hasFiniteIntegral
  have hFin : (∫⁻ t, ENNReal.ofReal (c * t ^ (-(1 / 2 : ℝ))) ∂μ) ≠ ∞ := by
    refine ((lintegral_mono fun t => ?_).trans_lt hFi).ne
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hlim : Tendsto (fun ε : ℝ => ∫⁻ t, ‖f ε t‖ₑ ^ q ∂μ) (𝓝[>] 0) (𝓝 0) := by
    rw [← lintegral_zero (α := ℝ) (μ := μ)]
    apply tendsto_lintegral_filter_of_dominated_convergence'
      (fun t => ENNReal.ofReal (c * t ^ (-(1 / 2 : ℝ)))) ?_ ?_ hFin ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hmeas ε hε).enorm.pow_const q
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
      exact ENNReal.ofReal_le_ofReal (hD ε hε t ht)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have h0 : Tendsto (fun ε => f ε t) (𝓝[>] 0) (𝓝 0) := by
        have h := (tendsto_sigmaSq_tail hρ ht.1).add_const (Real.log t / (8 * Real.pi))
        have e : -Real.log t / (8 * Real.pi) + Real.log t / (8 * Real.pi) = 0 := by ring
        rwa [e] at h
      have hΦ : Continuous fun x : ℝ => ‖x‖ₑ ^ q :=
        (ENNReal.continuous_rpow_const (y := q)).comp continuous_enorm
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hq0] using (hΦ.tendsto 0).comp h0
  have hcong : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫⁻ t, ‖f ε t‖ₑ ^ q ∂μ) ^ (1 / q) = eLpNorm (f ε) p μ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt (hmeas ε hε)).symm
  refine Tendsto.congr' hcong ?_
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 1 / q)] using
    ((ENNReal.continuous_rpow_const (y := 1 / q)).tendsto 0).comp hlim

/-- The entire flat covariance subtraction converges in finite time `L^p` to the
logarithm plus the unweighted periodic defect. The limit is independent of the mollifier. -/
theorem tendsto_eLpNorm_flatVariance_sub_sigmaSq {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) :
    Tendsto (fun ε : ℝ => eLpNorm (fun t =>
      ((∫ r in (0 : ℝ)..t, rhoEps ρ ε r ^ 2 * torusHeatKernel (2 * r) 0) - sigmaSq ρ ε) -
      (Real.log t / (8 * Real.pi) + ∫ r in (0 : ℝ)..t, flatHeatVarianceDefect r))
        p (volume.restrict (Ioc 0 T))) (𝓝[>] 0) (𝓝 0) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let F (ε t : ℝ) :=
    (∫ r in t..1, rhoEps ρ ε r ^ 2 / (8 * Real.pi * r)) + Real.log t / (8 * Real.pi)
  let G (ε t : ℝ) := (∫ r in (0 : ℝ)..t, rhoEps ρ ε r ^ 2 * flatHeatVarianceDefect r) -
    ∫ r in (0 : ℝ)..t, flatHeatVarianceDefect r
  let H (ε t : ℝ) :=
    ((∫ r in (0 : ℝ)..t, rhoEps ρ ε r ^ 2 * torusHeatKernel (2 * r) 0) - sigmaSq ρ ε) -
      (Real.log t / (8 * Real.pi) + ∫ r in (0 : ℝ)..t, flatHeatVarianceDefect r)
  change Tendsto (fun ε => eLpNorm (H ε) p μ) (𝓝[>] 0) (𝓝 0)
  obtain ⟨C, hC, hbound⟩ := exists_abs_integral_cutoff_flatHeatVarianceDefect_sub_le
  have hμ : μ univ ≤ 1 := by
    rw [show μ univ = volume (Ioc 0 T) by simp [μ], Real.volume_Ioc, sub_zero]
    simpa using ENNReal.ofReal_le_ofReal hT1
  have hmass : μ univ ^ p.toReal⁻¹ ≤ 1 := by
    simpa only [ENNReal.one_rpow] using
      ENNReal.rpow_le_rpow hμ (inv_nonneg.mpr ENNReal.toReal_nonneg)
  have hsub : Ioc (0 : ℝ) T ⊆ uIcc 0 1 := fun t ht => by
    rw [uIcc_of_le zero_le_one]
    exact ⟨ht.1.le, ht.2.trans hT1⟩
  have hMeas {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1) :
      AEStronglyMeasurable (fun t => ∫ r in (0 : ℝ)..t, g r) μ := by
    have hc := (intervalIntegral.continuousOn_primitive_interval' hg left_mem_uIcc).mono hsub
    exact hc.aestronglyMeasurable measurableSet_Ioc
  have hG (ε : ℝ) (hε : 0 < ε) : eLpNorm (G ε) p μ ≤ ENNReal.ofReal (C * (2 * ε ^ 2) ^ 10) := by
    have hMG : AEStronglyMeasurable (G ε) μ :=
      (hMeas (intervalIntegrable_cutoff_flatHeatVarianceDefect hρ ε zero_le_one le_rfl)).sub
        (hMeas (intervalIntegrable_flatHeatVarianceDefect zero_le_one le_rfl))
    have hb : ∀ᵐ t ∂μ, ‖G ε t‖ ≤ C * (2 * ε ^ 2) ^ 10 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs]
      exact hbound ρ hρ ε hε t ⟨ht.1.le, ht.2.trans hT1⟩
    exact (eLpNorm_le_of_ae_bound (p := p) hMG hb).trans
      ((mul_le_mul' hmass le_rfl).trans_eq (one_mul _))
  have hF : Tendsto (fun ε => eLpNorm (F ε) p μ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_eLpNorm_sigmaSq_tail_add_log hρ hT hT1 hp hpt
  have hpoly : Continuous (fun ε : ℝ => C * (2 * ε ^ 2) ^ 10) :=
    (((continuous_pow 2).const_mul 2).pow 10).const_mul C
  have hδ : Tendsto (fun ε => ENNReal.ofReal (C * (2 * ε ^ 2) ^ 10)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using
      ((ENNReal.continuous_ofReal.comp hpoly).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hlim := hF.add hδ
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hEq : H ε =ᵐ[μ] -F ε + G ε := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change H ε t = -(F ε t) + G ε t
    dsimp [H, F, G]
    rw [integral_flatVariance_sub_sigmaSq_eq hρ hε ht.1.le (ht.2.trans hT1)]
    ring
  rw [eLpNorm_congr_ae hEq]
  exact (eLpNorm_add_le hp).trans (by rw [eLpNorm_neg]; exact add_le_add le_rfl (hG ε hε))

/-- `∫_{𝕋²} (∂_j p_r(x - y))² dy - (32 π r²)⁻¹` (TeX L11080, L11841). -/
@[expose] noncomputable def flatHeatGradientVarianceDefect (x : Torus2) (j : Fin 2) (r : ℝ) :
    ℝ :=
  (∫ y, torusPartial j (torusHeatKernel r) (x - y) ^ 2) - (32 * Real.pi * r ^ 2)⁻¹

/-- `∫₀ᵗ (ρ_ε ∗ χ_K)(s) (ρ_ε χ_L)(s) R_{x,j}(s) ds` (TeX L11847). -/
@[expose] noncomputable def rhoEpsBandGradientRemainder (ρ χ : ℝ → ℝ) (ε K L : ℝ)
    (x : Torus2) (j : Fin 2) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, rhoEpsDyadicCutoffConv ρ ε χ K s * (rhoEps ρ ε s * dyadicCutoffN χ L s) *
    flatHeatGradientVarianceDefect x j s

/-- `∫₀ᵗ (Iχ_K)(s) χ_L(s) R_{x,j}(s) ds`, the `ε → 0` limit of each pair. -/
@[expose] noncomputable def primitiveBandGradientRemainder (χ : ℝ → ℝ) (K L : ℝ)
    (x : Torus2) (j : Fin 2) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, dyadicCutoffPrimitive χ K s * dyadicCutoffN χ L s *
    flatHeatGradientVarianceDefect x j s

/-- The checked diagonal estimate, restated for the defect. -/
theorem exists_abs_flatHeatGradientVarianceDefect_le :
    ∃ C > 0, ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → ∀ (x : Torus2) (j : Fin 2),
      |flatHeatGradientVarianceDefect x j r| ≤ C * r ^ 10 :=
  Proofs.exists_abs_integral_sq_torusPartial_torusHeatKernel_sub_sub_le

/-! ### Continuity of the defect in positive time -/

private theorem continuousOn_circle_gradient_coefficient :
    ContinuousOn (fun r : ℝ => -(iteratedDeriv 2
        (fun u : ℝ => circleHeatKernel (2 * r) (u : AddCircle (2 * Real.pi))) 0 *
          circleHeatKernel (2 * r) 0)) (Ioi 0) := by
  let f : ℝ → ℝ := fun τ => circleHeatKernel τ ((0 : ℝ) : AddCircle (2 * Real.pi))
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Ioi 0) :=
    contDiffOn_circleHeatKernel_lift.comp
      (contDiffOn_id.prodMk (contDiffOn_const (c := (0 : ℝ)))) fun τ hτ => ⟨hτ, mem_univ _⟩
  have hdf : ContinuousOn (deriv f) (Ioi 0) :=
    hf.continuousOn_deriv_of_isOpen isOpen_Ioi (by simp)
  have h2 : MapsTo (fun r : ℝ => 2 * r) (Ioi 0) (Ioi 0) := fun r hr => mul_pos two_pos hr
  have h2c : ContinuousOn (fun r : ℝ => 2 * r) (Ioi 0) :=
    (continuous_const.mul continuous_id).continuousOn
  refine ((hdf.comp h2c h2).mul (hf.continuousOn.comp h2c h2)).neg.congr fun r hr => ?_
  have h2r : (0 : ℝ) < 2 * r := mul_pos two_pos hr
  rw [← deriv_circleHeatKernel (2 * r) 0 h2r]
  rfl

theorem continuousOn_flatHeatGradientVarianceDefect (x : Torus2) (j : Fin 2) :
    ContinuousOn (flatHeatGradientVarianceDefect x j) (Ioi 0) := by
  have hP : ContinuousOn (fun r : ℝ => (32 * Real.pi * r ^ 2)⁻¹) (Ioi 0) :=
    (continuousOn_const.mul (continuousOn_id.pow 2)).inv₀ fun r hr =>
      (mul_pos (by positivity) (pow_pos (show (0 : ℝ) < r from hr) 2)).ne'
  refine (continuousOn_circle_gradient_coefficient.sub hP).congr fun r hr => ?_
  have h := integral_sq_torusPartial_torusHeatKernel_sub (show (0 : ℝ) < r from hr) x j
  simp only [flatHeatGradientVarianceDefect, h, Pi.sub_apply]

/-- The diagonal remainder of `object:eq-explicit-integrals-p0b` (TeX L11847–11849), with the
factor `1/(32π)` absorbed into the exact covariance defect,
summed with the dyadic cutoffs over an arbitrary set `S` of index pairs. Both families are
summable, the limit is bounded, and the mollified sum converges at rate `ε^{2ν}`. The
constant is uniform in `ρ ∈ 𝒫`, `χ`, `ε`, `S`, `x`, `j` and `0 ≤ t ≤ 1/2`. -/
theorem exists_bandGradientRemainder_tsum_sub_le {ν : ℝ} (hν : 0 < ν) (hν₁ : ν < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass → χ ∈ dyadicCutoffClass →
      ∀ {ε : ℝ}, 0 < ε → ∀ (S : Set (ℕ × ℕ)) (x : Torus2) (j : Fin 2) {t : ℝ},
        0 ≤ t → t ≤ 1 / 2 →
        Summable (S.indicator fun p =>
          rhoEpsBandGradientRemainder ρ χ ε ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) x j t) ∧
        Summable (S.indicator fun p =>
          primitiveBandGradientRemainder χ ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) x j t) ∧
        |∑' p, S.indicator (fun p =>
            primitiveBandGradientRemainder χ ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) x j t) p| ≤ C ∧
        |(∑' p, S.indicator (fun p =>
            rhoEpsBandGradientRemainder ρ χ ε ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) x j t) p) -
          ∑' p, S.indicator (fun p =>
            primitiveBandGradientRemainder χ ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) x j t) p| ≤
          C * ε ^ (2 * ν) := by
  obtain ⟨Cw, hCw, hb⟩ := exists_abs_flatHeatGradientVarianceDefect_le
  obtain ⟨C, hC, hgen⟩ := exists_weightedBand_tsum_sub_le hν.le hν₁ hCw.le
  refine ⟨C, hC, ?_⟩
  intro ρ χ hρ hχ ε hε S x j t ht ht1
  exact hgen (continuousOn_flatHeatGradientVarianceDefect x j)
    (fun r hr hr2 => hb r hr hr2 x j) hρ hχ hε S ht ht1

/-- The positive-time diagonal covariance defect is independent of center and coordinate. -/
theorem flatHeatGradientVarianceDefect_eq_center_zero {r : ℝ} (hr : 0 < r)
    (x : Torus2) (j : Fin 2) :
    flatHeatGradientVarianceDefect x j r = flatHeatGradientVarianceDefect 0 0 r := by
  simp only [flatHeatGradientVarianceDefect, integral_sq_torusPartial_torusHeatKernel_sub hr]

private theorem primitiveBandGradientRemainder_eq_center_zero
    (χ : ℝ → ℝ) (K L : ℝ) (x : Torus2) (j : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    primitiveBandGradientRemainder χ K L x j t = primitiveBandGradientRemainder χ K L 0 0 t := by
  simp only [primitiveBandGradientRemainder, intervalIntegral.integral_of_le ht]
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs => by
    rw [flatHeatGradientVarianceDefect_eq_center_zero hs.1 x j]

/-- The summed mollified contribution of the diagonal covariance defect. -/
@[expose] noncomputable def bandGradientRemainderMollifiedSum (ρ χ : ℝ → ℝ) (ε : ℝ)
    (S : Set (ℕ × ℕ)) (x : Torus2) (j : Fin 2) (t : ℝ) : ℝ :=
  ∑' p, S.indicator (fun p =>
    rhoEpsBandGradientRemainder ρ χ ε ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) x j t) p

/-- The limiting correction for the diagonal defect, as a function of time. -/
@[expose] noncomputable def bandGradientRemainderCorrection (χ : ℝ → ℝ)
    (S : Set (ℕ × ℕ)) (t : ℝ) : ℝ :=
  ∑' p, S.indicator (fun p =>
    primitiveBandGradientRemainder χ ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) 0 0 t) p

private theorem aestronglyMeasurable_indicator_tsum_bandPairs
    {f : ℕ × ℕ → ℝ → ℝ} {S : Set (ℕ × ℕ)} {T : ℝ}
    (hf : ∀ p, ContinuousOn (f p) (Icc 0 T)) :
    AEStronglyMeasurable (fun t => ∑' p, S.indicator (fun p => f p t) p)
      (volume.restrict (Icc 0 T)) := by
  apply AEMeasurable.aestronglyMeasurable
  refine AEMeasurable.tsum fun p => ?_
  by_cases hp : p ∈ S
  · simpa only [Set.indicator_of_mem hp] using
      ((hf p).aestronglyMeasurable measurableSet_Icc).aemeasurable
  · simpa only [Set.indicator_of_notMem hp] using
      (aemeasurable_const (b := (0 : ℝ)) :
        AEMeasurable (fun _ : ℝ => (0 : ℝ)) (volume.restrict (Icc 0 T)))

/-- The diagonal periodization error converges in the time norm at rate `ε^{2ν}`,
with a bounded time-dependent correction independent of center, coordinate and mollifier.
The result applies to the resonant set of pairs in TeX L11847–11853. -/
theorem exists_eLpNorm_bandGradientRemainderMollifiedSum_sub_le {ν : ℝ}
    (hν : 0 < ν) (hν₁ : ν < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass → χ ∈ dyadicCutoffClass →
      ∀ {ε : ℝ}, 0 < ε → ∀ (S : Set (ℕ × ℕ)) (x : Torus2) (j : Fin 2)
        {T : ℝ}, 0 ≤ T → T ≤ 1 / 2 → ∀ p : ℝ≥0∞,
        MemLp (bandGradientRemainderCorrection χ S) ⊤ (volume.restrict (Icc 0 T)) ∧
        eLpNorm (fun t => bandGradientRemainderMollifiedSum ρ χ ε S x j t -
          bandGradientRemainderCorrection χ S t) p (volume.restrict (Icc 0 T)) ≤
            ENNReal.ofReal (C * ε ^ (2 * ν)) := by
  obtain ⟨C, hC, hSum⟩ := exists_bandGradientRemainder_tsum_sub_le hν hν₁
  obtain ⟨Cw, _hCw, hb⟩ := exists_abs_flatHeatGradientVarianceDefect_le
  refine ⟨C, hC, ?_⟩
  intro ρ χ hρ hχ ε hε S x j T hT hT₁ p
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  have hMass : μ univ ≤ 1 := by
    dsimp only [μ]
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
    exact ENNReal.ofReal_le_one.mpr (hT₁.trans (by norm_num))
  have hSize (q : ℝ≥0∞) : μ univ ^ q.toReal⁻¹ ≤ 1 := by
    simpa only [ENNReal.one_rpow] using
      ENNReal.rpow_le_rpow hMass (inv_nonneg.mpr (ENNReal.toReal_nonneg (a := q)))
  have hMeasC : AEStronglyMeasurable (bandGradientRemainderCorrection χ S) μ := by
    unfold bandGradientRemainderCorrection
    refine aestronglyMeasurable_indicator_tsum_bandPairs fun a => ?_
    exact continuousOn_weightedDyadicCutoffPrimitive hχ
      (continuous_dyadicCutoffPrimitive hχ ((2 : ℝ) ^ a.1))
      (continuousOn_flatHeatGradientVarianceDefect 0 0) (fun r hr hr' => hb r hr hr' 0 0)
      hT hT₁
  have hMeasA : AEStronglyMeasurable (bandGradientRemainderMollifiedSum ρ χ ε S x j) μ := by
    unfold bandGradientRemainderMollifiedSum
    refine aestronglyMeasurable_indicator_tsum_bandPairs fun a => ?_
    have hA := (continuous_rhoEpsDyadicCutoffConv hρ hχ ε ((2 : ℝ) ^ a.1)).mul
      (continuous_rhoEps hρ ε)
    change ContinuousOn (fun t => ∫ s in (0 : ℝ)..t,
      rhoEpsDyadicCutoffConv ρ ε χ ((2 : ℝ) ^ a.1) s *
        (rhoEps ρ ε s * dyadicCutoffN χ ((2 : ℝ) ^ a.2) s) *
        flatHeatGradientVarianceDefect x j s) (Icc 0 T)
    simpa only [Pi.mul_apply, mul_assoc] using
      continuousOn_weightedDyadicCutoffPrimitive hχ (L := (2 : ℝ) ^ a.2) hA
        (continuousOn_flatHeatGradientVarianceDefect x j) (fun r hr hr' => hb r hr hr' x j)
        hT hT₁
  have hBoundC : ∀ᵐ t ∂μ, ‖bandGradientRemainderCorrection χ S t‖ ≤ C := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := T))]
      with t ht
    rw [Real.norm_eq_abs, bandGradientRemainderCorrection]
    exact (hSum hρ hχ hε S 0 0 ht.1 (ht.2.trans hT₁)).2.2.1
  have hBoundA : ∀ᵐ t ∂μ, ‖bandGradientRemainderMollifiedSum ρ χ ε S x j t -
      bandGradientRemainderCorrection χ S t‖ ≤ C * ε ^ (2 * ν) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := T))]
      with t ht
    rw [Real.norm_eq_abs, bandGradientRemainderMollifiedSum, bandGradientRemainderCorrection]
    have h := (hSum hρ hχ hε S x j ht.1 (ht.2.trans hT₁)).2.2.2
    simp_rw [primitiveBandGradientRemainder_eq_center_zero χ _ _ x j ht.1] at h
    exact h
  have hNormC : eLpNorm (bandGradientRemainderCorrection χ S) ⊤ μ ≤ ENNReal.ofReal C :=
    (eLpNorm_le_of_ae_bound hMeasC hBoundC).trans
      (by simpa only [one_mul] using mul_le_mul_left (hSize ⊤) (ENNReal.ofReal C))
  refine ⟨memLp_iff.mpr (hNormC.trans_lt ENNReal.ofReal_lt_top), ?_⟩
  exact (eLpNorm_le_of_ae_bound (hMeasA.sub hMeasC) hBoundA).trans
    (by simpa only [one_mul] using
      mul_le_mul_left (hSize p) (ENNReal.ofReal (C * ε ^ (2 * ν))))

end YangMillsGlobal

end
