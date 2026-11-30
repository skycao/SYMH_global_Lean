/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryPacketVocabulary
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Global.AdmissibleRestartHiggs
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Stochastic.JumpCurlDiv
import YangMillsGlobal.Stochastic.RefinedExpectations
import YangMillsGlobal.Stochastic.RefinedUhSingularStart
import YangMillsGlobal.Stochastic.SlabTestDensity
import YangMillsGlobal.YMFlow.RoughBackgroundLinearJetBounds

/-! # Internal rough-jump estimates for the ordinary forecast -/

public section

namespace YangMillsGlobal

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-- Internal (#100; C7). The integral of one incoming power on the open time slab. -/
private theorem roughJump_lintegral_rpow_internal {T p : ℝ} (hT : 0 < T) (hp : -1 < p) :
    (∫⁻ r in Ioo (0 : ℝ) T, ENNReal.ofReal (r ^ p)) =
      ENNReal.ofReal (T ^ (p + 1) / (p + 1)) := by
  have hi : IntervalIntegrable (fun r : ℝ => r ^ p) volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' hp
  rw [restrict_Ioo_eq_restrict_Ioc, ← ofReal_integral_eq_lintegral_ofReal hi.1]
  · rw [← intervalIntegral.integral_of_le hT.le, integral_rpow (Or.inl hp),
      Real.zero_rpow (by linarith), sub_zero]
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
    exact Real.rpow_nonneg hr.1.le _

/-- Internal (#100; C7). The corresponding integral measured back from the jump time. -/
private theorem roughJump_lintegral_lag_rpow_internal {T p : ℝ} (hT : 0 < T) (hp : -1 < p) :
    (∫⁻ r in Ioo (0 : ℝ) T, ENNReal.ofReal ((T - r) ^ p)) =
      ENNReal.ofReal (T ^ (p + 1) / (p + 1)) := by
  have hi : IntervalIntegrable (fun r : ℝ => (T - r) ^ p) volume 0 T := by
    simpa only [sub_self, sub_zero] using
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) hp).comp_sub_left T).symm
  rw [restrict_Ioo_eq_restrict_Ioc, ← ofReal_integral_eq_lintegral_ofReal hi.1]
  · rw [← intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_comp_sub_left (fun r : ℝ => r ^ p), sub_self, sub_zero,
      integral_rpow (Or.inl hp), Real.zero_rpow (by linarith), sub_zero]
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
    exact Real.rpow_nonneg (sub_nonneg.mpr hr.2) _

/-- Internal (#100; C7). A beta-weight majorant obtained by splitting at half the incoming time. -/
theorem roughJump_lintegral_beta_weight_internal {T p q : ℝ} (hT : 0 < T)
    (hp : -1 < p) (hp₀ : p ≤ 0) (hq : -1 < q) (hq₀ : q ≤ 0) :
    (∫⁻ r in Ioo (0 : ℝ) T, ENNReal.ofReal (r ^ p * (T - r) ^ q)) ≤
      ENNReal.ofReal (((1 / 2 : ℝ) ^ q / (p + 1) + (1 / 2 : ℝ) ^ p / (q + 1)) *
        T ^ (p + q + 1)) := by
  let f (r : ℝ) := ENNReal.ofReal ((T / 2) ^ q * r ^ p)
  let g (r : ℝ) := ENNReal.ofReal ((T / 2) ^ p * (T - r) ^ q)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    (measurable_const.mul (measurable_id.pow_const p))
  have hg : Measurable g := ENNReal.measurable_ofReal.comp
    (measurable_const.mul ((measurable_const.sub measurable_id).pow_const q))
  calc
    _ ≤ ∫⁻ r in Ioo (0 : ℝ) T, f r + g r := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
      have hlag : 0 < T - r := sub_pos.mpr hr.2
      rcases le_total r (T / 2) with h | h
      · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_add_right le_rfl)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos
          (half_pos hT) (by linarith) hq₀) (Real.rpow_nonneg hr.1.le _)
      · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_add_left le_rfl)
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (half_pos hT) h hp₀)
          (Real.rpow_nonneg hlag.le _)
    _ = _ := by
      rw [lintegral_add_left hf]
      have hf' : (∫⁻ r in Ioo (0 : ℝ) T, f r) =
          ENNReal.ofReal ((T / 2) ^ q * (T ^ (p + 1) / (p + 1))) := by
        simp only [f, ENNReal.ofReal_mul (Real.rpow_nonneg (half_pos hT).le _)]
        have hm : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ p)) :=
          ENNReal.measurable_ofReal.comp (measurable_id.pow_const p)
        rw [lintegral_const_mul _ hm, roughJump_lintegral_rpow_internal hT hp]
      have hg' : (∫⁻ r in Ioo (0 : ℝ) T, g r) =
          ENNReal.ofReal ((T / 2) ^ p * (T ^ (q + 1) / (q + 1))) := by
        simp only [g, ENNReal.ofReal_mul (Real.rpow_nonneg (half_pos hT).le _)]
        have hm : Measurable (fun r : ℝ => ENNReal.ofReal ((T - r) ^ q)) :=
          ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).pow_const q)
        rw [lintegral_const_mul _ hm, roughJump_lintegral_lag_rpow_internal hT hq]
      have hp' : 0 < p + 1 := by linarith
      have hq' : 0 < q + 1 := by linarith
      rw [hf', hg', ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      rw [show T / 2 = (1 / 2 : ℝ) * T by ring,
        Real.mul_rpow (by norm_num : 0 ≤ (1 / 2 : ℝ)) hT.le,
        Real.mul_rpow (by norm_num : 0 ≤ (1 / 2 : ℝ)) hT.le, add_mul]
      congr 1
      · rw [← mul_div_assoc, mul_assoc, ← Real.rpow_add hT,
          show q + (p + 1) = p + q + 1 by ring]
        ring
      · rw [← mul_div_assoc, mul_assoc, ← Real.rpow_add hT,
          show p + (q + 1) = p + q + 1 by ring]
        ring

/-- Internal (#100; C7). The shifted beta weight retains a prescribed power of the lag. -/
private theorem roughJump_lintegral_shifted_beta_internal {T b p q e : ℝ}
    (hT : 0 < T) (hb : 0 < b) (hp : -1 < p) (hp₀ : p ≤ 0)
    (hq : -1 < q) (hq₀ : q ≤ 0) (he : e ≤ 0) :
    (∫⁻ r in Ioo (0 : ℝ) T, ENNReal.ofReal (r ^ p * (T + b - r) ^ (q + e))) ≤
      ENNReal.ofReal (((1 / 2 : ℝ) ^ q / (p + 1) + (1 / 2 : ℝ) ^ p / (q + 1)) *
        T ^ (p + q + 1) * b ^ e) := by
  have hm : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ p * (T - r) ^ q)) :=
    ENNReal.measurable_ofReal.comp ((measurable_id.pow_const p).mul
      ((measurable_const.sub measurable_id).pow_const q))
  calc
    _ ≤ ∫⁻ r in Ioo (0 : ℝ) T, ENNReal.ofReal (r ^ p * (T - r) ^ q) *
        ENNReal.ofReal (b ^ e) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hr.1.le _)
        (Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) _))]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.rpow_add (by linarith [hr.2] : 0 < T + b - r), mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_
        (Real.rpow_nonneg (by linarith [hr.2] : 0 ≤ T + b - r) _)
        (Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) _)) (Real.rpow_nonneg hr.1.le _)
      · exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hr.2) (by linarith) hq₀
      · exact Real.rpow_le_rpow_of_nonpos hb (by linarith [hr.2]) he
    _ ≤ _ := by
      rw [lintegral_mul_const _ hm, ENNReal.ofReal_mul]
      · exact mul_le_mul_left (roughJump_lintegral_beta_weight_internal hT hp hp₀ hq hq₀) _
      · have hp' : 0 < p + 1 := by linarith
        have hq' : 0 < q + 1 := by linarith
        positivity

/-- Internal (#100; C7). The squared time weight for the derivative on the response. -/
theorem roughJump_response_weight_internal {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 8) :
    ∃ C > (0 : ℝ), ∀ {T b : ℝ}, 0 < T → 0 < b →
      (∫⁻ r in Ioo (0 : ℝ) T,
        ENNReal.ofReal (r ^ (-3 / 4 - κ) * (T + b - r) ^ (-1 / 2 : ℝ))) ≤
        ENNReal.ofReal (C * T ^ (1 / 8 : ℝ) * b ^ (-3 / 8 - κ)) := by
  let p := -3 / 4 - κ
  let q := -1 / 8 + κ
  have hp : -1 < p := by dsimp [p]; linarith
  have hq : -1 < q := by dsimp [q]; linarith
  have hp' : 0 < p + 1 := by linarith
  have hq' : 0 < q + 1 := by linarith
  refine ⟨(1 / 2 : ℝ) ^ q / (p + 1) + (1 / 2 : ℝ) ^ p / (q + 1), by positivity, ?_⟩
  intro T b hT hb
  have h := roughJump_lintegral_shifted_beta_internal (p := p) (q := q) (e := -3 / 8 - κ)
    hT hb hp (by dsimp [p]; linarith) hq (by dsimp [q]; linarith) (by linarith)
  rw [show q + (-3 / 8 - κ) = -1 / 2 by dsimp [q]; ring,
    show p + q + 1 = 1 / 8 by dsimp [p, q]; ring] at h
  exact h

/-- Internal (#100; C7). The squared time weight for the undifferentiated curvature bracket. -/
theorem roughJump_bracket_weight_internal {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 8) :
    ∃ C > (0 : ℝ), ∀ {T b : ℝ}, 0 < T → 0 < b →
      (∫⁻ r in Ioo (0 : ℝ) T,
        ENNReal.ofReal (r ^ (-1 / 2 - κ) * (T + b - r) ^ (-1 / 2 : ℝ))) ≤
        ENNReal.ofReal (C * T ^ (1 / 4 : ℝ) * b ^ (-1 / 4 - κ)) := by
  let p := -1 / 2 - κ
  let q := -1 / 4 + κ
  have hp : -1 < p := by dsimp [p]; linarith
  have hq : -1 < q := by dsimp [q]; linarith
  have hp' : 0 < p + 1 := by linarith
  have hq' : 0 < q + 1 := by linarith
  refine ⟨(1 / 2 : ℝ) ^ q / (p + 1) + (1 / 2 : ℝ) ^ p / (q + 1), by positivity, ?_⟩
  intro T b hT hb
  have h := roughJump_lintegral_shifted_beta_internal (p := p) (q := q) (e := -1 / 4 - κ)
    hT hb hp (by dsimp [p]; linarith) hq (by dsimp [q]; linarith) (by linarith)
  rw [show q + (-1 / 4 - κ) = -1 / 2 by dsimp [q]; ring,
    show p + q + 1 = 1 / 4 by dsimp [p, q]; ring] at h
  exact h

/-- Internal (#100; C7). Bound a source endpoint singularity by the two beta weights. -/
private theorem roughJump_lintegral_source_split_internal {T p q : ℝ} (hT : 0 < T)
    (hp : -1 / 2 < p) (hp₀ : p ≤ 0) (hq : -1 / 2 < q) (hq₀ : q ≤ 0) :
    let c (u v : ℝ) := (1 / 2 : ℝ) ^ v / (u + 1) + (1 / 2 : ℝ) ^ u / (v + 1)
    (∫⁻ r in Ioo (0 : ℝ) T,
      ENNReal.ofReal (r ^ p * (min r (T - r)) ^ (-1 / 2 : ℝ) * (T - r) ^ q)) ≤
      ENNReal.ofReal ((c (p - 1 / 2) q + c p (q - 1 / 2)) * T ^ (p + q + 1 / 2)) := by
  let f (r : ℝ) := ENNReal.ofReal (r ^ (p - 1 / 2) * (T - r) ^ q)
  let g (r : ℝ) := ENNReal.ofReal (r ^ p * (T - r) ^ (q - 1 / 2))
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    ((measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _))
  let c (u v : ℝ) := (1 / 2 : ℝ) ^ v / (u + 1) + (1 / 2 : ℝ) ^ u / (v + 1)
  have hfg (u v : ℝ) (hu : -1 < u) (hv : -1 < v) : 0 ≤ c u v := by
    have h₁ : 0 < u + 1 := by linarith
    have h₂ : 0 < v + 1 := by linarith
    dsimp [c]
    positivity
  calc
    _ ≤ ∫⁻ r in Ioo (0 : ℝ) T, f r + g r := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
      rcases le_total r (T - r) with h | h
      · rw [min_eq_left h, ← Real.rpow_add hr.1, show p + -1 / 2 = p - 1 / 2 by ring]
        exact le_add_right (le_rfl (a := f r))
      · rw [min_eq_right h, mul_assoc, mul_comm ((T - r) ^ (-1 / 2 : ℝ)),
          ← Real.rpow_add (sub_pos.mpr hr.2), show q + -1 / 2 = q - 1 / 2 by ring]
        exact le_add_left (le_rfl (a := g r))
    _ ≤ _ := by
      dsimp only
      rw [lintegral_add_left hf, add_mul, ENNReal.ofReal_add
        (mul_nonneg (hfg _ _ (by linarith) (by linarith)) (Real.rpow_nonneg hT.le _))
        (mul_nonneg (hfg _ _ (by linarith) (by linarith)) (Real.rpow_nonneg hT.le _))]
      refine add_le_add ?_ ?_
      · simpa only [f, c, show p - 1 / 2 + q + 1 = p + q + 1 / 2 by ring] using
          roughJump_lintegral_beta_weight_internal hT
            (by linarith : -1 < p - 1 / 2) (by linarith) (by linarith : -1 < q) hq₀
      · simpa only [g, c, show p + (q - 1 / 2) + 1 = p + q + 1 / 2 by ring] using
          roughJump_lintegral_beta_weight_internal hT
            (by linarith : -1 < p) hp₀ (by linarith : -1 < q - 1 / 2) (by linarith)

/-- Internal (#100; C7). The time weight for the derivative on the incoming scalar kernel. -/
theorem roughJump_sourceDerivative_weight_internal {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 8) :
    ∃ C > (0 : ℝ), ∀ {T b : ℝ}, 0 < T → 0 < b →
      (∫⁻ r in Ioo (0 : ℝ) T, ENNReal.ofReal (r ^ (-1 / 4 - κ / 2) *
        (min r (T - r)) ^ (-1 / 2 : ℝ) * (T + b - r) ^ (-1 / 4 : ℝ))) ≤
        ENNReal.ofReal (C * T ^ (1 / 8 : ℝ) * b ^ (-1 / 8 - κ / 2)) := by
  let p := -1 / 4 - κ / 2
  have hp : -1 / 2 < p := by dsimp [p]; linarith
  have hp₀ : p ≤ 0 := by dsimp [p]; linarith
  let c (u v : ℝ) := (1 / 2 : ℝ) ^ v / (u + 1) + (1 / 2 : ℝ) ^ u / (v + 1)
  let A := c (p - 1 / 2) 0 + c p (0 - 1 / 2)
  let B := c (p - 1 / 2) (-1 / 4) + c p (-1 / 4 - 1 / 2)
  have hA : 0 < A := by
    have h₁ : 0 < p - 1 / 2 + 1 := by linarith
    have h₂ : 0 < p + 1 := by linarith
    dsimp [A, c]
    norm_num
    positivity
  have hB : 0 < B := by
    have h₁ : 0 < p - 1 / 2 + 1 := by linarith
    have h₂ : 0 < p + 1 := by linarith
    dsimp [B, c]
    norm_num
    positivity
  refine ⟨A + B, by positivity, ?_⟩
  intro T b hT hb
  let f (r : ℝ) := r ^ p * (min r (T - r)) ^ (-1 / 2 : ℝ)
  have hf : Measurable (fun r => ENNReal.ofReal (f r)) := ENNReal.measurable_ofReal.comp
    ((measurable_id.pow_const _).mul
      ((measurable_id.min (measurable_const.sub measurable_id)).pow_const _))
  rcases le_total T b with h | h
  · have htime : T ^ (1 / 4 - κ / 2) * b ^ (-1 / 4 : ℝ) ≤
        T ^ (1 / 8 : ℝ) * b ^ (-1 / 8 - κ / 2) := by
      rw [show 1 / 4 - κ / 2 = 1 / 8 + (1 / 8 - κ / 2) by ring, Real.rpow_add hT,
        mul_assoc, show -1 / 8 - κ / 2 = (1 / 8 - κ / 2) + (-1 / 4) by ring,
        Real.rpow_add hb]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hT.le h (by linarith)) (by positivity)) (by positivity)
    change (∫⁻ r in Ioo (0 : ℝ) T, ENNReal.ofReal (f r * (T + b - r) ^ (-1 / 4 : ℝ))) ≤ _
    calc
      _ ≤ ∫⁻ r in Ioo (0 : ℝ) T, ENNReal.ofReal (f r) * ENNReal.ofReal (b ^ (-1 / 4 : ℝ)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
        have hf₀ : 0 ≤ f r := mul_nonneg (Real.rpow_nonneg hr.1.le _)
          (Real.rpow_nonneg (le_min hr.1.le (sub_nonneg.mpr hr.2.le)) _)
        rw [← ENNReal.ofReal_mul hf₀]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hb (by linarith [hr.2]) (by norm_num)) hf₀)
      _ ≤ ENNReal.ofReal (A * T ^ (1 / 4 - κ / 2) * b ^ (-1 / 4 : ℝ)) := by
        rw [lintegral_mul_const _ hf, ENNReal.ofReal_mul (by positivity)]
        apply mul_le_mul_left
        simpa only [f, Real.rpow_zero, mul_one, A, c,
          show p + 0 + 1 / 2 = 1 / 4 - κ / 2 by dsimp [p]; ring] using
          roughJump_lintegral_source_split_internal hT hp hp₀
            (by norm_num : -1 / 2 < (0 : ℝ)) le_rfl
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul (le_add_of_nonneg_right hB.le) htime (by positivity) (by positivity))
  · have htime : T ^ (-(κ / 2)) ≤ T ^ (1 / 8 : ℝ) * b ^ (-1 / 8 - κ / 2) := by
      rw [show -(κ / 2) = (1 / 8) + (-1 / 8 - κ / 2) by ring, Real.rpow_add hT]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hb h (by linarith))
        (by positivity)
    change (∫⁻ r in Ioo (0 : ℝ) T, ENNReal.ofReal (f r * (T + b - r) ^ (-1 / 4 : ℝ))) ≤ _
    calc
      _ ≤ ∫⁻ r in Ioo (0 : ℝ) T, ENNReal.ofReal (f r * (T - r) ^ (-1 / 4 : ℝ)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hr.2) (by linarith) (by norm_num))
          (mul_nonneg (Real.rpow_nonneg hr.1.le _)
            (Real.rpow_nonneg (le_min hr.1.le (sub_nonneg.mpr hr.2.le)) _)))
      _ ≤ ENNReal.ofReal (B * T ^ (-(κ / 2))) := by
        simpa only [f, B, c,
          show p + (-1 / 4) + 1 / 2 = -(κ / 2) by dsimp [p]; ring] using
          roughJump_lintegral_source_split_internal hT hp hp₀
            (by norm_num : -1 / 2 < (-1 / 4 : ℝ)) (by norm_num)
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        rw [mul_assoc]
        exact mul_le_mul (le_add_of_nonneg_left hA.le) htime (by positivity) (by positivity))

/-- Internal (#100; C7). Cauchy–Schwarz pairs the singular curvature weight with the
weighted gradient of the response. -/
theorem roughJump_responseDerivative_cauchy_internal
    {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 8) :
    ∃ C > (0 : ℝ), ∀ {s T b : ℝ}, 0 ≤ s → s < T → 0 < b →
      ∀ (G : ℝ → ℝ≥0∞), AEMeasurable G (volume.restrict (Ioc s T)) →
      (∫⁻ r in Ioc s T, ENNReal.ofReal (r ^ (-(1 + κ) / 2)) * G r ^ (1 / 2 : ℝ)) ^ 2 ≤
        ENNReal.ofReal (C * T ^ (1 / 8 : ℝ) * b ^ (-3 / 8 - κ)) *
          ∫⁻ r in Ioc s T,
            ENNReal.ofReal ((r - s) ^ (-1 / 4 : ℝ) * (T + b - r) ^ (1 / 2 : ℝ)) * G r := by
  obtain ⟨C, hC, hWeight⟩ := roughJump_response_weight_internal hκ hκ'
  refine ⟨C, hC, ?_⟩
  intro s T b hs hsT hb G hG
  let μ := volume.restrict (Ioc s T)
  let w (r : ℝ) := ENNReal.ofReal (r ^ (-3 / 4 - κ) * (T + b - r) ^ (-1 / 2 : ℝ))
  let v (r : ℝ) := ENNReal.ofReal (r ^ (-1 / 4 : ℝ) * (T + b - r) ^ (1 / 2 : ℝ))
  have hw : Measurable w := ENNReal.measurable_ofReal.comp
    ((measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _))
  have hv : Measurable v := ENNReal.measurable_ofReal.comp
    ((measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _))
  have hPair : (∫⁻ r, ENNReal.ofReal (r ^ (-(1 + κ) / 2)) * G r ^ (1 / 2 : ℝ) ∂μ) =
      ∫⁻ r, w r ^ (1 / 2 : ℝ) * (v r * G r) ^ (1 / 2 : ℝ) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
    have hr₀ := hs.trans_lt hr.1
    have hlag : 0 < T + b - r := by linarith [hr.2]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    congr 1
    dsimp only [w, v]
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg
      (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1
    rw [show r ^ (-3 / 4 - κ) * (T + b - r) ^ (-1 / 2 : ℝ) *
        (r ^ (-1 / 4 : ℝ) * (T + b - r) ^ (1 / 2 : ℝ)) =
        (r ^ (-3 / 4 - κ) * r ^ (-1 / 4 : ℝ)) *
          ((T + b - r) ^ (-1 / 2 : ℝ) * (T + b - r) ^ (1 / 2 : ℝ)) by ring,
      ← Real.rpow_add hr₀, ← Real.rpow_add hlag,
      show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring, Real.rpow_zero, mul_one,
      ← Real.rpow_mul hr₀.le]
    congr 1
    ring
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (hw.aemeasurable.pow_const (1 / 2 : ℝ))
    ((hv.aemeasurable.mul hG).pow_const (1 / 2 : ℝ))
  have hPairSq : (∫⁻ r, ENNReal.ofReal (r ^ (-(1 + κ) / 2)) *
        G r ^ (1 / 2 : ℝ) ∂μ) ^ 2 ≤ (∫⁻ r, w r ∂μ) * ∫⁻ r, v r * G r ∂μ := by
    simp only [Pi.mul_apply, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      ENNReal.rpow_one] at hCS
    rw [hPair]
    calc
      _ ≤ ((∫⁻ r, w r ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ r, v r * G r ∂μ) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left' hCS _
      _ = _ := by
        rw [mul_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
          ENNReal.rpow_one]
  apply hPairSq.trans
  refine mul_le_mul' (?_ : (∫⁻ r, w r ∂μ) ≤ _) (?_ : (∫⁻ r, v r * G r ∂μ) ≤ _)
  · dsimp only [μ]
    rw [← restrict_Ioo_eq_restrict_Ioc]
    have hsub : Ioo s T ⊆ Ioo 0 T := fun _ hr => ⟨hs.trans_lt hr.1, hr.2⟩
    exact (lintegral_mono_set hsub).trans
      (hWeight (hs.trans_lt hsT) hb)
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
    have hlag : 0 ≤ T + b - r := by linarith [hr.2]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg hlag _))) _
    exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hr.1) (sub_le_self _ hs) (by norm_num)

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

open scoped ContDiff in
/-- Internal (#100; C7). The derivative on the Duhamel response has the required
square weight after pairing with a curvature correction of size
`r ^ (-(1 + κ) / 2)`. -/
theorem roughJump_duhamel_responseDerivative_internal
    {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 8) :
    ∃ C > (0 : ℝ), ∀ (S : YMHSetting n 𝔤 V) {s T b : ℝ}
      {B : ℝ → Torus2 → Conn} {q : ℝ → Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn}
      {h u : ℝ → Torus2 → Conn},
      0 ≤ s → s < T → 0 < b → b ≤ 1 → T + b ≤ s + 2 →
      IsYMFlowOn S (Ioc s T) B →
      IsCovHeatKernelCurv S S.bracket (T - s) (fun τ => B (s + τ)) q →
      ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => h z.1 (torusProj z.2)) (Icc s T ×ˢ univ) →
      IntervalIntegrable (fun r => ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) volume s T →
      (∀ r ∈ Ioc s T, ∀ x, u r x = ∫ v in s..r, ∫ y, q (v - s) y (r - s) x (h v y)) →
      ∀ x : Torus2,
        let G := fun r => ∫⁻ y, ENNReal.ofReal (torusHeatKernel (T + b - r) (x - y)) *
          ∑ i : Fin 2, ∑ j : Fin 2, ‖covD S.bracket (B r) j (fun z => u r z i) y‖ₑ ^ 2
        let N := ‖S.bracket.toContinuousBilinearMap‖
        let X := ∫ r in s..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
        AEMeasurable G (volume.restrict (Ioc s T)) →
        (∫⁻ r in Ioc s T, ENNReal.ofReal (r ^ (-(1 + κ) / 2)) * G r ^ (1 / 2 : ℝ)) ^ 2 ≤
          ENNReal.ofReal (C * T ^ (1 / 4 : ℝ) * b ^ (-3 / 8 - 2 * κ) *
            (T + b) ^ (1 / 8 : ℝ)) *
          ENNReal.ofReal (Real.exp (2 * N * X)) ^ 2 * (1 + ENNReal.ofReal N * ENNReal.ofReal X) *
          ∫⁻ r in Ioc s T, ∫⁻ y, ‖h r y‖ₑ ^ 2 := by
  obtain ⟨C₁, hC₁, hCS⟩ := roughJump_responseDerivative_cauchy_internal hκ hκ'
  obtain ⟨C₂, hC₂, hGrad⟩ := exists_integral_weighted_covGradient_duhamel_le_eighth_of_Ioc
    (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨C₁ * C₂, by positivity, ?_⟩
  intro S s T b B q h u hs hsT hb hb₁ hTb hB hq hh hInt hu x G N X hG
  have h := hCS hs hsT hb G hG
  have hg := hGrad S hB hq hsT (by linarith : T < T + b) hTb hh hInt hu x
  simp only [show (-(1 / 4) : ℝ) = -1 / 4 by ring] at hg
  change (∫⁻ r in Ioc s T,
      ENNReal.ofReal ((r - s) ^ (-1 / 4 : ℝ) * (T + b - r) ^ (1 / 2 : ℝ)) * G r) ≤ _ at hg
  have hT : 0 < T := hs.trans_lt hsT
  have hTime :
      (C₁ * T ^ (1 / 8 : ℝ) * b ^ (-3 / 8 - κ)) *
        (C₂ * (T - s) ^ (1 / 8 : ℝ) * (T + b - s) ^ (1 / 8 : ℝ)) ≤
      (C₁ * C₂) * T ^ (1 / 4 : ℝ) * b ^ (-3 / 8 - 2 * κ) * (T + b) ^ (1 / 8 : ℝ) := by
    have hLag := Real.rpow_le_rpow_of_exponent_ge hb hb₁
      (show -3 / 8 - 2 * κ ≤ -3 / 8 - κ by linarith)
    have hFirst := Real.rpow_le_rpow (sub_nonneg.mpr hsT.le) (sub_le_self T hs)
      (by norm_num : (0 : ℝ) ≤ 1 / 8)
    have hLast := Real.rpow_le_rpow (by linarith : 0 ≤ T + b - s) (sub_le_self (T + b) hs)
      (by norm_num : (0 : ℝ) ≤ 1 / 8)
    calc
      _ ≤ (C₁ * T ^ (1 / 8 : ℝ) * b ^ (-3 / 8 - 2 * κ)) *
            (C₂ * T ^ (1 / 8 : ℝ) * (T + b) ^ (1 / 8 : ℝ)) := by
        have h1 : 0 ≤ T - s := sub_nonneg.mpr hsT.le
        have h2 : 0 ≤ T + b - s := by linarith
        gcongr
      _ = _ := by
        rw [show (1 / 4 : ℝ) = 1 / 8 + 1 / 8 by norm_num, Real.rpow_add hT]
        ring
  have hTime₀ : 0 ≤ C₁ * T ^ (1 / 8 : ℝ) * b ^ (-3 / 8 - κ) := by positivity
  refine h.trans ((mul_le_mul_right hg _).trans ?_)
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hTime₀]
  exact mul_le_mul' (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hTime) le_rfl)
    le_rfl) le_rfl

/-- Internal (#100; C7). The same rough comparison witness retains the indexed size of the
incoming data in its weighted value and first derivative. -/
theorem roughJump_witness_jets_internal (S : YMHSetting n 𝔤 V)
    {C₀ ϰ a Krough : ℝ} (hϰ : 0 < ϰ) (hκ' : kappaOf ϰ < 1 / 8)
    (ha : 0 < a) (hGap : 4 * a + deltaLossOf ϰ / 4 < (1 - kappaOf ϰ) / 2)
    (hKrough : 0 < Krough) (hC₀ : 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀) :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {ε δcap γ₀ T : ℝ} {z : Split 𝔤 V} {L : ℕ} {d : Prepared S},
      ε ∈ Ioc 0 ε₀ → T ∈ Ioc 0 1 →
      T ≤ (capOf S ε δcap (rOf ϰ) γ₀ z.Aplus z.Hplus L : ℝ) →
      IsLAdmissible S ϰ a ε δcap γ₀ L z → IsSmoothYMFlowFrom S z.Aplus d.Bplus →
      ∀ {U v : ℝ → Torus2 → Conn},
        RoughAdmissibleWitness S (kappaOf ϰ) C₀ T (T ^ (-2 * a)) Krough
          d.Bplus z.Aminus d.B U v d.g (d.g 0) →
        ∀ r ∈ Ioc 0 T, ∀ x,
          r ^ (kappaOf ϰ / 2) * ‖U r x‖ ≤ C * (L : ℝ) ^ a * T ^ (-(deltaLossOf ϰ / 4)) ∧
          ∀ i j : Fin 2, r ^ ((1 + kappaOf ϰ) / 2) *
            ‖covD S.bracket (d.Bplus r) i (fun y => U r y j) x‖ ≤
              C * (L : ℝ) ^ a * T ^ (-(deltaLossOf ϰ / 4)) := by
  let κ := kappaOf ϰ
  let α := deltaLossOf ϰ
  let M := max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)
  have hκ : 0 < κ := pow_pos hϰ _
  have hα : 0 < α := pow_pos hϰ _
  obtain ⟨J, hJ, hJet⟩ :=
    exists_covariantHeatJetOrderTwoNormCurv_le_gronwallPertLoss_mul_globalCovHolderNormCurv
      (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨ε₁, hε₁, hGrow⟩ :=
    IsSmoothYMFlowFrom.exists_gronwallPertLoss_toReal_le_rpow_neg_of_le_restartHorizon
      S (show 0 ≤ C₀ from (by positivity : 0 ≤ 108 * ‖S.bracket.toContinuousBilinearMap‖).trans hC₀)
      (show 0 < α / 4 by positivity)
  refine ⟨min ε₁ (1 / 2), lt_min hε₁ (by norm_num), J * M ^ 2 + Krough, by positivity, ?_⟩
  intro ε δcap γ₀ T z L d hε hT hCap hAdm hBs U v hw
  have hTH : T ≤ (min (min (timeScale1 S ε δcap (rOf ϰ) γ₀ z.Aplus z.Hplus)
      (timeScale2 S ε z.Aplus)) (ENNReal.ofReal ((L : ℝ)⁻¹))).toReal := by
    simpa only [capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg] using hCap
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast hAdm.1
  have hL₀ := zero_lt_one.trans_le hL
  have hLp : (L : ℝ≥0∞) ^ a = ENNReal.ofReal ((L : ℝ) ^ a) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_rpow_of_pos (p := a) hL₀
  have hNorm := hAdm.2.2.2.1.trans_eq hLp
  have hMem := mem_negHolderSpace_of_globalCovHolderNormCurv_ne_top S
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hNorm)
  have hG := hGrow hBs hε.1 (hε.2.trans (min_le_left _ _))
    (hε.2.trans (min_le_right _ _)) hT.1 hTH
  have hClosed : IsYMFlowOn S (Icc 0 T) d.Bplus :=
    ⟨hBs.1.1.mono (prod_mono Icc_subset_Ici_self Subset.rfl),
      fun r hr => hBs.1.2 r (interior_mono Icc_subset_Ici_self hr)⟩
  have hFin := gronwallPertLoss_ne_top_of_isYMFlowOn (C₀ := C₀) S hT.1 hClosed
  have hTH₀ := hTH.trans (restartHorizon_toReal_le_timeScale_zero
    S ε δcap (rOf ϰ) γ₀ (L : ℝ) z.Aplus z.Hplus)
  obtain ⟨_, _, _, _, _, _, hUsmooth, _, hv, hError, _⟩ := hw
  have hV : covariantHeatJetOrderTwoNormOf S (-κ) T d.Bplus v ≤
      ENNReal.ofReal (J * M ^ 2 * (L : ℝ) ^ a * T ^ (-(α / 4))) := by
    rw [← covariantHeatJetOrderTwoNormCurv_eq_of_isCovHeatPropagationCurv
      S hκ (by linarith [hκ']) hT.1 hT.2 hClosed hMem hv]
    refine (hJet S hκ (by linarith [hκ']) (hε.2.trans ((min_le_right _ _).trans (by norm_num)))
      hT.1 hTH₀ hBs hMem hC₀).trans (ENNReal.ofReal_le_ofReal ?_)
    have h := mul_le_mul_of_nonneg_left (mul_le_mul hG
      (ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg hL₀.le _) hNorm)
      ENNReal.toReal_nonneg (by positivity [hT.1])) (show 0 ≤ J * M ^ 2 by positivity)
    convert h using 1 <;> dsimp only [M, κ] <;> ring
  have hR : covariantHeatJetOrderTwoNormOf S (-κ) T d.Bplus (U - v) ≤
      ENNReal.ofReal Krough := by
    refine (hError T ⟨hT.1, le_rfl⟩).trans ?_
    rw [← ENNReal.ofReal_toReal hFin, ← ENNReal.ofReal_mul (by positivity [hT.1])]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hG
      (by positivity [hT.1])).trans ?_)
    rw [mul_assoc Krough, mul_assoc Krough, ← Real.rpow_mul_natCast hT.1.le,
      ← Real.rpow_add hT.1, ← Real.rpow_add hT.1]
    have he : 0 ≤ -2 * a * (2 : ℕ) + (1 - κ) / 2 + -(α / 4) := by
      push_cast
      dsimp only [κ, α]
      linarith
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.rpow_le_one hT.1.le hT.2 he) hKrough.le
  have hVjets := weighted_linear_jets_le_of_covariantHeatJetOrderTwoNormOf_le S hκ.le hT.2
    (by positivity [hT.1]) hV
  have hRjets := weighted_linear_jets_le_of_covariantHeatJetOrderTwoNormOf_le S hκ.le hT.2
    hKrough.le hR
  have hKle : Krough ≤ Krough * (L : ℝ) ^ a * T ^ (-(α / 4)) := by
    exact (le_mul_of_one_le_right hKrough.le (Real.one_le_rpow hL ha.le)).trans
      (le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hT.1 hT.2 (by linarith)))
  intro r hr x
  have hbound {E : Type _} [NormedAddCommGroup E] (f g : E) {w : ℝ} (hw₀ : 0 ≤ w)
      (h₁ : w * ‖g‖ ≤ J * M ^ 2 * (L : ℝ) ^ a * T ^ (-(α / 4)))
      (h₂ : w * ‖f - g‖ ≤ Krough) :
      w * ‖f‖ ≤ (J * M ^ 2 + Krough) * (L : ℝ) ^ a * T ^ (-(α / 4)) := by
    have h := mul_le_mul_of_nonneg_left (norm_add_le (f - g) g) hw₀
    rw [sub_add_cancel, mul_add] at h
    rw [add_mul, add_mul]
    exact h.trans ((add_le_add h₂ h₁).trans (by rw [add_comm]; exact add_le_add_right hKle _))
  refine ⟨hbound (U r x) (v r x) (w := r ^ (κ / 2)) (by positivity [hr.1]) (hVjets r hr x).1
    (by simpa only [Pi.sub_apply] using (hRjets r hr x).1), ?_⟩
  intro i j
  let act := S.bracket
  let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  have hSub : covD act (d.Bplus r) i (fun y => (U - v) r y j) x =
      covD act (d.Bplus r) i (fun y => U r y j) x -
        covD act (d.Bplus r) i (fun y => v r y j) x := by
    have hU := contDiff_torusLift_slice hUsmooth hr
    have hV := contDiff_torusLift_slice hv.1.1 hr
    exact congrFun (covD_sub_of_contDiff act (d.Bplus r)
      (proj.contDiff.comp (hU.of_le (by simp))) (proj.contDiff.comp (hV.of_le (by simp))) i) x
  have hProj (f : ℝ → Torus2 → Conn) :
      ‖covD act (d.Bplus r) i (fun y => f r y j) x‖ ≤
        ‖covariantGradientOneForm act (d.Bplus r) (f r) x‖ :=
    (PiLp.norm_apply_le (covariantGradientOneForm act (d.Bplus r) (f r) x j) i).trans
      (PiLp.norm_apply_le (covariantGradientOneForm act (d.Bplus r) (f r) x) j)
  have hp := Real.rpow_nonneg hr.1.le ((1 + κ) / 2)
  apply hbound _ _ hp ((mul_le_mul_of_nonneg_left (hProj v) hp).trans (hVjets r hr x).2.1)
  rw [← hSub]
  exact (mul_le_mul_of_nonneg_left (hProj (U - v)) hp).trans (hRjets r hr x).2.1

/-- Internal (#100; C7). The curvature correction has the squared rough-data budget when
the incoming jets have their indexed bound. -/
theorem roughJump_curvature_remainder_sq_internal (S : YMHSetting n 𝔤 V)
    {r T κ α C R : ℝ} (hr : 0 < r) (hrT : r ≤ T) (hT : T ≤ 1) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hα : 0 ≤ α) (hGap : α ≤ 1 - κ)
    (B U : Torus2 → Conn) (x : Torus2)
    (hJet₀ : r ^ (κ / 2) * ‖U x‖ ≤ C * R * T ^ (-(α / 4)))
    (hJet₁ : ∀ i j : Fin 2, r ^ ((1 + κ) / 2) *
      ‖covD S.bracket B i (fun y => U y j) x‖ ≤ C * R * T ^ (-(α / 4))) :
    (r ^ ((1 + κ) / 2) * ‖covariantCurl S B U x + S.bracket (U x 0) (U x 1)‖) ^ 2 ≤
      (8 * C ^ 2 + 2 * ‖S.bracket.toContinuousBilinearMap‖ ^ 2 * C ^ 4) *
        (R ^ 2 * T ^ (-α) + R ^ 4) := by
  let N := ‖S.bracket.toContinuousBilinearMap‖
  let A := C * R * T ^ (-(α / 4))
  have hT₀ := hr.trans_le hrT
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hN : 0 ≤ N := norm_nonneg S.bracket.toContinuousBilinearMap
  have hCurl : r ^ ((1 + κ) / 2) * ‖covariantCurl S B U x‖ ≤ 2 * A := by
    unfold covariantCurl
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.rpow_nonneg hr.le _)).trans ?_
    rw [mul_add, two_mul]
    exact add_le_add (hJet₁ 0 1) (hJet₁ 1 0)
  have hQuad (i : Fin 2) : r ^ (κ / 2) * ‖U x i‖ ≤ A :=
    (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (U x) i) (Real.rpow_nonneg hr.le _)).trans hJet₀
  have hPower : T ^ ((1 - κ) / 2) * A ^ 2 ≤ C ^ 2 * R ^ 2 := by
    dsimp only [A]
    rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hT₀.le,
      mul_comm (T ^ ((1 - κ) / 2)), mul_assoc, ← Real.rpow_add hT₀]
    exact mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one hT₀.le hT (by push_cast; linarith))
  have hBracket : r ^ ((1 + κ) / 2) * ‖S.bracket (U x 0) (U x 1)‖ ≤
      N * C ^ 2 * R ^ 2 := by
    calc
      _ ≤ r ^ ((1 + κ) / 2) * (N * ‖U x 0‖ * ‖U x 1‖) :=
        mul_le_mul_of_nonneg_left (S.bracket.toContinuousBilinearMap.le_opNorm₂ _ _)
          (Real.rpow_nonneg hr.le _)
      _ = N * (r ^ ((1 - κ) / 2) * ((r ^ (κ / 2) * ‖U x 0‖) * (r ^ (κ / 2) * ‖U x 1‖))) := by
        rw [show (1 + κ) / 2 = (1 - κ) / 2 + κ / 2 + κ / 2 by ring,
          Real.rpow_add hr, Real.rpow_add hr]
        ring
      _ ≤ N * (T ^ ((1 - κ) / 2) * A ^ 2) := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (Real.rpow_le_rpow hr.le hrT (by linarith))
            (mul_le_mul (hQuad 0) (hQuad 1) (by positivity) hA)
            (by positivity) (Real.rpow_nonneg hT₀.le _)) hN
      _ ≤ _ := (mul_le_mul_of_nonneg_left hPower hN).trans_eq (by ring)
  have hASq : A ^ 2 ≤ C ^ 2 * R ^ 2 * T ^ (-α) := by
    dsimp only [A]
    rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hT₀.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hT₀ hT (by push_cast; linarith)) (by positivity)
  have hSum := (mul_le_mul_of_nonneg_left (norm_add_le (covariantCurl S B U x)
      (S.bracket (U x 0) (U x 1))) (Real.rpow_nonneg hr.le ((1 + κ) / 2)))
  rw [mul_add] at hSum
  calc
    _ ≤ (2 * A + N * C ^ 2 * R ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity [hr]) (hSum.trans (add_le_add hCurl hBracket)) 2
    _ ≤ 8 * A ^ 2 + 2 * (N * C ^ 2 * R ^ 2) ^ 2 := by
      nlinarith only [sq_nonneg (2 * A - N * C ^ 2 * R ^ 2)]
    _ ≤ _ := by
      have hcross₁ : 0 ≤ 8 * C ^ 2 * R ^ 4 := by positivity
      have hcross₂ : 0 ≤ 2 * N ^ 2 * C ^ 4 * (R ^ 2 * T ^ (-α)) := by positivity
      change _ ≤ (8 * C ^ 2 + 2 * N ^ 2 * C ^ 4) * _
      nlinarith only [mul_le_mul_of_nonneg_left hASq (by norm_num : (0 : ℝ) ≤ 8),
        hcross₁, hcross₂]

/-- Internal (#100; C7). The incoming loss gives curvature integrability and pays for the
exponential and linear curvature factors in the weighted response estimate together. -/
theorem roughJump_response_growth_internal (S : YMHSetting n 𝔤 V)
    {s T C₀ ϰ : ℝ} {B : ℝ → Torus2 → Conn} (hs : 0 ≤ s) (hsT : s < T)
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hC₀ : 5 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    (hLoss : lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ))) :
    let X := ∫ r in s..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
    let N := ‖S.bracket.toContinuousBilinearMap‖
    IntervalIntegrable (fun r => ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) volume s T ∧
      ENNReal.ofReal (Real.exp (2 * N * X)) ^ 2 * (1 + ENNReal.ofReal N * ENNReal.ofReal X) ≤
        ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) := by
  let F := fun r => curvature S (B r)
  have hGr : gronwallFactor C₀ F 0 T ≤ lossFactor S C₀ ϰ T B := by
    unfold lossFactor
    apply le_mul_of_one_le_right'
    apply one_le_pow₀
    exact le_add_right (le_add_right le_rfl)
  have hGrFin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hGr.trans hLoss)
  have hFn : twoFormL1LinfNorm F 0 T ≠ ⊤ := by
    intro h
    apply hGrFin
    simp [gronwallFactor, ennrealExpMul, h]
  have hInt := intervalIntegrable_iSup_curvature01_of_twoFormL1LinfNorm_ne_top
    S (hs.trans hsT.le) le_rfl hB (fun _ _ => rfl) hFn
  intro X N
  refine ⟨hInt.mono_set (by
    rw [uIcc_of_le hsT.le, uIcc_of_le (hs.trans hsT.le)]
    exact Icc_subset_Icc_left hs), ?_⟩
  have hX₀ : 0 ≤ X :=
    intervalIntegral.integral_nonneg hsT.le fun _ _ => Real.iSup_nonneg fun _ => norm_nonneg _
  have hN₀ : 0 ≤ N := norm_nonneg S.bracket.toContinuousBilinearMap
  have hExp : ENNReal.ofReal (Real.exp (2 * N * X)) ^ 2 *
      (1 + ENNReal.ofReal N * ENNReal.ofReal X) ≤ ENNReal.ofReal (Real.exp (5 * N * X)) := by
    rw [← ENNReal.ofReal_mul hN₀, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
      (mul_nonneg hN₀ hX₀), ← ENNReal.ofReal_pow (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hNX : 1 + N * X ≤ Real.exp (N * X) := by linarith [Real.add_one_le_exp (N * X)]
    calc
      _ ≤ Real.exp (2 * N * X) ^ 2 * Real.exp (N * X) :=
        mul_le_mul_of_nonneg_left hNX (sq_nonneg _)
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  exact hExp.trans ((ofReal_exp_curvature01_le_gronwallFactor S B
    (show 0 ≤ 5 * N by positivity) hsT.le).trans
    ((gronwallFactor_mono_interval (show 0 ≤ 5 * N by positivity) F hs le_rfl).trans
    ((gronwallFactor_mono_const hC₀ F 0 T).trans (hGr.trans hLoss))))

/-- Internal (#100; C7). A deterministic lower endpoint gives a cylindrical Wiener process
on the original probability space, with the filtration shifted by that endpoint. -/
theorem roughJump_wiener_shift_internal {Ω Y : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Y}
    (hW : IsCylindricalWiener 𝓕 P W) (s : ℝ≥0) :
    ∃ 𝓕' : Filtration ℝ≥0 mΩ, (∀ t, 𝓕' t = 𝓕 (s + t)) ∧
      IsCylindricalWiener 𝓕' P (fun ω t => W ω ((s : ℝ) + t) - W ω s) := by
  let 𝓕' : Filtration ℝ≥0 mΩ :=
    ⟨fun t => 𝓕 (s + t), fun _ _ hab => 𝓕.mono (add_le_add_right hab s), fun t => 𝓕.le (s + t)⟩
  refine ⟨𝓕', fun _ => rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro ω T
    obtain ⟨k, C, hC⟩ := hW.isDistribution ω (s + T)
    refine ⟨k, 2 * C, fun t ht φ => ?_⟩
    have ht' : s + t ≤ s + T := add_le_add_right ht s
    have hs : s ≤ s + T := le_add_of_nonneg_right T.coe_nonneg
    simp only [← NNReal.coe_add, LinearMap.sub_apply]
    exact (norm_sub_le _ _).trans (by linarith [hC (s + t) ht' φ, hC s hs φ])
  · intro ω
    simp
  · intro ω φ
    simp only [← NNReal.coe_add, LinearMap.sub_apply]
    exact ((hW.continuous ω φ).comp (continuous_const.add continuous_id)).sub continuous_const
  · intro t φ
    let : MeasurableSpace Y := borel Y
    let : BorelSpace Y := ⟨rfl⟩
    change Measurable[𝓕 (s + t), borel Y] (fun ω =>
      (W ω ((s : ℝ) + t) - W ω s) φ)
    simp only [← NNReal.coe_add, LinearMap.sub_apply]
    exact (hW.adapted (s + t) φ).sub
      ((hW.adapted s φ).mono (𝓕.mono (le_add_of_nonneg_right t.coe_nonneg)) le_rfl)
  · intro u v huv k φ y
    simpa only [NNReal.coe_add, LinearMap.sub_apply, sub_sub_sub_cancel_right,
      add_sub_add_left_eq_sub] using hW.gaussian (s + u) (s + v) (add_le_add_right huv s) k φ y
  · intro u v huv
    simpa only [𝓕', NNReal.coe_add, LinearMap.sub_apply, sub_sub_sub_cancel_right] using
      hW.indep (s + u) (s + v) (add_le_add_right huv s)

/-- Internal (#100; C7). Either smooth slab below its admissible cap satisfies the real
dissipation budget. -/
theorem roughJump_smooth_dissipation_internal (S : YMHSetting n 𝔤 V)
    {ε δ r γ₀ t η : ℝ} {A : Torus2 → Conn} {H : Torus2 → V} {L : ℕ}
    {B : ℝ → Torus2 → Conn} (hB : IsSmoothYMFlowFrom S A B)
    (hε : ε ∈ Icc 0 1) (ht : 0 < t) (hη : 0 < η)
    (hCap : t ≤ (capOf S ε δ r γ₀ A H L : ℝ)) :
    (∫ s in (0 : ℝ)..t, ∫ x, ‖covDivCurvature S (B s) x‖ ^ 2) ≤
      (2 * η)⁻¹ * t ^ (-1 - η) := by
  have hScale := timeScale2_le_one_of_isSmoothYMFlowFrom S ε hB
  have hT₂ : t ≤ (timeScale2 S ε A).toReal := by
    refine hCap.trans ?_
    rw [capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top hScale)
      ((min_le_left _ _).trans (min_le_right _ _))
  have ht₁ : t ≤ 1 := hT₂.trans (by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hScale)
  have hDrop := hB.two_mul_dissipation_le_abs_log_of_le_timeScale2 S hε.1 ht hT₂
  let d (s : ℝ) (x : Torus2) := ‖covDivCurvature S (B s) x‖ ^ 2
  have hlower : ENNReal.ofReal (∫ s in (0 : ℝ)..t, ∫ x, d s x) ≤
      ∫⁻ s in Icc (0 : ℝ) t, ∫⁻ x, ‖covDivCurvature S (B s) x‖ₑ ^ 2 := by
    refine (ofReal_intervalIntegral_le_lintegral ht.le
      (fun s _ => integral_nonneg fun x => sq_nonneg _)).trans ?_
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with s hs
    by_cases hi : Integrable (d s)
    · rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
      simp only [d, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, le_rfl]
    · rw [integral_undef hi, ENNReal.ofReal_zero]
      exact zero_le
  have hReal : 2 * (∫ s in (0 : ℝ)..t, ∫ x, d s x) ≤ ε * t⁻¹ * |Real.log t| := by
    have h := (mul_le_mul_right hlower (2 : ℝ≥0∞)).trans hDrop
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)] at h
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (mul_nonneg hε.1 (inv_nonneg.mpr ht.le)) (abs_nonneg _))).mp h
  have hLog : |Real.log t| ≤ t ^ (-η) / η := by
    rw [abs_of_nonpos (Real.log_nonpos ht.le ht₁), le_div_iff₀ hη]
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht (-η))
    rw [Real.log_rpow ht] at h
    linarith
  have hBound : ε * t⁻¹ * |Real.log t| ≤ t⁻¹ * (t ^ (-η) / η) :=
    mul_le_mul (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hε.2 (inv_nonneg.mpr ht.le))
      hLog (abs_nonneg _) (inv_nonneg.mpr ht.le)
  change (∫ s in (0 : ℝ)..t, ∫ x, d s x) ≤ _
  calc
    _ ≤ (t⁻¹ * (t ^ (-η) / η)) / 2 := (le_div_iff₀ (by norm_num)).2 (by
      rw [mul_comm]
      exact hReal.trans hBound)
    _ = _ := by
      rw [← Real.rpow_neg_one, show -1 - η = -1 + -η by ring, Real.rpow_add ht]
      ring

/-- Internal (#100; C7). Identifying the two derivative fields with the same Wiener window
gives the summed second moment from the curl kernel alone. -/
theorem roughJump_moments_of_window_internal (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Conn}
    (hW : IsCylindricalWiener 𝓕 P W) {s T t : ℝ} (hs : 0 ≤ s) (hsT : s < T)
    {Bm Bp : ℝ → Torus2 → Conn} (hBm : IsYMFlowOn S (Ioc s T) Bm)
    (hInt : IntervalIntegrable (fun r => ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) volume s T)
    (hBp : IsYMFlowOn S (Icc T (s + 2)) Bp)
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn}
    (hqm : IsCovHeatKernelCurv S S.bracket (T - s) (fun r => Bm (s + r)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (s + 2 - T) (fun r => Bp (T + r)) qp)
    {Kp : ℝ → Torus2 → Torus2 → Conn →L[ℝ] Conn}
    (hKp : ∀ b ∈ Ioc T (s + 2), ∀ x z,
      Tendsto (fun r => qp r z (b - T) x) (𝓝[>] 0) (𝓝 (Kp b x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn}
    (hQ : ∀ r ∈ Ioo s T, ∀ y, ∀ b ∈ Ioc T (s + 2), ∀ x,
      Q r y b x = ∫ z, (Kp b x z).comp (qm (r - s) y (T - s) z))
    (ht : t ∈ Ioc T (s + 2))
    {K : Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn}
    (hK : ∀ x, ∀ r ∈ Ioo s T, ∀ y v,
      K x r y v 0 = covariantCurl S (Bp t) (fun x' => Q r y t x' v) x ∧
      K x r y v 1 = -covCodiff S.bracket (Bp t) (fun x' => Q r y t x' v) x)
    {F : Torus2 × Ω → Conn}
    (hF : AEStronglyMeasurable F ((volume : Measure Torus2).prod P))
    (hlim : ∀ x, Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
      noisePathIntegral (W ω) (K x) w.1 w.2 - F (x, ω)) 2 P)
      ((𝓝[>] s) ×ˢ (𝓝[<] T)) (𝓝 0))
    (u : Ω → Torus2 → Conn)
    (hId : ∀ᵐ ω ∂P, ∀ᵐ x ∂(volume : Measure Torus2),
      F (x, ω) 0 = covariantCurl S (Bp t) (u ω) x ∧
      F (x, ω) 1 = -covCodiff S.bracket (Bp t) (u ω) x) :
    let f₀ := fun ω => ∫ x, ‖covariantCurl S (Bp t) (u ω) x‖ ^ 2
    let f₁ := fun ω => ∫ x, ‖covCodiff S.bracket (Bp t) (u ω) x‖ ^ 2
    let e := stdOrthonormalBasis ℝ Conn
    Integrable f₀ P ∧ Integrable f₁ P ∧ (∫ ω, f₀ ω + f₁ ω ∂P) =
      2 * ∫ x, ∫ z in Prod.fst ⁻¹' Ioo s T,
        ∑ i, ‖covariantCurl S (Bp t) (fun x' => Q z.1 z.2 t x' (e i)) x‖ ^ 2 := by
  intro f₀ f₁ e
  obtain ⟨hIntegrable, hEqual, hMoment⟩ := hW.integral_integral_sq_norm_curlDiv_jumpField_eq
    S hs hsT hBm hInt hBp hqm hqp hKp hQ ht.1 ht.2 hK hF hlim e
  have h₀ : (fun ω => ∫ x, ‖F (x, ω) 0‖ ^ 2) =ᵐ[P] f₀ := by
    filter_upwards [hId] with ω hω
    apply integral_congr_ae
    filter_upwards [hω] with x hx
    rw [hx.1]
  have h₁ : (fun ω => ∫ x, ‖F (x, ω) 1‖ ^ 2) =ᵐ[P] f₁ := by
    filter_upwards [hId] with ω hω
    apply integral_congr_ae
    filter_upwards [hω] with x hx
    rw [hx.2, norm_neg]
  have h₀int := (hIntegrable 0).congr h₀
  have h₁int := (hIntegrable 1).congr h₁
  refine ⟨h₀int, h₁int, ?_⟩
  rw [integral_add h₀int h₁int, ← integral_congr_ae h₀, ← integral_congr_ae h₁,
    ← hEqual, hMoment]
  exact (two_mul _).symm

open scoped ContDiff in
/-- Internal (#100; C7). Smooth time-supported tests suffice to bound the squared
Hilbert–Schmidt integral of a bounded curl kernel on the incoming window. -/
theorem roughJump_kernel_square_of_test_internal {s T M B : ℝ}
    {K : ℝ → Torus2 → Conn →L[ℝ] 𝔤} (hM : 0 ≤ M)
    (hContinuous : ContinuousOn (fun z : ℝ × Torus2 => K z.1 z.2)
      (Prod.fst ⁻¹' Ioo s T))
    (hNorm : ∀ r ∈ Ioo s T, ∀ y, ‖K r y‖ ≤ B)
    (hTest : ∀ h : ℝ × Torus2 → Conn,
      ContDiff ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => h (z.1, torusProj z.2)) →
      ∀ c d : ℝ, s < c → d < T → (∀ z : ℝ × Torus2, z.1 ∉ Icc c d → h z = 0) →
      ‖∫ z in Prod.fst ⁻¹' Ioo s T, K z.1 z.2 (h z)‖ ^ 2 ≤
        M * ∫ z in Prod.fst ⁻¹' Ioo s T, ‖h z‖ ^ 2) :
    (∫ z in Prod.fst ⁻¹' Ioo s T, ∑ i, ‖K z.1 z.2 (stdOrthonormalBasis ℝ Conn i)‖ ^ 2) ≤
      Module.finrank ℝ 𝔤 * M := by
  let μ : Measure (ℝ × Torus2) := volume.restrict (Prod.fst ⁻¹' Ioc s T)
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioo s T
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict_fst_preimage_Ioc s T
  have hD : MeasurableSet D := measurableSet_Ioo.preimage measurable_fst
  have hμ : volume.restrict D = μ := by
    apply Measure.restrict_congr_set
    rw [Measure.volume_eq_prod]
    exact (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
      (ν := (volume : Measure Torus2))).preimage_ae_eq Ioo_ae_eq_Ioc
  have hK (v : Conn) : MemLp (fun z : ℝ × Torus2 => K z.1 z.2 v) 2 μ := by
    have hm := (hContinuous.clm_apply (continuousOn_const (c := v))).aestronglyMeasurable
      (μ := (volume : Measure (ℝ × Torus2))) hD
    rw [hμ] at hm
    refine MemLp.of_bound hm (B * ‖v‖) ?_
    rw [← hμ]
    filter_upwards [ae_restrict_mem hD] with z hz
    exact ((K z.1 z.2).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hNorm z.1 hz z.2) (norm_nonneg v))
  rw [show (volume : Measure (ℝ × Torus2)).restrict (Prod.fst ⁻¹' Ioo s T) = μ from hμ]
  refine integral_sum_norm_sq_le_finrank_mul_of_dense hK ?_
    (dense_contDiff_timeSupport_Lp_two s T Conn) hM ?_ _
  · rintro h ⟨hh, -⟩
    exact memLp_two_restrict_fst_preimage_Ioc_of_continuous s T
      ((IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.1
        hh.continuous)
  · rintro h ⟨hh, c, d, hc, hd, hsupp⟩
    rw [← hμ]
    exact hTest h hh c d hc hd hsupp

/-- Internal (#100; C7). Fixed-history curl and divergence square bound for the
rough-to-smooth jump. -/
@[expose] def roughJumpForecastSquare_internal (S : YMHSetting n 𝔤 V)
    (ϰ a γ₀ Krough : ℝ) : Prop :=
  let κ := kappaOf ϰ
  let α := deltaLossOf ϰ
  0 < ϰ → κ < 1 / 8 → 0 < a → 4 * a + α / 4 < (1 - κ) / 2 → 0 < Krough →
  ∀ᶠ C₀ : ℝ in atTop,
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ ε ∈ Ioc 0 ε₀, ∀ δcap > (0 : ℝ),
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Noise),
      IsCylindricalWiener 𝓕 P W →
      ∀ χ ∈ dyadicCutoffClass, ∀ ρ ∈ mollifierClass,
      ∀ (T t s : ℝ) (z : Split 𝔤 V) (L Lnext : ℕ) (d : Prepared S)
        (A : Torus2 → Conn) (Hnext : Torus2 → V) (Bext Bp : ℝ → Torus2 → Conn),
      T ∈ Ioc 0 (1 / 128) → t ∈ Ioc 0 (1 / 128) → s ∈ Icc 0 (T / 2) →
      T ≤ (capOf S ε δcap (rOf ϰ) γ₀ z.Aplus z.Hplus L : ℝ) →
      t ≤ (capOf S ε δcap (rOf ϰ) γ₀ A Hnext Lnext : ℝ) →
      IsLAdmissible S ϰ a ε δcap γ₀ L z →
      IsCapPreparation S C₀ ϰ (Real.toNNReal T) z d Bext →
      HasIterationWitness S C₀ ϰ a Krough T z d →
      IsSmoothYMFlowFrom S A Bp →
      ∀ (U : Ω → TestDual Conn) (u : Ω → ℝ → Torus2 → Conn),
        (∀ᵐ ω ∂P, ∃ (F : ℝ → TestDual Conn) (Z : ℝ → TestDual V),
          IsLinearLimit ϰ (T - s) χ ρ
            (fun r y v x => d.q (s + r) y (s + v) x)
            (fun r y v x => d.p (s + r) y (s + v) x)
            (fun r => W ω (s + r) - W ω s) F Z ∧
          U ω = F (T - s) ∧ IsCovHeatPropagationCurv S S.bracket κ t Bp (U ω) (u ω)) →
        let f₀ := fun ω => ∫ y, ‖covariantCurl S (Bp t) (u ω t) y‖ ^ 2
        let f₁ := fun ω => ∫ y, ‖covCodiff S.bracket (Bp t) (u ω t) y‖ ^ 2
        let drop := fun (B : ℝ → Torus2 → Conn) (h : ℝ) =>
          ∫ r in (0 : ℝ)..h, ∫ y, ‖covDivCurvature S (B r) y‖ ^ 2
        let jump := ⨆ y, ‖A y - d.B T y‖
        Integrable f₀ P ∧ Integrable f₁ P ∧
          (∫ ω, f₀ ω + f₁ ω ∂P) ≤ C *
            (t⁻¹ + T ^ (-2 * α + 4 / 3) * t ^ (-1 / 3 : ℝ) * drop d.Bplus T +
              T ^ (-2 * α + 1 / 2) * t ^ (-2 * α + 1 / 2) * drop Bp t +
              T ^ (-2 * α + 1 - κ) * t ^ (-1 + κ) * jump ^ 2 +
              T ^ (-2 * α + 1 / 4) * t ^ (-3 / 8 - 2 * κ) * (T + t) ^ (1 / 8 : ℝ) *
                ((L : ℝ) ^ (2 * a) * T ^ (-α) + (L : ℝ) ^ (4 * a)))

/-- Internal (#100; C7). The deterministic jump and smooth dissipation budgets at the
ordinary forecast. -/
@[expose] def ordinaryForecastDeterministicBounds_internal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, ∀ᶠ a : ℝ in 𝓝[>] 0,
    ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
      ∀ Krough > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ),
        ∀ ε ∈ Ioc 0 ε₀, ∀ δcap > (0 : ℝ), ∀ γ₁ > (4 : ℝ),
        ∀ (T t : ℝ) (z : Split 𝔤 V) (L : ℕ) (d : Prepared S)
          (Bext Bp : ℝ → Torus2 → Conn),
        let κ := kappaOf ϰ
        let α := deltaLossOf ϰ
        let r := rOf ϰ
        let A := d.B T + d.C T
        let Hnext := d.H T
        T ∈ Ioc 0 (1 / 128) → t ∈ Ioc 0 (1 / 128) →
        T ≤ (capOf S ε δcap r γ₀ z.Aplus z.Hplus L : ℝ) →
        t = (forecastCap S ϰ ε δcap γ₀ γ₁ A Hnext : ℝ) →
        IsLAdmissible S ϰ a ε δcap γ₀ L z →
        IsCapPreparation S C₀ ϰ (Real.toNNReal T) z d Bext →
        HasIterationWitness S C₀ ϰ a Krough T z d →
        IsHiggsDataSplit r d.H₀ (fun y => S.ρ (d.g 0 y) (z.Hplus y)) d.Hrough →
        IsSmoothYMFlowFrom S A Bp →
        let drop := fun (B : ℝ → Torus2 → Conn) (h : ℝ) =>
          ∫ q in (0 : ℝ)..h, ∫ y, ‖covDivCurvature S (B q) y‖ ^ 2
        (⨆ y, ‖d.C T y‖) ^ 2 ≤
          C * T ^ (-2 * α) *
            (T ^ (1 - 4 / r - 4 / γ₀) + T ^ (1 - 2 * κ) * (L : ℝ) ^ (4 * a)) ∧
        drop d.Bplus T ≤ C * T ^ (-1 - 2 * α) ∧
        drop Bp t ≤ C * t ^ (-1 - 2 * α)

end YangMillsGlobal

end
