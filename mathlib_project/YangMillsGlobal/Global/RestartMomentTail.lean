/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import YangMillsGlobal.Global.LifetimeBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # The moment-to-tail step for an ordinary restart -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

private theorem measure_ge_le_exp_of_lintegral_rpow_le_sqrt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N : Ω → ℝ≥0∞} (hN : AEMeasurable N P)
    {M : ℝ} (hM : 0 < M)
    (hMom : ∀ p : ℝ, 2 ≤ p →
      (∫⁻ ω, N ω ^ p ∂P) ≤ ENNReal.ofReal ((M * Real.sqrt p) ^ p))
    {r : ℝ} (hr : 0 ≤ r) :
    P {ω | ENNReal.ofReal r ≤ N ω} ≤
      ENNReal.ofReal (Real.exp (2 - (r / (Real.exp 1 * M)) ^ 2)) := by
  let a := Real.exp 1 * M
  let p := (r / a) ^ 2
  have ha : 0 < a := mul_pos (Real.exp_pos 1) hM
  change _ ≤ ENNReal.ofReal (Real.exp (2 - p))
  by_cases hp₂ : 2 ≤ p
  · have hp : 0 ≤ p := by linarith
    have hrPos : 0 < r := by
      by_contra! h
      have hZero : r = 0 := le_antisymm h hr
      norm_num [p, hZero] at hp₂
    have hPow : ENNReal.ofReal r ^ p = ENNReal.ofReal (r ^ p) :=
      ENNReal.ofReal_rpow_of_nonneg hr hp
    have hDenom : 0 < r ^ p := Real.rpow_pos_of_pos hrPos _
    have hRatio : M * Real.sqrt p / r = Real.exp (-1) := by
      rw [show Real.sqrt p = r / a from Real.sqrt_sq (div_nonneg hr ha.le), Real.exp_neg]
      dsimp only [a]
      field_simp [hrPos.ne', hM.ne', (Real.exp_pos 1).ne']
    calc
      P {ω | ENNReal.ofReal r ≤ N ω} ≤ P {ω | ENNReal.ofReal r ^ p ≤ N ω ^ p} :=
        measure_mono fun _ h => ENNReal.rpow_le_rpow h hp
      _ ≤ (∫⁻ ω, N ω ^ p ∂P) / ENNReal.ofReal r ^ p :=
        meas_ge_le_lintegral_div (hN.pow_const p)
          (by rw [hPow]; exact (ENNReal.ofReal_pos.2 hDenom).ne')
          (hPow ▸ ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal ((M * Real.sqrt p) ^ p) / ENNReal.ofReal r ^ p :=
        ENNReal.div_le_div_right (hMom p hp₂) _
      _ = ENNReal.ofReal (Real.exp (-p)) := by
        rw [hPow, ← ENNReal.ofReal_div_of_pos hDenom, ← Real.div_rpow (by positivity) hr,
          hRatio, ← Real.exp_mul, neg_one_mul]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
  · calc
      P {ω | ENNReal.ofReal r ≤ N ω} ≤ 1 := prob_le_one
      _ = ENNReal.ofReal (Real.exp 0) := by rw [Real.exp_zero, ENNReal.ofReal_one]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))

/-- Uniform square-root moment growth gives a Gaussian exceedance bound. The numeral `2`
in the exponent allows the same bound at thresholds where the chosen moment order is below two. -/
theorem measure_ge_le_exp_of_eLpNorm_le_sqrt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N : Ω → ℝ≥0∞} {M : ℝ} (hM : 0 < M)
    (hMom : ∀ p : ℝ, 2 ≤ p → eLpNorm N (ENNReal.ofReal p) P ≤ ENNReal.ofReal (M * Real.sqrt p))
    {r : ℝ} (hr : 0 ≤ r) :
    P {ω | ENNReal.ofReal r ≤ N ω} ≤
      ENNReal.ofReal (Real.exp (2 - (r / (Real.exp 1 * M)) ^ 2)) := by
  have hN : AEStronglyMeasurable N P := aestronglyMeasurable_of_eLpNorm_ne_top
    ((hMom 2 le_rfl).trans_lt ENNReal.ofReal_lt_top).ne
  refine measure_ge_le_exp_of_lintegral_rpow_le_sqrt P hN.aemeasurable hM (fun p hp₂ => ?_) hr
  have hp : 0 < p := by linarith
  have h := ENNReal.rpow_le_rpow (hMom p hp₂) hp.le
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top hN,
    ENNReal.toReal_ofReal hp.le, ← lintegral_rpow_enorm_eq_rpow_eLpNorm' hp,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le] at h
  simpa only [enorm_eq_self] using h

/-- The normalized linear moments give the tail at the cutoff in the ordinary lifetime
certificate, retaining both powers in TeX L13485–13488. -/
theorem measure_restartLinear_ge_le_exp {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N : Ω → ℝ≥0∞}
    {M S K κ lambda₁ : ℝ} (hM : 0 < M) (hS : 0 < S) (hK : 0 < K)
    (hMom : ∀ p : ℝ, 2 ≤ p →
      eLpNorm (fun ω => ENNReal.ofReal (S ^ (-κ / 5)) * N ω) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (M * Real.sqrt p)) :
    P {ω | ENNReal.ofReal (K ^ lambda₁ / 2) ≤ N ω} ≤
      ENNReal.ofReal (Real.exp (2 - ((2 * Real.exp 1 * M) ^ 2)⁻¹ *
        K ^ (2 * lambda₁) * S ^ (-(2 * κ / 5)))) := by
  let w := S ^ (-κ / 5)
  have hw : 0 < w := Real.rpow_pos_of_pos hS _
  have hThreshold : 0 ≤ K ^ lambda₁ / 2 := by positivity
  have hScale : {ω | ENNReal.ofReal (K ^ lambda₁ / 2) ≤ N ω} ⊆
      {ω | ENNReal.ofReal (w * (K ^ lambda₁ / 2)) ≤ ENNReal.ofReal w * N ω} := by
    intro ω hω
    change ENNReal.ofReal (w * (K ^ lambda₁ / 2)) ≤ ENNReal.ofReal w * N ω
    rw [ENNReal.ofReal_mul hw.le]
    exact mul_le_mul' le_rfl hω
  have hArg : w * (K ^ lambda₁ / 2) / (Real.exp 1 * M) =
      (2 * Real.exp 1 * M)⁻¹ * K ^ lambda₁ * w := by
    field_simp [(Real.exp_pos 1).ne', hM.ne']
  have hKpow : (K ^ lambda₁) ^ (2 : ℕ) = K ^ (2 * lambda₁) := by
    rw [← Real.rpow_mul_natCast hK.le]
    congr 1
    ring
  have hSpow : w ^ (2 : ℕ) = S ^ (-(2 * κ / 5)) := by
    dsimp only [w]
    rw [← Real.rpow_mul_natCast hS.le]
    congr 1
    ring
  refine (measure_mono hScale).trans
    ((measure_ge_le_exp_of_eLpNorm_le_sqrt P hM hMom (mul_nonneg hw.le hThreshold)).trans_eq ?_)
  rw [hArg, mul_pow, mul_pow, inv_pow, hKpow, hSpow]

/-- Combine the two ordinary linear-norm tails with the local event tail at a fixed candidate.
The constants are chosen before the planned horizon, the data, and the candidate `1 / K`. -/
theorem measure_certifiedLifetime_lt_inv_le_of_restartMoments {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {M C c : ℝ} (hM : 0 < M) (hC : 0 ≤ C) (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧
      ∀ {cap : ℝ≥0} {good : ℝ≥0 → Set Ω} {E : Set Ω} {X Y : Ω → ℝ≥0∞} {K κ lambda₁ : ℝ},
        0 < cap → cap ≤ 1 → (cap : ℝ)⁻¹ ≤ K → 0 ≤ κ → 0 ≤ lambda₁ →
        E ∩ {ω | max (X ω) (Y ω) ≤ ENNReal.ofReal (K ^ lambda₁ / 2)} ⊆ good (Real.toNNReal K⁻¹) →
        P Eᶜ ≤ ENNReal.ofReal (C * Real.exp (-c * K ^ lambda₁)) →
        (∀ p : ℝ, 2 ≤ p →
          eLpNorm (fun ω => ENNReal.ofReal ((cap : ℝ) ^ (-κ / 5)) * X ω) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (M * Real.sqrt p)) →
        (∀ p : ℝ, 2 ≤ p →
          eLpNorm (fun ω => ENNReal.ofReal ((cap : ℝ) ^ (-κ / 5)) * Y ω) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (M * Real.sqrt p)) →
        P {ω | certifiedLifetime cap good ω < Real.toNNReal K⁻¹} ≤
          ENNReal.ofReal (d⁻¹ * Real.exp (-d * K ^ lambda₁)) := by
  let a := ((2 * Real.exp 1 * M) ^ 2)⁻¹
  let D := C + 2 * Real.exp 2
  let d := min c (min a D⁻¹)
  have ha : 0 < a := by dsimp only [a]; positivity
  have hD : 0 < D := by dsimp only [D]; positivity
  have hd : 0 < d := lt_min hc (lt_min ha (inv_pos.mpr hD))
  have hdA : d ≤ a := (min_le_right c _).trans (min_le_left a _)
  have hdD : d ≤ D⁻¹ := (min_le_right c _).trans (min_le_right a _)
  refine ⟨d, hd, ?_⟩
  intro cap good E X Y K κ lambda₁ hcap hcap₁ hK hκ hlambda₁ hCert hEvent hX hY
  have hcapPos : 0 < (cap : ℝ) := by exact_mod_cast hcap
  have hcapLe : (cap : ℝ) ≤ 1 := by exact_mod_cast hcap₁
  have hK₁ : 1 ≤ K := ((one_le_inv₀ hcapPos).2 hcapLe).trans hK
  have hKPos : 0 < K := zero_lt_one.trans_le hK₁
  have hInvPos : 0 < Real.toNNReal K⁻¹ := Real.toNNReal_pos.mpr (inv_pos.mpr hKPos)
  have hInvCap : Real.toNNReal K⁻¹ ≤ cap :=
    Real.toNNReal_le_iff_le_coe.mpr ((inv_le_comm₀ hKPos hcapPos).mpr hK)
  have hGain : 1 ≤ (cap : ℝ) ^ (-(2 * κ / 5)) := by
    rw [← Real.rpow_zero (cap : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_ge hcapPos hcapLe (by linarith)
  have hRate : K ^ lambda₁ ≤ K ^ (2 * lambda₁) * (cap : ℝ) ^ (-(2 * κ / 5)) := by
    refine (Real.rpow_le_rpow_of_exponent_le hK₁ (by linarith : lambda₁ ≤ 2 * lambda₁)).trans ?_
    exact le_mul_of_one_le_right (Real.rpow_nonneg hKPos.le _) hGain
  have hRate' : d * K ^ lambda₁ ≤ a * K ^ (2 * lambda₁) * (cap : ℝ) ^ (-(2 * κ / 5)) := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right hdA (Real.rpow_nonneg hKPos.le _)).trans
      (mul_le_mul_of_nonneg_left hRate ha.le)
  let r := ENNReal.ofReal (K ^ lambda₁ / 2)
  let b := Real.exp 2 * Real.exp (-d * K ^ lambda₁)
  have hLin {N : Ω → ℝ≥0∞} (hN : ∀ p : ℝ, 2 ≤ p →
      eLpNorm (fun ω => ENNReal.ofReal ((cap : ℝ) ^ (-κ / 5)) * N ω) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (M * Real.sqrt p)) : P {ω | r ≤ N ω} ≤ ENNReal.ofReal b := by
    refine (measure_restartLinear_ge_le_exp (κ := κ) (lambda₁ := lambda₁)
      P hM hcapPos hKPos hN).trans ?_
    apply ENNReal.ofReal_le_ofReal
    dsimp only [b]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hRate'])
  have hLocal : P Eᶜ ≤ ENNReal.ofReal (C * Real.exp (-d * K ^ lambda₁)) :=
    hEvent.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      have hRateC := mul_le_mul_of_nonneg_right (min_le_left c (min a D⁻¹))
        (Real.rpow_nonneg hKPos.le lambda₁)
      linarith only [hRateC])) hC))
  have hLinear : P {ω | r < max (X ω) (Y ω)} ≤ ENNReal.ofReal b + ENNReal.ofReal b := by
    have hsub : {ω | r < max (X ω) (Y ω)} ⊆ {ω | r ≤ X ω} ∪ {ω | r ≤ Y ω} := by
      intro ω hω
      change r < max (X ω) (Y ω) at hω
      rcases lt_max_iff.mp hω with h | h
      · exact Or.inl h.le
      · exact Or.inr h.le
    exact (measure_mono hsub).trans
      ((measure_union_le _ _).trans (add_le_add (hLin hX) (hLin hY)))
  calc
    _ ≤ P Eᶜ + P {ω | r < max (X ω) (Y ω)} :=
      measure_certifiedLifetime_lt_le P hInvPos hInvCap hCert
    _ ≤ ENNReal.ofReal (C * Real.exp (-d * K ^ lambda₁)) + (ENNReal.ofReal b + ENNReal.ofReal b) :=
      add_le_add hLocal hLinear
    _ = ENNReal.ofReal (D * Real.exp (-d * K ^ lambda₁)) := by
      have hb : 0 ≤ b := by dsimp only [b]; positivity
      rw [← ENNReal.ofReal_add hb hb, ← ENNReal.ofReal_add (by positivity) (add_nonneg hb hb)]
      congr 1
      dsimp only [D, b]
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ((le_inv_comm₀ hD hd).mpr hdD) (Real.exp_nonneg _))

/-- A positive-power exponential lower tail rules out a zero ordinary lifetime almost surely. -/
theorem ae_certifiedLifetime_pos_of_exp_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {cap : ℝ≥0} {good : ℝ≥0 → Set Ω} {D d lambda₁ : ℝ}
    (hd : 0 < d) (hLambda : 0 < lambda₁)
    (hTail : ∀ ⦃K : ℝ⦄, (cap : ℝ)⁻¹ ≤ K →
      P {ω | certifiedLifetime cap good ω < Real.toNNReal K⁻¹} ≤
        ENNReal.ofReal (D * Real.exp (-d * K ^ lambda₁))) :
    ∀ᵐ ω ∂P, 0 < certifiedLifetime cap good ω := by
  have hRate : Tendsto (fun K : ℝ => -d * K ^ lambda₁) atTop atBot :=
    (tendsto_rpow_atTop hLambda).const_mul_atTop_of_neg (neg_lt_zero.mpr hd)
  have hExp : Tendsto (fun K : ℝ => D * Real.exp (-d * K ^ lambda₁)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using (Real.tendsto_exp_atBot.comp hRate).const_mul D
  have hLim : Tendsto (fun K : ℝ => ENNReal.ofReal (D * Real.exp (-d * K ^ lambda₁)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hExp
  rw [ae_iff]
  apply le_antisymm ?_ zero_le
  apply ge_of_tendsto hLim
  filter_upwards [eventually_ge_atTop (max (cap : ℝ)⁻¹ 1)] with K hK
  have hKPos : 0 < K := zero_lt_one.trans_le ((le_max_right _ _).trans hK)
  have hTPos : 0 < Real.toNNReal K⁻¹ := Real.toNNReal_pos.mpr (inv_pos.mpr hKPos)
  refine (measure_mono ?_).trans (hTail ((le_max_left _ _).trans hK))
  intro ω hω
  change ¬ 0 < certifiedLifetime cap good ω at hω
  exact (not_lt.mp hω).trans_lt hTPos

end YangMillsGlobal

end
