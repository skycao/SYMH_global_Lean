/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.Setting.Torus2

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.LocalTheory.SchauderAndParaproduct
import YangMillsGlobal.LocalTheory.WeightedSpaces
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.ContinuationBounds
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantSmoothing

/-! # Real-variable estimates for covariant Schauder bounds

Internal helpers for issue #105, from `Yang-Mills_Global.tex` §7.2
(L8547–8611, L8648–8686, L8713–8715, L8736–8838) and L10303–10305.
Includes the finite Assumption B loss bound from curvature smallness
(L1796–1801, L9184–9190, L10668–10669).
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace YangMillsGlobal

private theorem integrableOn_of_nonneg_le {f g : ℝ → ℝ} {S : Set ℝ}
    (hS : MeasurableSet S) (hf : Measurable f) (hg : IntegrableOn g S)
    (h0 : ∀ x ∈ S, 0 ≤ f x) (hle : ∀ x ∈ S, f x ≤ g x) : IntegrableOn f S :=
  hg.mono_nonneg hf.aestronglyMeasurable ((ae_restrict_iff' hS).2 (Filter.Eventually.of_forall h0))
    ((ae_restrict_iff' hS).2 (Filter.Eventually.of_forall hle))

private theorem setIntegral_le_mul_length_of_subset_Icc {f : ℝ → ℝ} {S : Set ℝ} {a b B D : ℝ}
    (hS : MeasurableSet S) (hsub : S ⊆ Icc a b) (hf : Measurable f)
    (h0 : ∀ s ∈ S, 0 ≤ f s) (hB : ∀ s ∈ S, f s ≤ B) (hB0 : 0 ≤ B)
    (hD : 0 ≤ D) (hlen : b - a ≤ D) :
    IntegrableOn f S ∧ (∫ s in S, f s) ≤ B * D := by
  have hconst : IntegrableOn (fun _ : ℝ => B) (Icc a b) :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hfi := integrableOn_of_nonneg_le hS hf (hconst.mono_set hsub) h0 hB
  refine ⟨hfi, ?_⟩
  calc
    (∫ s in S, f s) ≤ ∫ _ in S, B := setIntegral_mono_on hfi (hconst.mono_set hsub) hS hB
    _ ≤ ∫ _ in Icc a b, B := setIntegral_mono_set hconst (Filter.Eventually.of_forall fun _ => hB0)
      (Filter.Eventually.of_forall hsub)
    _ = B * max (b - a) 0 := by rw [setIntegral_const, Real.volume_real_Icc, smul_eq_mul, mul_comm]
    _ ≤ B * D := mul_le_mul_of_nonneg_left (max_le hlen hD) hB0

private theorem integral_rpow_Ioc_zero {b p : ℝ} (hb : 0 ≤ b) (hp : -1 < p) :
    (∫ s in Ioc 0 b, s ^ p) = b ^ (p + 1) / (p + 1) := by
  rw [← intervalIntegral.integral_of_le hb, integral_rpow (Or.inl hp),
    Real.zero_rpow (by linarith : p + 1 ≠ 0), sub_zero]

private theorem inv_sq_rpow_of_pos {N : ℝ} (hN : 0 < N) (p : ℝ) :
    ((N ^ 2)⁻¹) ^ p = N ^ (-2 * p) := by
  rw [← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_natCast_mul hN.le]
  push_cast
  congr 1
  ring

private theorem rpow_mul_inv_sq {N : ℝ} (hN : 0 < N) (p : ℝ) :
    N ^ p * (N ^ 2)⁻¹ = N ^ (p - 2) := by
  rw [sub_eq_add_neg, Real.rpow_add hN, Real.rpow_neg hN.le, Real.rpow_two]

/-- Internal (L8549–8553 and L8713–8715, the spatial factor `‖exp(-cN²|x-y|²)‖_{L_y^q}` of the
unweighted Schauder estimate): on `𝕋²` with its unnormalized volume,
`∫ exp(-cN² dist(x,y)²)^q dy ≤ 2π/(q c N²)`, hence the `L^q` norm is
`≤ (2π/(qc))^{1/q} N^{-2/q}`. Rewrite the integrand as `exp(-dist² / (16 d))` with
`d = (16 q c N²)⁻¹` and apply `integral_exp_neg_dist_sq_le`. -/
theorem integral_exp_neg_mul_dist_sq_rpow_le {c q N : ℝ} (hc : 0 < c) (hq : 0 < q)
    (hN : 0 < N) (x : Torus2) :
    Integrable (fun y : Torus2 => Real.exp (-(c * N ^ 2 * dist x y ^ 2)) ^ q) ∧
      (∫ y : Torus2, Real.exp (-(c * N ^ 2 * dist x y ^ 2)) ^ q) ≤
        2 * Real.pi / (q * c * N ^ 2) ∧
      (∫ y : Torus2, Real.exp (-(c * N ^ 2 * dist x y ^ 2)) ^ q) ^ (1 / q) ≤
        (2 * Real.pi / (q * c)) ^ (1 / q) * N ^ (-(2 / q)) := by
  let d := (16 * q * c * N ^ 2)⁻¹
  have hd : 0 < d := by dsimp [d]; positivity
  have heq (y : Torus2) :
      Real.exp (-(c * N ^ 2 * dist x y ^ 2)) ^ q = Real.exp (-dist x y ^ 2 / (16 * d)) := by
    rw [← Real.exp_mul]
    congr 1
    dsimp [d]
    field_simp
  simp_rw [heq]
  have hcont : Continuous (fun y : Torus2 => Real.exp (-dist x y ^ 2 / (16 * d))) :=
    Real.continuous_exp.comp (((continuous_const.dist continuous_id).pow 2).neg.div_const _)
  have hbound := integral_exp_neg_dist_sq_le hd x
  have hbound' : (∫ y : Torus2, Real.exp (-dist x y ^ 2 / (16 * d))) ≤
      2 * Real.pi / (q * c * N ^ 2) := by
    convert hbound using 1
    dsimp [d]
    ring
  refine ⟨hcont.integrable_of_hasCompactSupport (.of_compactSpace _), hbound', ?_⟩
  refine (Real.rpow_le_rpow (integral_nonneg (fun _ => (Real.exp_pos _).le)) hbound'
    (by positivity)).trans_eq ?_
  rw [← div_div, div_eq_mul_inv (2 * Real.pi / (q * c)),
    Real.mul_rpow (by positivity) (by positivity), inv_sq_rpow_of_pos hN]
  congr 2
  ring

/-- Internal (L8550–8555, proof of `local:eq-variant-CS-1`): over the lag window
`t - s ∈ [N⁻²/16, 16N⁻²]`, `∫ min(s, N⁻²)^{-m/2} ds ≲ N^{m-2}` for `m < 2` (the printed cases are
`m = 0, 1`). The part `s ≥ N⁻²` contributes at most `16 N^{m-2}` (window length `≤ 16 N⁻²`), the
part `s < N⁻²` at most `∫₀^{N⁻²} s^{-m/2} ds = N^{m-2}/(1 - m/2)`. -/
theorem exists_integral_lagWindow_min_rpow_le {m : ℝ} (hm : m < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ N t : ℝ, 0 < N →
      IntegrableOn (fun s => (min s (N ^ 2)⁻¹) ^ (-(m / 2)))
        (Ioi 0 ∩ Icc (t - 16 / N ^ 2) (t - 1 / (16 * N ^ 2))) ∧
      (∫ s in Ioi 0 ∩ Icc (t - 16 / N ^ 2) (t - 1 / (16 * N ^ 2)),
          (min s (N ^ 2)⁻¹) ^ (-(m / 2))) ≤ C * N ^ (m - 2) := by
  let p := -(m / 2)
  have hp : -1 < p := by dsimp [p]; linarith
  have hp1 : 0 < p + 1 := by linarith
  refine ⟨(p + 1)⁻¹ + 16, by positivity, ?_⟩
  intro N t hN
  let d := (N ^ 2)⁻¹
  let a := t - 16 / N ^ 2
  let b := t - 1 / (16 * N ^ 2)
  let S := Ioi 0 ∩ Icc a b
  let f : ℝ → ℝ := fun s => (min s d) ^ p
  let g : ℝ → ℝ := (Ioc 0 d).indicator (fun s => s ^ p)
  have hd : 0 < d := by dsimp [d]; positivity
  have hS : MeasurableSet S := measurableSet_Ioi.inter measurableSet_Icc
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioc).2
    (intervalIntegral.intervalIntegrable_rpow' hp).1
  have hconst : IntegrableOn (fun _ : ℝ => d ^ p) S :=
    (integrableOn_const (s := Icc a b)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).mono_set inter_subset_right
  have h0 (s : ℝ) (hs : s ∈ S) : 0 ≤ f s := Real.rpow_nonneg (le_min hs.1.le hd.le) _
  have hle (s : ℝ) (hs : s ∈ S) : f s ≤ g s + d ^ p := by
    have hs0 : 0 < s := hs.1
    by_cases hsd : s ≤ d
    · simp only [f, g, min_eq_left hsd, indicator_of_mem (show s ∈ Ioc 0 d from ⟨hs0, hsd⟩)]
      exact le_add_of_nonneg_right (by positivity)
    · simp [f, g, min_eq_right (le_of_not_ge hsd), hsd]
  have hf : IntegrableOn f S :=
    integrableOn_of_nonneg_le hS (by dsimp [f]; fun_prop) (hg.integrableOn.add hconst) h0 hle
  have hhead : (∫ s in S, g s) ≤ d ^ (p + 1) / (p + 1) := by
    calc
      _ ≤ ∫ s, g s := setIntegral_le_integral hg
        (Filter.Eventually.of_forall fun s => by
          by_cases hs : s ∈ Ioc 0 d
          · simp [g, hs, Real.rpow_nonneg hs.1.le]
          · simp [g, hs])
      _ = _ := by rw [show g = _ from rfl, integral_indicator measurableSet_Ioc,
        integral_rpow_Ioc_zero hd.le hp]
  have hlen : b - a ≤ 16 / N ^ 2 := by
    dsimp [a, b]
    linarith [show 0 ≤ 1 / (16 * N ^ 2) by positivity]
  have htail := (setIntegral_le_mul_length_of_subset_Icc hS
    (show S ⊆ Icc a b from inter_subset_right) (f := fun _ => d ^ p)
    measurable_const (fun _ _ => by positivity) (fun _ _ => le_rfl) (by positivity)
    (by positivity) hlen).2
  refine ⟨hf, ?_⟩
  calc
    _ ≤ ∫ s in S, g s + d ^ p := setIntegral_mono_on hf (hg.integrableOn.add hconst) hS hle
    _ = (∫ s in S, g s) + (∫ _ in S, d ^ p) := integral_add hg.integrableOn hconst
    _ ≤ d ^ (p + 1) / (p + 1) + d ^ p * (16 / N ^ 2) := add_le_add hhead htail
    _ = _ := by
      dsimp only [d]
      rw [inv_sq_rpow_of_pos hN, inv_sq_rpow_of_pos hN,
        show -2 * (p + 1) = m - 2 by dsimp [p]; ring,
        show -2 * p = m by dsimp [p]; ring, div_eq_mul_inv (16 : ℝ),
        mul_left_comm (N ^ m), rpow_mul_inv_sq hN]
      ring

private theorem integral_antitoneOn_lagWindow_le {f : ℝ → ℝ} {a b D : ℝ}
    (hD : 0 ≤ D) (hlen : b - a ≤ D) (hf : AntitoneOn f (Ioi 0))
    (h0 : ∀ s > 0, 0 ≤ f s) (hfi : ∀ R, IntegrableOn f (Ioc 0 R)) :
    (∫ s in Ioi 0 ∩ Icc a b, f s) ≤ ∫ s in Ioc 0 D, f s := by
  let A := max 0 a
  have hA : 0 ≤ A := le_max_left _ _
  have hAB : A ≤ A + D := le_add_of_nonneg_right hD
  have hsub : Ioi (0 : ℝ) ∩ Icc a b ⊆ Icc A (A + D) := by
    rintro s ⟨hs, hsa, hsb⟩
    exact ⟨max_le hs.le hsa, hsb.trans (by linarith [le_max_right 0 a])⟩
  have hsubAE : Ioi (0 : ℝ) ∩ Icc a b ≤ᵐ[volume] Ioc A (A + D) := by
    have heq : Icc A (A + D) =ᵐ[volume] Ioc A (A + D) := Ioc_ae_eq_Icc.symm
    filter_upwards [heq] with s hs hmem
    exact hs ▸ hsub hmem
  have hfi' : IntegrableOn f (Ioc A (A + D)) :=
    (hfi _).mono_set fun _ hs => ⟨hA.trans_lt hs.1, hs.2⟩
  calc
    _ ≤ ∫ s in Ioc A (A + D), f s := setIntegral_mono_set hfi'
      ((ae_restrict_iff' measurableSet_Ioc).2
        (Filter.Eventually.of_forall fun s hs => h0 s (hA.trans_lt hs.1))) hsubAE
    _ = ∫ s in Ioc 0 D, f (s + A) := by
      simpa only [intervalIntegral.integral_of_le hD, intervalIntegral.integral_of_le hAB,
        zero_add, add_comm D A] using (intervalIntegral.integral_comp_add_right
          (a := 0) (b := D) f A).symm
    _ ≤ _ := setIntegral_mono_of_nonneg
      (fun s hs => h0 _ (add_pos_of_pos_of_nonneg hs.1 hA))
      (fun _ hs => hf hs.1 (add_pos_of_pos_of_nonneg hs.1 hA) (le_add_of_nonneg_right hA))
      (hfi D)

private theorem min_mul_rpow_temporal_le {L s m : ℝ} (hs : 0 < s) :
    min (L ^ 2 * s) 1 * s ^ (-((m + 2) / 2)) ≤ L ^ 2 * s ^ (-(m / 2)) := by
  calc
    _ ≤ (L ^ 2 * s) * s ^ (-((m + 2) / 2)) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    _ = _ := by
      rw [mul_assoc, show -(m / 2) = 1 + -((m + 2) / 2) by ring, Real.rpow_add hs,
        Real.rpow_one]

private theorem integral_temporalPower_le {m L N : ℝ} (hm0 : 0 ≤ m) (hm : m < 2)
    (hL : 0 < L) (hN : 0 < N) :
    (∫ s in Ioc 0 (16 / N ^ 2), min (L ^ 2 * s) 1 * s ^ (-((m + 2) / 2))) ≤
      max (16 ^ (1 - m / 2) / ((1 - m / 2) * Real.log 2))
        ((1 - m / 2)⁻¹ / Real.log 2 + 4) *
        (min (L ^ 2 * N ^ (m - 2)) (L ^ m) * Real.log (2 + L / N)) := by
  let f : ℝ → ℝ := fun s => min (L ^ 2 * s) 1 * s ^ (-((m + 2) / 2))
  let D := 16 / N ^ 2
  let d := (L ^ 2)⁻¹
  let p := 1 - m / 2
  let logFactor := Real.log (2 + L / N)
  let C₁ := 16 ^ p / (p * Real.log 2)
  let C₂ := p⁻¹ / Real.log 2 + 4
  change (∫ s in Ioc 0 D, f s) ≤
    max C₁ C₂ * (min (L ^ 2 * N ^ (m - 2)) (L ^ m) * logFactor)
  have hp : 0 < p := by dsimp [p]; linarith
  have hD : 0 < D := by dsimp [D]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ logFactor :=
    Real.log_le_log (by norm_num) (le_add_of_nonneg_right (by positivity))
  have hlog0 : 0 ≤ logFactor := hlog2.le.trans hlog
  have h0 (s : ℝ) (hs : 0 < s) : 0 ≤ f s := by dsimp [f]; positivity
  have hg (b : ℝ) : IntegrableOn (fun s : ℝ => L ^ 2 * s ^ (-(m / 2))) (Ioc 0 b) :=
    (intervalIntegral.intervalIntegrable_rpow' (r := -(m / 2))
      (by linarith : -1 < -(m / 2))).1.const_mul _
  have hf (b : ℝ) : IntegrableOn f (Ioc 0 b) :=
    integrableOn_of_nonneg_le measurableSet_Ioc (by dsimp [f]; fun_prop) (hg b)
      (fun s hs => h0 s hs.1) (fun _ hs => min_mul_rpow_temporal_le hs.1)
  have hhead (b : ℝ) (hb : 0 ≤ b) : (∫ s in Ioc 0 b, f s) ≤ L ^ 2 * (b ^ p / p) := by
    calc
      _ ≤ ∫ s in Ioc 0 b, L ^ 2 * s ^ (-(m / 2)) :=
        setIntegral_mono_on (hf b) (hg b) measurableSet_Ioc
          (fun _ hs => min_mul_rpow_temporal_le hs.1)
      _ = _ := by
        rw [integral_const_mul, integral_rpow_Ioc_zero hb (by linarith : -1 < -(m / 2)),
          show -(m / 2) + 1 = p by dsimp [p]; ring]
  have hscaled (X : ℝ) (hX : 0 < X) :
      ((X ^ 2)⁻¹) ^ p = X ^ (m - 2) := by
    rw [inv_sq_rpow_of_pos hX, show -2 * p = m - 2 by dsimp [p]; ring]
  have hsmall : (∫ s in Ioc 0 D, f s) ≤ C₁ * (L ^ 2 * N ^ (m - 2) * logFactor) := by
    have hDp : D ^ p = 16 ^ p * N ^ (m - 2) := by
      dsimp only [D]
      rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (by positivity), hscaled N hN]
    have hcoeff : 16 ^ p / p ≤ C₁ * logFactor := by
      calc
        _ = C₁ * Real.log 2 := by dsimp [C₁]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by dsimp [C₁]; positivity)
    calc
      _ ≤ L ^ 2 * (D ^ p / p) := hhead D hD.le
      _ = (16 ^ p / p) * (L ^ 2 * N ^ (m - 2)) := by rw [hDp]; ring
      _ ≤ (C₁ * logFactor) * (L ^ 2 * N ^ (m - 2)) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = _ := by ring
  let B := max d D
  have hb : d ≤ B := le_max_left _ _
  have hB : 0 < B := hd.trans_le hb
  have hlogB : Real.log (B / d) ≤ 4 * logFactor := by
    have hratio : D / d = 16 * (L / N) ^ 2 := by
      dsimp [D, d]
      rw [div_inv_eq_mul, div_pow]
      ring
    have hx : 0 ≤ L / N := by positivity
    calc
      _ ≤ Real.log (1 + 16 * (L / N) ^ 2) := by
        apply Real.log_le_log (by positivity)
        change max d D / d ≤ _
        rw [div_eq_mul_inv, max_mul_of_nonneg _ _ (by positivity), mul_inv_cancel₀ hd.ne',
          ← div_eq_mul_inv, hratio]
        exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left zero_le_one)
      _ ≤ Real.log ((2 + L / N) ^ 4) := by
        apply Real.log_le_log (by positivity)
        nlinarith only [hx, sq_nonneg (L / N), pow_nonneg hx 3, pow_nonneg hx 4]
      _ = _ := by rw [Real.log_pow]; rfl
  have htail (s : ℝ) (hs : s ∈ Ioc d B) : f s ≤ L ^ m * s⁻¹ := by
    have hs0 := hd.trans hs.1
    have hpow : s ^ (-(m / 2)) ≤ L ^ m := by
      refine (Real.rpow_le_rpow_of_nonpos hd hs.1.le (by linarith)).trans_eq ?_
      dsimp only [d]
      rw [inv_sq_rpow_of_pos hL, show -2 * -(m / 2) = m by ring]
    calc
      _ ≤ s ^ (-((m + 2) / 2)) := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (min_le_right (L ^ 2 * s) 1)
            (Real.rpow_nonneg hs0.le (-((m + 2) / 2)))
      _ = s ^ (-(m / 2)) * s⁻¹ := by
        rw [show -((m + 2) / 2) = -(m / 2) + -1 by ring, Real.rpow_add hs0,
          Real.rpow_neg_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by positivity)
  have hinv : IntegrableOn (fun s : ℝ => s⁻¹) (Ioc d B) := by
    have hc : ContinuousOn (fun s : ℝ => s⁻¹) (Icc d B) :=
      continuousOn_id.inv₀ fun _ hs => (hd.trans_le hs.1).ne'
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsplit : (∫ s in Ioc 0 B, f s) = (∫ s in Ioc 0 d, f s) + ∫ s in Ioc d B, f s := by
    have hright : IntegrableOn f (Ioc d B) :=
      (hf B).mono_set fun _ hs => ⟨hd.trans hs.1, hs.2⟩
    simpa only [intervalIntegral.integral_of_le hd.le, intervalIntegral.integral_of_le hb,
      intervalIntegral.integral_of_le hB.le] using
      (intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hd.le).2 (hf d))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).2 hright)).symm
  have hlarge : (∫ s in Ioc 0 D, f s) ≤ C₂ * (L ^ m * logFactor) := by
    have hhead' : L ^ 2 * (d ^ p / p) = L ^ m * p⁻¹ := by
      rw [show d ^ p = L ^ (m - 2) from hscaled L hL, div_eq_mul_inv, ← mul_assoc,
        ← Real.rpow_two L, ← Real.rpow_add hL, show 2 + (m - 2) = m by ring]
    have htail' : (∫ s in Ioc d B, f s) ≤ L ^ m * (4 * logFactor) := by
      calc
        _ ≤ ∫ s in Ioc d B, L ^ m * s⁻¹ := setIntegral_mono_of_nonneg
          (fun s hs => h0 s (hd.trans hs.1)) htail (hinv.const_mul _)
        _ = L ^ m * Real.log (B / d) := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le hb, integral_inv_of_pos hd hB]
        _ ≤ _ := mul_le_mul_of_nonneg_left hlogB (by positivity)
    have hcoeff : p⁻¹ ≤ p⁻¹ / Real.log 2 * logFactor := by
      calc
        _ = p⁻¹ / Real.log 2 * Real.log 2 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
    calc
      _ ≤ ∫ s in Ioc 0 B, f s := setIntegral_mono_set (hf B)
        ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun s hs => h0 s hs.1))
        (Filter.Eventually.of_forall (Ioc_subset_Ioc_right (le_max_right d D)))
      _ = _ := hsplit
      _ ≤ L ^ m * p⁻¹ + L ^ m * (4 * logFactor) := by
        exact add_le_add ((hhead d hd.le).trans_eq hhead') htail'
      _ ≤ L ^ m * (p⁻¹ / Real.log 2 * logFactor) + L ^ m * (4 * logFactor) :=
        add_le_add (mul_le_mul_of_nonneg_left hcoeff (Real.rpow_nonneg hL.le m)) le_rfl
      _ = _ := by dsimp [C₂]; ring
  rw [min_mul_of_nonneg _ _ hlog0, mul_min_of_nonneg _ _ (by dsimp [C₁, C₂]; positivity)]
  exact le_min (hsmall.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    (hlarge.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

/-- Internal (L8587–8606, the temporal-majorant `L¹_s` norms in the proof of
`local:eq-covariant-Schauder-2`): for `0 ≤ m < 2`, over the lag window,
`∫ min(L²s, L²(t-s), 1) min(s, N⁻²)^{-(m+2)/2} ds
  ≲ min(L² N^{m-2}, L^m) log(2 + L/N) + min(N^m, N^{m-2} L²)`.
Split `min(s,N⁻²)^{-(m+2)/2} ≤ s^{-(m+2)/2} + N^{m+2}` (L8593). The first part, with
`min(L²s, 1) ≤ 1{s ≥ L⁻²} + L² s 1{s < L⁻²}`, gives
`min(L^{m+2}N^{-2}, L^m log(1 + 16L²/N²)) + C min(L²N^{m-2}, L^m)` (L8595–8598; the logarithm
from `∫_a^{a+16N⁻²} ds/s` with `a ≥ L⁻²`, and `s^{-m/2} ≤ L^m` there). The second part, with
`min(L²(t-s), 1)`, gives `256 min(N^m, N^{m-2}L²)` (L8602–8605). -/
theorem exists_integral_lagWindow_temporalMajorant_le {m : ℝ} (hm0 : 0 ≤ m) (hm : m < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ L N t : ℝ, 0 < L → 0 < N →
      IntegrableOn
        (fun s => min (min (L ^ 2 * s) (L ^ 2 * (t - s))) 1 *
          (min s (N ^ 2)⁻¹) ^ (-((m + 2) / 2)))
        (Ioi 0 ∩ Icc (t - 16 / N ^ 2) (t - 1 / (16 * N ^ 2))) ∧
      (∫ s in Ioi 0 ∩ Icc (t - 16 / N ^ 2) (t - 1 / (16 * N ^ 2)),
          min (min (L ^ 2 * s) (L ^ 2 * (t - s))) 1 * (min s (N ^ 2)⁻¹) ^ (-((m + 2) / 2))) ≤
        C * (min (L ^ 2 * N ^ (m - 2)) (L ^ m) * Real.log (2 + L / N) +
          min (N ^ m) (N ^ (m - 2) * L ^ 2)) := by
  let C := max (16 ^ (1 - m / 2) / ((1 - m / 2) * Real.log 2))
    ((1 - m / 2)⁻¹ / Real.log 2 + 4)
  refine ⟨max C 256, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro L N t hL hN
  let a := t - 16 / N ^ 2
  let b := t - 1 / (16 * N ^ 2)
  let S := Ioi 0 ∩ Icc a b
  let D := 16 / N ^ 2
  let p := -((m + 2) / 2)
  let q : ℝ → ℝ := fun s => min (min (L ^ 2 * s) (L ^ 2 * (t - s))) 1
  let f : ℝ → ℝ := fun s => q s * (min s (N ^ 2)⁻¹) ^ p
  let g : ℝ → ℝ := fun s => min (L ^ 2 * s) 1 * s ^ p
  let k : ℝ → ℝ := fun s => q s * N ^ (m + 2)
  have hD : 0 < D := by dsimp [D]; positivity
  have hS : MeasurableSet S := measurableSet_Ioi.inter measurableSet_Icc
  have hlen : b - a ≤ D := by
    dsimp [a, b, D]
    linarith [show 0 ≤ 1 / (16 * N ^ 2) by positivity]
  have hlag (s : ℝ) (hs : s ∈ S) : 0 ≤ t - s ∧ t - s ≤ D := by
    obtain ⟨_, hslo, hshi⟩ := hs
    dsimp [a, b] at hslo hshi
    exact ⟨by linarith [show 0 ≤ 1 / (16 * N ^ 2) by positivity], by dsimp [D]; linarith⟩
  have hq0 (s : ℝ) (hs : s ∈ S) : 0 ≤ q s := by
    have hs0 := (show 0 < s from hs.1).le
    have hts := (hlag s hs).1
    dsimp [q]
    positivity
  have hg0 (s : ℝ) (hs : 0 < s) : 0 ≤ g s := by dsimp [g]; positivity
  have hgi (R : ℝ) : IntegrableOn g (Ioc 0 R) :=
    integrableOn_of_nonneg_le measurableSet_Ioc (by dsimp [g, p]; fun_prop)
      ((intervalIntegral.intervalIntegrable_rpow' (r := -(m / 2))
        (by linarith)).1.const_mul (L ^ 2))
      (fun s hs => hg0 s hs.1) (fun _ hs => min_mul_rpow_temporal_le hs.1)
  have hgiS : IntegrableOn g S :=
    (hgi b).mono_set fun _ hs => ⟨hs.1, hs.2.2⟩
  have hanti : AntitoneOn g (Ioi 0) := by
    intro s hs u hu hsu
    change 0 < s at hs
    change 0 < u at hu
    have heq (v : ℝ) (hv : 0 < v) :
        g v = min (L ^ 2 * v ^ (-(m / 2))) (v ^ p) := by
      dsimp only [g]
      rw [min_mul_of_nonneg _ _ (by positivity), one_mul, mul_assoc,
        show -(m / 2) = 1 + p by dsimp [p]; ring, Real.rpow_add hv, Real.rpow_one]
    rw [heq _ hs, heq _ hu]
    exact min_le_min
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hs hsu (by linarith)) (sq_nonneg L))
      (Real.rpow_le_rpow_of_nonpos hs hsu (by dsimp [p]; linarith))
  have hgBound : (∫ s in S, g s) ≤
      C * (min (L ^ 2 * N ^ (m - 2)) (L ^ m) * Real.log (2 + L / N)) :=
    (integral_antitoneOn_lagWindow_le hD.le hlen hanti hg0 hgi).trans
      (integral_temporalPower_le hm0 hm hL hN)
  have hk0 (s : ℝ) (hs : s ∈ S) : 0 ≤ k s :=
    mul_nonneg (hq0 s hs) (by positivity)
  have hk1 := setIntegral_le_mul_length_of_subset_Icc hS
    (show S ⊆ Icc a b from inter_subset_right) (f := k)
    (by dsimp [k, q]; fun_prop) hk0
    (fun s _ => mul_le_of_le_one_left (by positivity) (min_le_right _ _))
    (Real.rpow_nonneg hN.le _) hD.le hlen
  have hk2 := setIntegral_le_mul_length_of_subset_Icc hS
    (show S ⊆ Icc a b from inter_subset_right) (f := k)
    (by dsimp [k, q]; fun_prop) hk0
    (fun s hs => mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans ((min_le_right _ _).trans
        (mul_le_mul_of_nonneg_left (hlag s hs).2 (sq_nonneg L)))) (by positivity))
    (show 0 ≤ (L ^ 2 * D) * N ^ (m + 2) by positivity) hD.le hlen
  have hkBound : (∫ s in S, k s) ≤ 256 * min (N ^ m) (N ^ (m - 2) * L ^ 2) := by
    have hscaled : N ^ (m + 2) * D = 16 * N ^ m := by
      dsimp only [D]
      rw [div_eq_mul_inv, mul_left_comm, rpow_mul_inv_sq hN,
        show m + 2 - 2 = m by ring]
    rw [mul_min_of_nonneg _ _ (by norm_num)]
    refine le_min (hk1.2.trans ?_) (hk2.2.trans_eq ?_)
    · rw [hscaled]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    · rw [mul_assoc, hscaled]
      dsimp only [D]
      rw [div_eq_mul_inv]
      calc
        _ = 256 * (N ^ m * (N ^ 2)⁻¹ * L ^ 2) := by ring
        _ = _ := by rw [rpow_mul_inv_sq hN]
  have hf0 (s : ℝ) (hs : s ∈ S) : 0 ≤ f s :=
    mul_nonneg (hq0 s hs) (Real.rpow_nonneg (le_min hs.1.le (by positivity)) _)
  have hle (s : ℝ) (hs : s ∈ S) : f s ≤ g s + k s := by
    have hs0 : 0 < s := hs.1
    by_cases hsd : s ≤ (N ^ 2)⁻¹
    · have hqg : q s ≤ min (L ^ 2 * s) 1 := min_le_min (min_le_left _ _) le_rfl
      exact (show f s ≤ g s by
        dsimp only [f, g]
        rw [min_eq_left hsd]
        exact mul_le_mul_of_nonneg_right hqg (by positivity)).trans
          (le_add_of_nonneg_right (hk0 s hs))
    · have heq : ((N ^ 2)⁻¹) ^ p = N ^ (m + 2) := by
        rw [inv_sq_rpow_of_pos hN, show -2 * p = m + 2 by dsimp [p]; ring]
      have hfK : f s = k s := by dsimp only [f, k]; rw [min_eq_right (le_of_not_ge hsd), heq]
      rw [hfK]
      exact le_add_of_nonneg_left (hg0 s hs0)
  have hfi := integrableOn_of_nonneg_le hS (by dsimp [f, q, p]; fun_prop)
    (hgiS.add hk1.1) hf0 hle
  refine ⟨hfi, ?_⟩
  calc
    _ ≤ ∫ s in S, g s + k s := setIntegral_mono_on hfi (hgiS.add hk1.1) hS hle
    _ = (∫ s in S, g s) + ∫ s in S, k s := integral_add hgiS hk1.1
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add
        (hgBound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (mul_nonneg (le_min (by positivity) (by positivity))
            (Real.log_nonneg (by linarith [show 0 ≤ L / N by positivity])))))
        (hkBound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (le_min (by positivity) (by positivity))))

/-- Internal (L8607–8611, end of the proof of `local:eq-covariant-Schauder-2`): for `-2 < β < 0`
and `m < 2 + β`, the log-weighted dyadic sum over `L = 2^j`,
`∑_L L^{-2-β} (min(L²N^{m-2}, L^m) log(2 + L/N) + min(N^m, N^{m-2}L²)) ≲ N^{m-β-2}`,
uniformly in `N ≥ 1` and in the number of summed blocks. For `L ≤ N` both terms are
`≲ L^{-β} N^{m-2}` (sum `≲ N^{-β}` as `β < 0`); for `L > N` they are
`L^{m-2-β} log(2 + L/N)` and `L^{-2-β} N^m`, geometric tails since `m - 2 - β < 0` and
`-2 - β < 0`. -/
theorem exists_sum_dyadic_log_temporalMajorant_le {β m : ℝ} (hβ : β < 0) (hβ' : -2 < β)
    (hm : m < 2 + β) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N → ∀ K : ℕ,
      (∑ j ∈ Finset.range K, ((2 : ℝ) ^ j) ^ (-2 - β) *
        (min (((2 : ℝ) ^ j) ^ 2 * N ^ (m - 2)) (((2 : ℝ) ^ j) ^ m) *
            Real.log (2 + (2 : ℝ) ^ j / N) +
          min (N ^ m) (N ^ (m - 2) * ((2 : ℝ) ^ j) ^ 2))) ≤
        C * N ^ (m - β - 2) := by
  classical
  let ε := (2 + β - m) / 2
  let c := 2 + β
  let A := (3 : ℝ) ^ ε / ε
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hc : 0 < c := by dsimp [c]; linarith
  have hA : 0 < A := by dsimp [A]; positivity
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨C₀, hC₀, boundHead⟩ := sum_dyadic_head_rpow_le (neg_pos.mpr hβ)
  obtain ⟨C₁, hC₁, boundTail₁⟩ := sum_dyadic_tail_rpow_neg_le hε
  obtain ⟨C₂, hC₂, boundTail₂⟩ := sum_dyadic_tail_rpow_neg_le hc
  refine ⟨(Real.log 3 + 1) * C₀ + A * C₁ + C₂, by positivity, ?_⟩
  intro N hN K
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  let f (L : ℝ) := L ^ (-2 - β) *
    (min (L ^ 2 * N ^ (m - 2)) (L ^ m) * Real.log (2 + L / N) +
      min (N ^ m) (N ^ (m - 2) * L ^ 2))
  let H := (Finset.range K).filter (fun j => (2 : ℝ) ^ j ≤ N)
  let T := (Finset.range K).filter (fun j => ¬ (2 : ℝ) ^ j ≤ N)
  let T' := (Finset.range K).filter (fun j => N ≤ (2 : ℝ) ^ j)
  have hincl : T ⊆ T' := by
    intro j hj
    obtain ⟨hjK, hN'⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hjK, (lt_of_not_ge hN').le⟩
  have hhead (L : ℝ) (hL : 0 < L) (hLN : L ≤ N) :
      f L ≤ ((Real.log 3 + 1) * N ^ (m - 2)) * L ^ (-β) := by
    have hlog : Real.log (2 + L / N) ≤ Real.log 3 := by
      apply Real.log_le_log (by positivity)
      have hratio : L / N ≤ 1 := (div_le_one hN0).2 hLN
      linarith
    calc
      f L ≤ L ^ (-2 - β) * (L ^ 2 * N ^ (m - 2) * Real.log 3 + N ^ (m - 2) * L ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul (min_le_left _ _) hlog
            (Real.log_nonneg (by linarith [show 0 ≤ L / N by positivity])) (by positivity))
          (min_le_right _ _)) (by positivity)
      _ = _ := by
        have hpow : L ^ (-2 - β) * L ^ 2 = L ^ (-β) := by
          rw [← Real.rpow_two L, ← Real.rpow_add hL, show -2 - β + 2 = -β by ring]
        calc
          _ = (L ^ (-2 - β) * L ^ 2) * ((Real.log 3 + 1) * N ^ (m - 2)) := by ring
          _ = _ := by rw [hpow, mul_comm]
  have htail (L : ℝ) (hL : 0 < L) (hNL : N ≤ L) :
      f L ≤ (A * N ^ (-ε)) * L ^ (-ε) + N ^ m * L ^ (-c) := by
    have hratio : 1 ≤ L / N := (one_le_div hN0).2 hNL
    have hlog : Real.log (2 + L / N) ≤ A * (L ^ ε * N ^ (-ε)) := by
      calc
        _ ≤ (2 + L / N) ^ ε / ε := Real.log_le_rpow_div (by positivity) hε
        _ ≤ (3 * (L / N)) ^ ε / ε := by
          apply div_le_div_of_nonneg_right _ hε.le
          exact Real.rpow_le_rpow (by positivity) (by linarith) hε.le
        _ = _ := by
          rw [Real.mul_rpow (by norm_num) (by positivity), Real.div_rpow hL.le hN0.le,
            Real.rpow_neg hN0.le]
          dsimp [A]
          ring
    have hpow : L ^ (-2 - β) * L ^ m * L ^ ε = L ^ (-ε) := by
      rw [← Real.rpow_add hL, ← Real.rpow_add hL]
      congr 1
      dsimp [ε]
      ring
    calc
      f L ≤ L ^ (-2 - β) * (L ^ m * (A * (L ^ ε * N ^ (-ε))) + N ^ m) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul (min_le_right _ _) hlog
            (Real.log_nonneg (by linarith)) (by positivity))
          (min_le_left _ _)) (by positivity)
      _ = (A * N ^ (-ε)) * (L ^ (-2 - β) * L ^ m * L ^ ε) + N ^ m * L ^ (-2 - β) := by
        ring
      _ = _ := by rw [hpow, show -2 - β = -c by dsimp [c]; ring]
  have hH : (∑ j ∈ H, f ((2 : ℝ) ^ j)) ≤ (Real.log 3 + 1) * C₀ * N ^ (m - β - 2) := by
    calc
      _ ≤ ∑ j ∈ H, ((Real.log 3 + 1) * N ^ (m - 2)) * ((2 : ℝ) ^ j) ^ (-β) :=
        Finset.sum_le_sum fun j hj => hhead _ (by positivity) (Finset.mem_filter.mp hj).2
      _ ≤ ((Real.log 3 + 1) * N ^ (m - 2)) * (C₀ * N ^ (-β)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (boundHead N hN0 K) (by positivity)
      _ = _ := by
        calc
          _ = (Real.log 3 + 1) * C₀ * (N ^ (m - 2) * N ^ (-β)) := by ring
          _ = _ := by rw [← Real.rpow_add hN0, show m - 2 + -β = m - β - 2 by ring]
  have hT : (∑ j ∈ T, f ((2 : ℝ) ^ j)) ≤ (A * C₁ + C₂) * N ^ (m - β - 2) := by
    calc
      _ ≤ ∑ j ∈ T, ((A * N ^ (-ε)) * ((2 : ℝ) ^ j) ^ (-ε) + N ^ m * ((2 : ℝ) ^ j) ^ (-c)) :=
        Finset.sum_le_sum fun j hj => htail _ (by positivity)
          (lt_of_not_ge (Finset.mem_filter.mp hj).2).le
      _ ≤ ∑ j ∈ T', ((A * N ^ (-ε)) * ((2 : ℝ) ^ j) ^ (-ε) + N ^ m * ((2 : ℝ) ^ j) ^ (-c)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hincl (by intros; positivity)
      _ ≤ (A * N ^ (-ε)) * (C₁ * N ^ (-ε)) + N ^ m * (C₂ * N ^ (-c)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left (boundTail₁ N hN0 K) (by positivity))
          (mul_le_mul_of_nonneg_left (boundTail₂ N hN0 K) (by positivity))
      _ = A * C₁ * (N ^ (-ε) * N ^ (-ε)) + C₂ * (N ^ m * N ^ (-c)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hN0, ← Real.rpow_add hN0,
          show -ε + -ε = m - β - 2 by dsimp [ε]; ring,
          show m + -c = m - β - 2 by dsimp [c]; ring, ← add_mul]
  change (∑ j ∈ Finset.range K, f ((2 : ℝ) ^ j)) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range K) (fun j => (2 : ℝ) ^ j ≤ N)]
  exact (add_le_add hH hT).trans_eq (by ring)

private theorem scale_le_of_scaled_time_le {A B u v : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hu : A ^ 2 * u ≤ 16) (hv : 1 / 16 ≤ B ^ 2 * v) (hvu : v ≤ 2 * u) :
    A ≤ 32 * B := by
  have hAv : A ^ 2 * v ≤ 32 := by
    nlinarith only [hu, mul_le_mul_of_nonneg_left hvu (sq_nonneg A)]
  have hsq : A ^ 2 ≤ (32 * B) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg A),
      mul_le_mul_of_nonneg_left hAv (sq_nonneg B), sq_nonneg B]
  exact (sq_le_sq₀ hA.le (by positivity)).mp hsq

/-- Internal (L8667, proof of `local:prop-weighted-covariant-Schauder`): if `t ∼ K⁻²`,
`t - s ∼ N⁻²` and `s ∼ M⁻²` (each as `χ(·) ≠ 0` for a `χ` supported in `[1/16, 16]`), then
`K ∼ M ≲ N` or `K ∼ N ≲ M`, with constant `32`: since `t = (t - s) + s`, the larger of `s` and
`t - s` lies in `[t/2, t]`, which gives `K² ≤ 256 M²`, `M² ≤ 512 K²`, `M² ≤ 256 N²` when
`s ≥ t - s`, and symmetrically otherwise. -/
theorem lag_support_trichotomy {χ : ℝ → ℝ} (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    {K M N t s : ℝ} (hK : 0 < K) (hM : 0 < M) (hN : 0 < N) (hKt : χ (K ^ 2 * t) ≠ 0)
    (hNts : χ (N ^ 2 * (t - s)) ≠ 0) (hMs : χ (M ^ 2 * s) ≠ 0) :
    (K ≤ 32 * M ∧ M ≤ 32 * K ∧ M ≤ 32 * N) ∨ (K ≤ 32 * N ∧ N ≤ 32 * K ∧ N ≤ 32 * M) := by
  obtain ⟨hKtlo, hKthi⟩ := hSupp (Function.mem_support.mpr hKt)
  obtain ⟨hNtslo, hNtshi⟩ := hSupp (Function.mem_support.mpr hNts)
  obtain ⟨hMslo, hMshi⟩ := hSupp (Function.mem_support.mpr hMs)
  have hlag : 0 < t - s :=
    pos_of_mul_pos_right ((by norm_num : (0 : ℝ) < 1 / 16).trans_le hNtslo) (sq_nonneg N)
  have hs : 0 < s :=
    pos_of_mul_pos_right ((by norm_num : (0 : ℝ) < 1 / 16).trans_le hMslo) (sq_nonneg M)
  rcases le_total (t - s) s with h | h
  · exact Or.inl ⟨scale_le_of_scaled_time_le hK hM hKthi hMslo (by linarith),
      scale_le_of_scaled_time_le hM hK hMshi hKtlo (by linarith),
      scale_le_of_scaled_time_le hM hN hMshi hNtslo (by linarith)⟩
  · exact Or.inr ⟨scale_le_of_scaled_time_le hK hN hKthi hNtslo (by linarith),
      scale_le_of_scaled_time_le hN hK hNtshi hKtlo (by linarith),
      scale_le_of_scaled_time_le hN hM hNtshi hMslo (by linarith)⟩

/-- Internal (L8676, case `M ∼ K ≲ N` of the proof of `local:prop-weighted-covariant-Schauder`,
"the sum over `M` only contains a bounded number of terms"): at most `11` dyadic `M = 2^j`
satisfy `M ∼ K` in the sense of `lag_support_trichotomy` (`K ≤ 32 M`, `M ≤ 32 K`), since
`2^j ∈ [K/32, 32K]` and `32 · 32 = 2^{10}`: all such `j` lie in `[j₀, j₀ + 10]` for the least
one `j₀` (no sign condition on `K` is needed: for `K ≤ 0` the set is empty). -/
theorem card_filter_dyadic_sim_le (K : ℝ) (L : ℕ) :
    ((Finset.range L).filter
      (fun j => K ≤ 32 * (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ 32 * K)).card ≤ 11 := by
  let S := (Finset.range L).filter (fun j => K ≤ 32 * (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ 32 * K)
  change S.card ≤ 11
  by_cases hS : S.Nonempty
  · let j₀ := S.min' hS
    have hlo : K ≤ 32 * (2 : ℝ) ^ j₀ := (Finset.mem_filter.mp (S.min'_mem hS)).2.1
    have hsub : S ⊆ Finset.Icc j₀ (j₀ + 10) := by
      intro j hj
      have hhi : (2 : ℝ) ^ j ≤ 32 * K := (Finset.mem_filter.mp hj).2.2
      have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j₀ + 10) := by
        rw [pow_add]
        norm_num
        linarith
      exact Finset.mem_Icc.mpr ⟨S.min'_le j hj,
        (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 hpow⟩
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

/-- Internal (L8675–8676, case `M ∼ K ≲ N` of the proof of
`local:prop-weighted-covariant-Schauder`, the prefactor `K^{ν-η}` with `N_lo ≤ K ≲ N`): for any
exponent `e` and `c > 0`, `K^e ≤ C max(N^e, N_lo^e)` whenever `0 < N_lo ≤ K ≤ cN`
(`K^e ≤ c^e N^e` if `e ≥ 0`, `K^e ≤ N_lo^e` if `e < 0`). -/
theorem exists_rpow_le_mul_max_of_le_of_le_mul {e c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ Nlo K N : ℝ, 0 < Nlo → Nlo ≤ K → K ≤ c * N →
      K ^ e ≤ C * max (N ^ e) (Nlo ^ e) := by
  refine ⟨max (c ^ e) 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro Nlo K N hNlo hK hKN
  have hK0 := hNlo.trans_le hK
  have hN := pos_of_mul_pos_right (hK0.trans_le hKN) hc.le
  rcases le_total 0 e with he | he
  · calc
      K ^ e ≤ (c * N) ^ e := Real.rpow_le_rpow hK0.le hKN he
      _ = c ^ e * N ^ e := Real.mul_rpow hc.le hN.le
      _ ≤ _ := mul_le_mul (le_max_left _ _) (le_max_left _ _) (by positivity) (by positivity)
  · calc
      K ^ e ≤ Nlo ^ e := Real.rpow_le_rpow_of_nonpos hNlo hK he
      _ = 1 * Nlo ^ e := (one_mul _).symm
      _ ≤ _ := mul_le_mul (le_max_right _ _) (le_max_right _ _) (by positivity) (by positivity)

/-- Internal (L8752–8756, `kernel:eq-prelim-estimate-weights`; also the weighted lag integral at
L10303–10305): for `η > -2` and the interval `I = [0 ∨ (t₀ - cM⁻²), t₀]`,
`t₀^{-η/2} ∫_I t^{η/2} dt ≤ C M⁻²`. If `t₀ > 2cM⁻²` then `t ≥ t₀/2` on `I`, so
`t^{η/2} ≤ max(2^{-η/2}, 1) t₀^{η/2}` and `|I| ≤ cM⁻²`; otherwise
`∫₀^{t₀} t^{η/2} = t₀^{1+η/2}/(1+η/2)` and `t₀ ≤ 2cM⁻²`. (For `c ≤ 0`, `M = 0` or `t₀ ≤ 0` the
interval is empty.) -/
theorem exists_rpow_neg_mul_integral_rpow_window_le {η c : ℝ} (hη : -2 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M t₀ : ℝ,
      IntegrableOn (fun t => t ^ (η / 2)) (Ioc (max 0 (t₀ - c / M ^ 2)) t₀) ∧
      t₀ ^ (-η / 2) * (∫ t in Ioc (max 0 (t₀ - c / M ^ 2)) t₀, t ^ (η / 2)) ≤ C / M ^ 2 := by
  let p := η / 2
  let B := max (1 : ℝ) (2 ^ (-p))
  let C := max (2 / (p + 1)) B
  have hp : -1 < p := by dsimp [p]; linarith
  have hp1 : 0 < p + 1 := by linarith
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hC : 0 < C := hB.trans_le (le_max_right _ _)
  refine ⟨C * max c 1, mul_pos hC (zero_lt_one.trans_le (le_max_right _ _)), ?_⟩
  intro M t₀
  let d := c / M ^ 2
  let a := max 0 (t₀ - d)
  have ha : 0 ≤ a := le_max_left _ _
  have ha' : t₀ - d ≤ a := le_max_right _ _
  have hi : IntegrableOn (fun s => s ^ p) (Ioc 0 t₀) :=
    (intervalIntegral.intervalIntegrable_rpow' hp).1
  refine ⟨hi.mono_set (Ioc_subset_Ioc_left ha), ?_⟩
  change t₀ ^ (-η / 2) * (∫ s in Ioc a t₀, s ^ p) ≤ C * max c 1 / M ^ 2
  rw [show -η / 2 = -p by dsimp [p]; ring]
  by_cases ht : a < t₀
  · have ht₀ := ha.trans_lt ht
    have hd : 0 ≤ d := by linarith
    have hscale : t₀ ^ (-p) * t₀ ^ p = 1 := by
      rw [← Real.rpow_add ht₀, neg_add_cancel, Real.rpow_zero]
    suffices hbound : t₀ ^ (-p) * (∫ s in Ioc a t₀, s ^ p) ≤ C * d by
      refine hbound.trans ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg M))
        hC.le
    by_cases hsmall : t₀ ≤ 2 * d
    · have hint : (∫ s in Ioc a t₀, s ^ p) ≤ t₀ ^ (p + 1) / (p + 1) := by
        rw [← integral_rpow_Ioc_zero ht₀.le hp]
        exact setIntegral_mono_set hi
          ((ae_restrict_iff' measurableSet_Ioc).2
            (Filter.Eventually.of_forall fun _ hs => Real.rpow_nonneg hs.1.le p))
          (Filter.Eventually.of_forall (Ioc_subset_Ioc_left ha))
      calc
        _ ≤ t₀ ^ (-p) * (t₀ ^ (p + 1) / (p + 1)) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
        _ = t₀ / (p + 1) := by
          rw [← mul_div_assoc, ← Real.rpow_add ht₀, show -p + (p + 1) = 1 by ring, Real.rpow_one]
        _ ≤ (2 / (p + 1)) * d := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right hsmall hp1.le
        _ ≤ C * d := mul_le_mul_of_nonneg_right (le_max_left _ _) hd
    · have hbound (s : ℝ) (hs : s ∈ Ioc a t₀) : s ^ p ≤ B * t₀ ^ p := by
        rcases le_total 0 p with hp0 | hp0
        · exact (Real.rpow_le_rpow (ha.trans hs.1.le) hs.2 hp0).trans
            (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
        · have hhalf : t₀ / 2 ≤ s := by linarith [hs.1]
          calc
            _ ≤ (t₀ / 2) ^ p := Real.rpow_le_rpow_of_nonpos (by positivity) hhalf hp0
            _ = 2 ^ (-p) * t₀ ^ p := by
              rw [Real.div_rpow ht₀.le (by norm_num), Real.rpow_neg (by norm_num), div_eq_inv_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      have hint := (setIntegral_le_mul_length_of_subset_Icc measurableSet_Ioc
        (Ioc_subset_Icc_self (a := a) (b := t₀)) (f := fun s => s ^ p)
        (measurable_id.pow_const _) (fun _ hs => Real.rpow_nonneg (ha.trans hs.1.le) _) hbound
        (by positivity) hd (by linarith)).2
      calc
        _ ≤ t₀ ^ (-p) * ((B * t₀ ^ p) * d) := mul_le_mul_of_nonneg_left hint (by positivity)
        _ = B * (t₀ ^ (-p) * t₀ ^ p) * d := by ring
        _ = B * d := by rw [hscale, mul_one]
        _ ≤ C * d := mul_le_mul_of_nonneg_right (le_max_right _ _) hd
  · rw [Ioc_eq_empty_of_le (le_of_not_gt ht), setIntegral_empty, mul_zero]
    positivity

private theorem chi_mem_Icc_of_support {χ : ℝ → ℝ}
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (u : ℝ) : χ u ∈ Icc (0 : ℝ) 1 := by
  by_cases hu : χ u = 0
  · simp [hu]
  · exact hχ u ((by norm_num : (0 : ℝ) ≤ 1 / 16).trans (hSupp (Function.mem_support.mpr hu)).1)

private theorem chi_lag_mem_window {χ : ℝ → ℝ}
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    {M t s : ℝ} (h : χ (M ^ 2 * (t - s)) ≠ 0) :
    s ∈ Ico (t - 16 / M ^ 2) t := by
  obtain ⟨hlo, hhi⟩ := hSupp (Function.mem_support.mpr h)
  have hlag : 0 < M ^ 2 * (t - s) := (by norm_num : (0 : ℝ) < 1 / 16).trans_le hlo
  have hts := pos_of_mul_pos_right hlag (sq_nonneg M)
  have hM := pos_of_mul_pos_left hlag hts.le
  have hbound : t - s ≤ 16 / M ^ 2 := (le_div_iff₀ hM).2 (by simpa [mul_comm] using hhi)
  exact ⟨by linarith, sub_pos.mp hts⟩

/-- Internal (L8758–8759 with `t₁ = t₀`, and L8830–8831, proofs of `kernel:lem-commutator-integral`
and `kernel:lem-commutator-derivative`): for a cutoff `χ` as in #106,
`∫₀^{t₁} χ_M(t₀ - s) ds ≤ min(t₁, 16 M⁻²)` and `∫₀^{t₁} s χ_M(t₀ - s)² ds ≤ t₁ min(t₁, 16 M⁻²)`
(the integrand is in `[0,1]` and vanishes unless `t₀ - s ∈ [M⁻²/16, 16M⁻²]`); the second is the
square of `‖t^{1/2} χ_M(t₀ - ·)‖_{L²([0,t₁])} ≲ t₁^{1/2} min(t₁^{1/2}, M⁻¹)`. -/
theorem integral_chi_lag_le_min {χ : ℝ → ℝ} (hχm : Measurable χ)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (M t₀ : ℝ) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    IntegrableOn (fun s => χ (M ^ 2 * (t₀ - s))) (Icc 0 t₁) ∧
      (∫ s in Icc 0 t₁, χ (M ^ 2 * (t₀ - s))) ≤ min t₁ (16 / M ^ 2) ∧
      IntegrableOn (fun s => s * χ (M ^ 2 * (t₀ - s)) ^ 2) (Icc 0 t₁) ∧
      (∫ s in Icc 0 t₁, s * χ (M ^ 2 * (t₀ - s)) ^ 2) ≤ t₁ * min t₁ (16 / M ^ 2) := by
  let f (s : ℝ) := χ (M ^ 2 * (t₀ - s))
  let g (s : ℝ) := s * f s ^ 2
  let D := 16 / M ^ 2
  let S := Icc (0 : ℝ) t₁
  let U := S ∩ Icc (t₀ - D) t₀
  have hfm : Measurable f := hχm.comp (by fun_prop)
  have hf (s : ℝ) : f s ∈ Icc (0 : ℝ) 1 := chi_mem_Icc_of_support hχ hSupp _
  have hg0 (s : ℝ) (hs : s ∈ S) : 0 ≤ g s := mul_nonneg hs.1 (sq_nonneg _)
  have hgf (s : ℝ) (hs : s ∈ S) : g s ≤ t₁ * f s := by
    have hsq : f s ^ 2 ≤ f s := by
      simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right (hf s).2 (hf s).1
    exact mul_le_mul hs.2 hsq (sq_nonneg _) ht₁
  have hfirst := setIntegral_le_mul_length_of_subset_Icc measurableSet_Icc
    (subset_refl S) hfm (fun s _ => (hf s).1) (fun s _ => (hf s).2) zero_le_one ht₁
    (by simp)
  have hsecond := setIntegral_le_mul_length_of_subset_Icc (D := D)
    (measurableSet_Icc.inter measurableSet_Icc)
    (show U ⊆ Icc (t₀ - D) t₀ from inter_subset_right) hfm
    (fun s _ => (hf s).1) (fun s _ => (hf s).2) zero_le_one (by dsimp [D]; positivity) (by simp)
  have heq : (∫ s in S, f s) = ∫ s in U, f s := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc inter_subset_left
    intro s hs
    by_contra hne
    exact hs.2 ⟨hs.1, Ico_subset_Icc_self (chi_lag_mem_window hSupp hne)⟩
  have hbound : (∫ s in S, f s) ≤ min t₁ D :=
    le_min (by simpa only [one_mul] using hfirst.2)
      (by rw [heq]; simpa only [one_mul] using hsecond.2)
  have hmul : IntegrableOn (fun s => t₁ * f s) S := hfirst.1.const_mul t₁
  have hgi : IntegrableOn g S :=
    integrableOn_of_nonneg_le measurableSet_Icc (measurable_id.mul (hfm.pow_const _)) hmul hg0 hgf
  refine ⟨hfirst.1, hbound, hgi, ?_⟩
  calc
    _ ≤ ∫ s in S, t₁ * f s := setIntegral_mono_on hgi hmul measurableSet_Icc hgf
    _ = t₁ * (∫ s in S, f s) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound ht₁

private theorem integral_rpow_neg_half_Ico {a b : ℝ} (hab : a ≤ b) :
    IntegrableOn (fun s => (b - s) ^ (-(1 / 2 : ℝ))) (Ico a b) ∧
      (∫ s in Ico a b, (b - s) ^ (-(1 / 2 : ℝ))) = 2 * Real.sqrt (b - a) := by
  have hint : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) volume 0 (b - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ico_of_le hab).1 ?_, ?_⟩
  · simpa only [sub_sub_cancel, sub_zero] using (hint.comp_sub_left b).symm
  · rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_comp_sub_left (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) b,
      sub_self, intervalIntegral.integral_of_le (sub_nonneg.mpr hab),
      integral_rpow_Ioc_zero (sub_nonneg.mpr hab) (by norm_num), Real.sqrt_eq_rpow]
    norm_num [div_eq_mul_inv, mul_comm]

/-- Internal (L8760–8761 and L8832, proofs of `kernel:lem-commutator-integral` and
`kernel:lem-commutator-derivative`): for a cutoff `χ` as in #106 and `M > 0`,
`∫₀^u (u - s)^{-1/2} χ_M(t₀ - s) ds ≤ min(2√u, 8/M)` (bound `χ ≤ 1`, or use that the support has
length `≤ 16M⁻²` and `(u - s)^{-1/2}` is largest near `s = u`), and with the extra weight
`s^{1/2} ≤ √u` the bound `√u min(2√u, 8/M)`; taking `u ≤ t₁` gives L8832. -/
theorem integral_rpow_neg_half_mul_chi_lag_le {χ : ℝ → ℝ} (hχm : Measurable χ)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    {M : ℝ} (hM : 0 < M) (t₀ u : ℝ) :
    IntegrableOn (fun s => (u - s) ^ (-(1 / 2 : ℝ)) * χ (M ^ 2 * (t₀ - s))) (Ico 0 u) ∧
      (∫ s in Ico 0 u, (u - s) ^ (-(1 / 2 : ℝ)) * χ (M ^ 2 * (t₀ - s))) ≤
        min (2 * Real.sqrt u) (8 / M) ∧
      IntegrableOn (fun s => s ^ (1 / 2 : ℝ) * (u - s) ^ (-(1 / 2 : ℝ)) * χ (M ^ 2 * (t₀ - s)))
        (Ico 0 u) ∧
      (∫ s in Ico 0 u, s ^ (1 / 2 : ℝ) * (u - s) ^ (-(1 / 2 : ℝ)) * χ (M ^ 2 * (t₀ - s))) ≤
        Real.sqrt u * min (2 * Real.sqrt u) (8 / M) := by
  by_cases hu : 0 ≤ u
  swap
  · rw [Ico_eq_empty_of_le (le_of_not_ge hu)]
    simp only [integrableOn_empty, setIntegral_empty, true_and]
    have hmin : 0 ≤ min (2 * Real.sqrt u) (8 / M) := le_min (by positivity) (by positivity)
    exact ⟨hmin, mul_nonneg (Real.sqrt_nonneg _) hmin⟩
  let S := Ico (0 : ℝ) u
  let c (s : ℝ) := χ (M ^ 2 * (t₀ - s))
  let k (b s : ℝ) := (b - s) ^ (-(1 / 2 : ℝ))
  let f (s : ℝ) := k u s * c s
  let g (s : ℝ) := s ^ (1 / 2 : ℝ) * k u s * c s
  have hc (s : ℝ) : c s ∈ Icc (0 : ℝ) 1 := chi_mem_Icc_of_support hχ hSupp _
  have hcm : Measurable c := hχm.comp (by fun_prop)
  have hfm : Measurable f := (by fun_prop : Measurable (k u)).mul hcm
  have hgm : Measurable g :=
    ((measurable_id.pow_const (1 / 2 : ℝ)).mul (by fun_prop : Measurable (k u))).mul hcm
  have hk0 (b s : ℝ) (hs : s < b) : 0 ≤ k b s := Real.rpow_nonneg (sub_nonneg.mpr hs.le) _
  have hf0 (s : ℝ) (hs : s < u) : 0 ≤ f s := mul_nonneg (hk0 u s hs) (hc s).1
  have hfk (s : ℝ) (hs : s < u) : f s ≤ k u s := mul_le_of_le_one_right (hk0 u s hs) (hc s).2
  have hkernel := integral_rpow_neg_half_Ico hu
  have hfi : IntegrableOn f S := integrableOn_of_nonneg_le measurableSet_Ico hfm hkernel.1
    (fun s hs => hf0 s hs.2) (fun s hs => hfk s hs.2)
  have hfirst : (∫ s in S, f s) ≤ 2 * Real.sqrt u := by
    calc
      _ ≤ ∫ s in S, k u s :=
        setIntegral_mono_on hfi hkernel.1 measurableSet_Ico (fun s hs => hfk s hs.2)
      _ = _ := by simpa only [sub_zero] using hkernel.2
  let D := 16 / M ^ 2
  let a := max 0 (t₀ - D)
  let b := min u t₀
  have hwin (s : ℝ) (hs : s ∈ S) (hne : c s ≠ 0) : s ∈ Ico a b := by
    have hband := chi_lag_mem_window hSupp hne
    exact ⟨max_le hs.1 hband.1, lt_min hs.2 hband.2⟩
  have hsub : Ico a b ⊆ S :=
    fun _ hs => ⟨(le_max_left _ _).trans hs.1, hs.2.trans_le (min_le_left _ _)⟩
  have heq : (∫ s in S, f s) = ∫ s in Ico a b, f s := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ico hsub
    intro s hs
    have hz : c s = 0 := by
      by_contra hne
      exact hs.2 (hwin s hs.1 hne)
    simp [f, hz]
  have hsecond : (∫ s in S, f s) ≤ 8 / M := by
    rw [heq]
    by_cases hab : a ≤ b
    · have hlen : b - a ≤ D := by linarith [min_le_right u t₀, le_max_right 0 (t₀ - D)]
      have hkb := integral_rpow_neg_half_Ico hab
      calc
        _ ≤ ∫ s in Ico a b, k b s := setIntegral_mono_on (hfi.mono_set hsub) hkb.1
          measurableSet_Ico (fun s hs => (hfk s (hsub hs).2).trans
            (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hs.2)
              (sub_le_sub_right (min_le_left u t₀) s) (by norm_num)))
        _ = 2 * Real.sqrt (b - a) := hkb.2
        _ ≤ 2 * Real.sqrt D := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlen) (by norm_num)
        _ = _ := by
          dsimp [D]
          rw [Real.sqrt_div (by norm_num), Real.sqrt_sq hM.le,
            ← show (4 : ℝ) ^ 2 = 16 by norm_num, Real.sqrt_sq (by norm_num)]
          ring
    · rw [Ico_eq_empty_of_le (le_of_not_ge hab), setIntegral_empty]
      positivity
  have hbound := le_min hfirst hsecond
  have hgf (s : ℝ) (hs : s ∈ S) : g s ≤ Real.sqrt u * f s := by
    have hsqrt : s ^ (1 / 2 : ℝ) ≤ Real.sqrt u := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt hs.2.le
    exact (mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_right hsqrt (hf0 s hs.2))
  have hgi : IntegrableOn g S := integrableOn_of_nonneg_le measurableSet_Ico hgm
    (hfi.const_mul _) (fun s hs =>
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.1 _) (hk0 u s hs.2)) (hc s).1) hgf
  refine ⟨hfi, hbound, hgi, ?_⟩
  calc
    _ ≤ ∫ s in S, Real.sqrt u * f s :=
      setIntegral_mono_on hgi (hfi.const_mul _) measurableSet_Ico hgf
    _ = Real.sqrt u * (∫ s in S, f s) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg _)

/-- Internal (L8834–8836, proof of `kernel:lem-commutator-derivative`, "combining"): for
`t₁, M > 0` and `0 ≤ w ≤ 1`,
`t₁^{-1/2} (min(t₁, M⁻²) + t₁^{1/2} min(t₁^{1/2}, M⁻¹)) ≤ 2 t₁^{w/2} M^{-(1-w)}`: the bracket
over `t₁^{1/2}` is `≤ 2 min(t₁^{1/2}, M⁻¹)`, then `min_le_rpow_mul_rpow_one_sub`. -/
theorem rpow_neg_half_mul_min_add_le {t₁ M w : ℝ} (ht₁ : 0 < t₁) (hM : 0 < M) (hw : 0 ≤ w)
    (hw' : w ≤ 1) :
    t₁ ^ (-(1 / 2 : ℝ)) * (min t₁ (M ^ 2)⁻¹ + t₁ ^ (1 / 2 : ℝ) * min (t₁ ^ (1 / 2 : ℝ)) M⁻¹) ≤
      2 * t₁ ^ (w / 2) * M ^ (-(1 - w)) := by
  let x := t₁ ^ (1 / 2 : ℝ)
  let y := M⁻¹
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 < y := inv_pos.mpr hM
  have hxx : x ^ 2 = t₁ := by
    rw [show x = Real.sqrt t₁ from (Real.sqrt_eq_rpow _).symm, Real.sq_sqrt ht₁.le]
  have hyy : y ^ 2 = (M ^ 2)⁻¹ := inv_pow M 2
  have hmin : min t₁ (M ^ 2)⁻¹ ≤ x * min x y := by
    rw [← hxx, ← hyy]
    rcases le_total x y with h | h
    · rw [min_eq_left h, min_eq_left (pow_le_pow_left₀ hx.le h 2), sq]
    · rw [min_eq_right h, min_eq_right (pow_le_pow_left₀ hy.le h 2), sq]
      exact mul_le_mul_of_nonneg_right h hy.le
  rw [Real.rpow_neg ht₁.le]
  change x⁻¹ * (min t₁ (M ^ 2)⁻¹ + x * min x y) ≤ _
  calc
    _ ≤ x⁻¹ * (x * min x y + x * min x y) :=
      mul_le_mul_of_nonneg_left (add_le_add hmin le_rfl) (by positivity)
    _ = 2 * min x y := by field_simp; ring
    _ ≤ 2 * (x ^ w * y ^ (1 - w)) :=
      mul_le_mul_of_nonneg_left (min_le_rpow_mul_rpow_one_sub hx.le hy.le hw hw') (by norm_num)
    _ = _ := by
      dsimp only [x, y]
      rw [← Real.rpow_mul ht₁.le, ← Real.rpow_neg_eq_inv_rpow,
        show 1 / 2 * w = w / 2 by ring, mul_assoc]

section BlockC

open scoped ENNReal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (L4301, time shift for the monotonicity of `‖F_B(s)‖_∞`; private in the target file,
re-proved from `IsYMFlowOn.mono` / `IsYMFlowOn.comp_const_add`,
`Stochastic/ShiftedLinearField.lean:62–80`, which LocalTheory does not import): a flow on
`(0, t]` restricted to `[s, t]` and shifted by `s` is a flow on `[0, t − s]`. Needs `0 < s`
(with `s = 0` the slab `[0, t]` contains the uncontrolled time `0`). -/
private theorem isYMFlowOn_shift_Icc_of_Ioc (S : YMHSetting n 𝔤 V) {s t : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 t) B) (hs : 0 < s) (hst : s < t) :
    IsYMFlowOn S (Icc 0 (t - s)) (fun τ => B (s + τ)) := by
  have hsub : Icc s t ⊆ Ioc 0 t := (Icc_subset_Ioc_iff hst.le).2 ⟨hs, le_rfl⟩
  refine ⟨hB.1.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffOn
    (fun _ hz => ⟨hsub ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩), ?_⟩
  intro τ hτ x
  rw [interior_Icc] at hτ
  have hτ' : s + τ ∈ interior (Ioc 0 t) := by
    rw [interior_Ioc]
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  simpa only [Function.comp_def, one_smul] using
    (hB.2 (s + τ) hτ' x).scomp τ ((hasDerivAt_id τ).const_add s)

/-- Internal (L4299–4304, `remark:curvature-pointwise-in-time-bound-Fnorm`, first inequality):
for a Yang–Mills flow on `(0, t] × 𝕋²`, `‖F_B(t)‖_{L^∞} ≤ t⁻¹ ∫_0^t ‖F_B(s)‖_{L^∞} ds`.
`s ↦ ‖F_B(s)‖_∞` is non-increasing on `(0, t]`: for `0 < s < t`, apply
`IsYMFlowOn.norm_sq_curvature_le` (`YMFlow/ContinuationBounds.lean:167`) with `b = t − s` to
`τ ↦ B (s + τ)`, a flow on `Icc 0 (t − s)` by the private `isYMFlowOn_shift_Icc_of_Ioc` above
(re-proved in the target file from `Stochastic/ShiftedLinearField.lean:62–80`, which is not
imported). For `M`: if `X := ⨆ x, ofReal ‖F_{B,01}(s, x)‖ = ⊤` the bound at time `s` is trivial;
otherwise take `M := X.toReal ^ 2` (no continuity needed). `twoFormNorm_curvature_eq_norm`
(`SmoothData/EnergyIdentity.lean:157`) converts to the two-form norm. Then
`ofReal t * sup_x |F_B(t)| = ∫⁻ in Ioc 0 t, sup_x |F_B(t)| ≤ ∫⁻ in Icc 0 t, sup_x |F_B(s)|`
(`setLIntegral_const`, `Real.volume_Ioc`, `setLIntegral_mono'`, `lintegral_mono_set`; no
measurability needed), and divide by `t > 0` in `ℝ≥0∞`. -/
theorem iSup_twoFormNorm_curvature_le_inv_mul_twoFormL1LinfNorm (S : YMHSetting n 𝔤 V)
    {t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (ht : 0 < t) (hB : IsYMFlowOn S (Ioc 0 t) B) :
    ⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (curvature S (B t) x)) ≤
      ENNReal.ofReal t⁻¹ * twoFormL1LinfNorm (fun s => curvature S (B s)) 0 t := by
  let curvatureSup (r : ℝ) := ⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (curvature S (B r) x))
  have hmono : ∀ s ∈ Ioc (0 : ℝ) t, curvatureSup t ≤ curvatureSup s := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with hst | rfl
    · by_cases hX : curvatureSup s = ⊤
      · rw [hX]
        exact le_top
      have h0 (x : Torus2) : ‖curvature S (B s) x 0 1‖ ^ 2 ≤ (curvatureSup s).toReal ^ 2 := by
        apply (sq_le_sq₀ (norm_nonneg _) ENNReal.toReal_nonneg).2
        apply (ENNReal.ofReal_le_iff_le_toReal hX).1
        rw [← twoFormNorm_curvature_eq_norm S (B s) x]
        exact le_iSup (fun y : Torus2 => ENNReal.ofReal (twoFormNorm (curvature S (B s) y))) x
      have hsq := IsYMFlowOn.norm_sq_curvature_le S (sub_pos.mpr hst)
        (isYMFlowOn_shift_Icc_of_Ioc S hB hs.1 hst)
        (by simpa only [add_zero] using h0) (t - s) ⟨(sub_pos.mpr hst).le, le_rfl⟩
      refine iSup_le fun x => ?_
      rw [twoFormNorm_curvature_eq_norm]
      apply (ENNReal.ofReal_le_iff_le_toReal hX).2
      apply (sq_le_sq₀ (norm_nonneg _) ENNReal.toReal_nonneg).1
      simpa only [add_sub_cancel] using hsq x
    · exact le_rfl
  change curvatureSup t ≤ ENNReal.ofReal t⁻¹ * (∫⁻ s in Icc (0 : ℝ) t, curvatureSup s)
  rw [ENNReal.ofReal_inv_of_pos ht, ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr ht).ne')
      (Or.inl ENNReal.ofReal_ne_top)]
  calc
    curvatureSup t * ENNReal.ofReal t = ∫⁻ _ in Ioc (0 : ℝ) t, curvatureSup t := by
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
    _ ≤ ∫⁻ s in Ioc (0 : ℝ) t, curvatureSup s := setLIntegral_mono' measurableSet_Ioc hmono
    _ ≤ ∫⁻ s in Icc (0 : ℝ) t, curvatureSup s := lintegral_mono_set Ioc_subset_Icc_self

/-- Internal (L8414–8421, `lemma:curvature-pointwise-in-time-bound`, the case `k = 0`, whose
right side is `𝓕_{T,0}(F) (1 + 𝓕_{T,0})^0 t^{−1}`; L8421 with constant `1`): for a Yang–Mills
flow on `(0, T] × 𝕋²` and `t ∈ (0, T]`, `‖F_B(t)‖_{L^∞} ≤ t⁻¹ 𝓕_{T,0}(F_B)`. From
`iSup_twoFormNorm_curvature_le_inv_mul_twoFormL1LinfNorm` (with `hB.mono`), then
`twoFormL1LinfNorm_mono` and `twoFormL1LinfNorm_le_curvNorm` (companion,
`Heat/CurvatureNormTransfer.lean`). The proof restricts the two conjuncts of `hB` directly. -/
theorem iSup_twoFormNorm_curvature_le_inv_mul_curvNorm (S : YMHSetting n 𝔤 V) {T t : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B) (ht : t ∈ Ioc (0 : ℝ) T) :
    ⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (curvature S (B t) x)) ≤
      ENNReal.ofReal t⁻¹ * curvNorm S B (fun s => curvature S (B s)) 0 T 0 := by
  have hsub : Ioc (0 : ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  have hBt : IsYMFlowOn S (Ioc 0 t) B :=
    ⟨hB.1.mono (fun _ hz => ⟨hsub hz.1, hz.2⟩), fun r hr x => hB.2 r (interior_mono hsub hr) x⟩
  refine (iSup_twoFormNorm_curvature_le_inv_mul_twoFormL1LinfNorm S ht.1 hBt).trans ?_
  exact mul_le_mul_right ((twoFormL1LinfNorm_mono le_rfl ht.2).trans
    (twoFormL1LinfNorm_le_curvNorm S B _ 0 T 0)) _

/-- Internal (L8366–8370, `local:eq-lossfactor`): `Λ_T(F) ≥ 1` for `C₀ ≥ 0`, since
`Gr_T(C₀ F) ≥ 1` (`one_le_gronwallFactor`, companion) and `(1 + 𝓕 + …)^{100} ≥ 1`
(`one_le_pow₀ le_self_add`, after `add_assoc`). For `C₀ < 0` it can fail: for a positive finite
curvature integral and a finite second factor, a sufficiently negative `C₀` makes `exp` small
enough. -/
theorem one_le_lossFactor (S : YMHSetting n 𝔤 V) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (ϰ T : ℝ)
    (B : ℝ → Torus2 → OneFormVal 𝔤) :
    1 ≤ lossFactor S C₀ ϰ T B := by
  rw [lossFactor, add_assoc]
  exact one_le_mul (one_le_gronwallFactor hC₀ _ _ _) (one_le_pow₀ le_self_add)

/-- Internal, TeX L1796–1801, L9184–9190 and L10668–10669. Transfer the
curvature smallness condition to the finite Assumption B loss by cancelling
the positive horizon power in `ℝ≥0∞`. -/
theorem lossFactor_le_rpow_neg_of_smallness (S : YMHSetting n 𝔤 V)
    {C₀ ϰ T δ : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hT : 0 < T)
    (hsmall : ENNReal.ofReal (T ^ δ) * lossFactor S C₀ ϰ T B ≤ 1) :
    lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-δ)) ∧
      lossFactor S C₀ ϰ T B < ⊤ := by
  have hp := Real.rpow_pos_of_pos hT δ
  have h := (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hp).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr ((mul_comm _ _).le.trans hsmall)
  rw [one_div, ← ENNReal.ofReal_inv_of_pos hp, ← Real.rpow_neg hT.le] at h
  exact ⟨h, h.trans_lt ENNReal.ofReal_lt_top⟩

/-- Internal (L8366–8370 with ruling 19, "one `C₀` … under one `∀ᶠ C₀ in atTop`"): `Λ_T(F)` is
monotone in `C₀`, for every real `C₀` (`gronwallFactor_mono_const`, companion, times the fixed
second factor, `mul_le_mul_right'`). So a bound for one `C₀` holds for all larger `C₀`.
The pinned Mathlib uses `mul_le_mul_left` for multiplication by the fixed right factor. -/
theorem lossFactor_mono_const (S : YMHSetting n 𝔤 V) (ϰ T : ℝ)
    (B : ℝ → Torus2 → OneFormVal 𝔤) :
    Monotone fun C₀ : ℝ => lossFactor S C₀ ϰ T B := by
  intro C₀ C₁ hC
  unfold lossFactor
  exact mul_le_mul_left (gronwallFactor_mono_const hC _ _ _) _

/-- Internal (L8366–8370): `Λ_T(F)` is monotone in `T`, for `C₀ ≥ 0` and `w = 2κ ≤ 1`
(`roughDataWeightOf`). For `T < 0` every integral is over `∅`, so `Λ_T = exp 0 · 1^{100} = 1
≤ Λ_{T'}` (`one_le_lossFactor`). For `0 ≤ T ≤ T'`: `gronwallFactor_mono_interval` (needs
`C₀ ≥ 0`), `curvNorm_mono_interval` (companion; `s₀ = 0` fixed, so the weights do not move), and
`T^{(1−w)/2} ≤ T'^{(1−w)/2}` (`Real.rpow_le_rpow`, exponent `≥ 0` by `w ≤ 1`); then `gcongr`.
Both hypotheses are needed: for `C₀ < 0` the Grönwall factor decreases in `T`, and for `w > 1`
the factor `T^{(1−w)/2}` decreases while the weighted `𝓕_{T,1}` may stay constant. -/
theorem lossFactor_mono_time (S : YMHSetting n 𝔤 V) {C₀ ϰ : ℝ} (hC₀ : 0 ≤ C₀)
    (hϰ : roughDataWeightOf ϰ ≤ 1) (B : ℝ → Torus2 → OneFormVal 𝔤) :
    Monotone fun T : ℝ => lossFactor S C₀ ϰ T B := by
  intro T T' hTT'
  change lossFactor S C₀ ϰ T B ≤ lossFactor S C₀ ϰ T' B
  rcases lt_or_ge T 0 with hT | hT
  · have hzero : lossFactor S C₀ ϰ T B = 1 := by
      simp [lossFactor, gronwallFactor, twoFormL1LinfNorm, ennrealExpMul, curvNorm,
        Icc_eq_empty (not_le.mpr hT)]
    rw [hzero]
    exact one_le_lossFactor S hC₀ ϰ T' B
  · have hpow := Real.rpow_le_rpow hT hTT' (by linarith : 0 ≤ (1 - roughDataWeightOf ϰ) / 2)
    unfold lossFactor
    gcongr
    · exact gronwallFactor_mono_interval hC₀ _ le_rfl hTT'
    · exact curvNorm_mono_interval S B _ le_rfl hTT' 100
    · exact curvNorm_mono_interval S B _ le_rfl hTT' 1

end BlockC

open scoped ENNReal

section SchauderMajorants

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Internal (L8549–8553 and L8585–8592): spatial Hölder pairing of an operator row dominated by
a Gaussian at scale `N⁻¹` with an `L^r` input, `∫ ‖row y (f y)‖ ≲ A N^{−2+2/r} ‖f‖_{L^r}`.

Route: apply Hölder's inequality and `integral_exp_neg_mul_dist_sq_rpow_le` at the finite
conjugate exponent. At `r = ∞` (where `2 / r.toReal = 0`) use the `L¹` norm of the Gaussian,
and at `r = 1` its supremum. -/
theorem schauderGaussianRowPairing {c : ℝ} (hc : 0 < c) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N A : ℝ} (_hN : 0 < N) (_hA : 0 ≤ A) (x : Torus2)
        (row : Torus2 → E →L[ℝ] E) (f : Torus2 → E),
        AEStronglyMeasurable row volume → eLpNorm f r volume < ⊤ →
        (∀ y, ‖row y‖ ≤ A * Real.exp (-(c * N ^ 2 * dist x y ^ 2))) →
        Integrable (fun y => row y (f y)) volume ∧
        ENNReal.ofReal (∫ y, ‖row y (f y)‖) ≤
          ENNReal.ofReal (C * A * N ^ (-2 + 2 / r.toReal)) * eLpNorm f r volume := by
  let q : ℝ≥0∞ := (1 - r⁻¹)⁻¹
  let : ENNReal.HolderConjugate r q := ENNReal.HolderConjugate.inv_one_sub_inv' hr
  let gaussian (N : ℝ) (x y : Torus2) := Real.exp (-(c * N ^ 2 * dist x y ^ 2))
  have hpos (N : ℝ) (x y : Torus2) : 0 < gaussian N x y := Real.exp_pos _
  have hmeas (N : ℝ) (x : Torus2) : AEStronglyMeasurable (gaussian N x) volume := by
    apply Continuous.aestronglyMeasurable
    dsimp only [gaussian]
    fun_prop
  obtain ⟨C, hC, hGaussian⟩ : ∃ C : ℝ, 0 < C ∧ ∀ {N : ℝ}, 0 < N → ∀ x,
      eLpNorm (gaussian N x) q volume ≤
        ENNReal.ofReal (C * N ^ (-2 + 2 / r.toReal)) := by
    by_cases hq : q = ⊤
    · have hr₁ : r = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one q r).mp hq
      refine ⟨1, zero_lt_one, ?_⟩
      intro N _ x
      simp only [hq, hr₁, ENNReal.toReal_one, div_one, neg_add_cancel, Real.rpow_zero,
        mul_one, ENNReal.ofReal_one, eLpNorm_exponent_top (hmeas N x)]
      refine eLpNormEssSup_le_of_ae_enorm_bound (ae_of_all _ fun y => ?_)
      rw [← ofReal_norm, Real.norm_of_nonneg (hpos N x y).le, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    · have hq₀ : q ≠ 0 := ENNReal.HolderConjugate.ne_zero q r
      have hqReal : 0 < q.toReal := ENNReal.toReal_pos hq₀ hq
      have hsum := congrArg ENNReal.toReal (ENNReal.HolderConjugate.inv_add_inv_eq_one r q)
      rw [ENNReal.toReal_add
        (ENNReal.inv_ne_top.mpr (ENNReal.HolderConjugate.ne_zero r q))
        (ENNReal.inv_ne_top.mpr hq₀), ENNReal.toReal_inv, ENNReal.toReal_inv,
        ENNReal.toReal_one] at hsum
      have hexp : -(2 / q.toReal) = -2 + 2 / r.toReal := by
        simp only [div_eq_mul_inv]
        linarith
      refine ⟨(2 * Real.pi / (q.toReal * c)) ^ (1 / q.toReal), by positivity, ?_⟩
      intro N hN x
      obtain ⟨hi, _, hGaussian⟩ := integral_exp_neg_mul_dist_sq_rpow_le hc hqReal hN x
      have hlin : (∫⁻ y, ‖gaussian N x y‖ₑ ^ q.toReal) =
          ENNReal.ofReal (∫ y, gaussian N x y ^ q.toReal) := by
        rw [ofReal_integral_eq_lintegral_ofReal hi
          (ae_of_all _ fun y => Real.rpow_nonneg (hpos N x y).le _)]
        refine lintegral_congr fun y => ?_
        rw [← ofReal_norm, Real.norm_of_nonneg (hpos N x y).le,
          ENNReal.ofReal_rpow_of_nonneg (hpos N x y).le hqReal.le]
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq₀ hq (hmeas N x), hlin,
        ENNReal.ofReal_rpow_of_nonneg (x := ∫ y, gaussian N x y ^ q.toReal)
          (integral_nonneg fun y => Real.rpow_nonneg (hpos N x y).le _)
          (one_div_nonneg.mpr hqReal.le), ← hexp]
      exact ENNReal.ofReal_le_ofReal hGaussian
  refine ⟨C, hC, ?_⟩
  intro N A _hN _hA x row f hrow hf hdom
  have hrowNorm : eLpNorm row q volume ≤ ENNReal.ofReal A * eLpNorm (gaussian N x) q volume :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul hrow (ae_of_all _ fun y => by
      simpa only [Real.norm_of_nonneg (hpos N x y).le] using hdom y) q
  have hpair := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := q) (q := r) (r := 1)
    (fun (L : E →L[ℝ] E) v => L v) 1 (continuous_fst.clm_apply continuous_snd)
    hrow (aestronglyMeasurable_of_eLpNorm_ne_top hf.ne)
    (ae_of_all _ fun y => by simpa only [NNReal.coe_one, one_mul] using (row y).le_opNorm (f y))
  have hbound : eLpNorm (fun y => row y (f y)) 1 volume ≤
      ENNReal.ofReal (C * A * N ^ (-2 + 2 / r.toReal)) * eLpNorm f r volume := by
    calc
      _ ≤ eLpNorm row q volume * eLpNorm f r volume := by simpa only [ENNReal.coe_one, one_mul]
        using hpair
      _ ≤ (ENNReal.ofReal A * ENNReal.ofReal (C * N ^ (-2 + 2 / r.toReal))) *
          eLpNorm f r volume := by
        apply mul_le_mul' (hrowNorm.trans ?_) le_rfl
        gcongr
        exact hGaussian _hN x
      _ = _ := by rw [← ENNReal.ofReal_mul _hA, mul_left_comm A C, ← mul_assoc C]
  have hi : Integrable (fun y => row y (f y)) volume :=
    memLp_one_iff_integrable.mp (hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf))
  refine ⟨hi, ?_⟩
  rw [ofReal_integral_norm_eq_lintegral_enorm hi,
    ← eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable]
  exact hbound

/-- Internal (L8561–8568 and L8585–8611): the lag-window moment of the Hölder increment of the
primitive. The increment gives the factor `min(s, t − s)^γ`.

Route: below `N⁻²` integrate `s^{γ − 1 − m/2}`, which needs `γ > m/2`. Above `N⁻²` use
`t − s ≤ 16 N⁻²` and the window length `16 N⁻²`. -/
theorem schauderHolderLagMoment {m γ : ℝ} (hm : 0 ≤ m) (hγ : m / 2 < γ) (hγ' : γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N t : ℝ}, 0 < N →
      let weight := fun s : ℝ =>
        (min s (t - s)) ^ γ * (min s (N ^ 2)⁻¹) ^ (-(m + 2) / 2)
      IntegrableOn weight (Ioi 0 ∩ Icc (t - 16 / N ^ 2) (t - 1 / (16 * N ^ 2))) ∧
      (∫ s in Ioi 0 ∩ Icc (t - 16 / N ^ 2) (t - 1 / (16 * N ^ 2)), weight s) ≤
        C * N ^ (m - 2 * γ) := by
  let m' := m + 2 - 2 * γ
  have hγ₀ : 0 ≤ γ := by linarith
  obtain ⟨C, hC, hmin⟩ :=
    exists_integral_lagWindow_min_rpow_le (m := m') (by dsimp [m']; linarith)
  refine ⟨16 * C, by positivity, ?_⟩
  intro N t hN
  let d := (N ^ 2)⁻¹
  let S := Ioi 0 ∩ Icc (t - 16 / N ^ 2) (t - 1 / (16 * N ^ 2))
  let weight (s : ℝ) := (min s (t - s)) ^ γ * (min s d) ^ (-(m + 2) / 2)
  let majorant (s : ℝ) := 16 ^ γ * (min s d) ^ (-(m' / 2))
  change IntegrableOn weight S ∧ (∫ s in S, weight s) ≤ (16 * C) * N ^ (m - 2 * γ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hS : MeasurableSet S := measurableSet_Ioi.inter measurableSet_Icc
  obtain ⟨hminInt, hminBound⟩ := hmin N t hN
  have hmajorant : IntegrableOn majorant S := hminInt.const_mul _
  have hnonneg (s : ℝ) (hs : s ∈ S) : 0 ≤ min s (t - s) := by
    have hs₁ : s ≤ t - 1 / (16 * N ^ 2) := hs.2.2
    exact le_min (le_of_lt hs.1) (by linarith [show 0 ≤ 1 / (16 * N ^ 2) by positivity])
  have hdom (s : ℝ) (hs : s ∈ S) : weight s ≤ majorant s := by
    have hs₀ : 0 < s := hs.1
    have hs₁ : t - 16 / N ^ 2 ≤ s := hs.2.1
    have hcap : min s (t - s) ≤ 16 * min s d := by
      rw [mul_min_of_nonneg _ _ (by norm_num : 0 ≤ (16 : ℝ))]
      exact le_min ((min_le_left _ _).trans (by linarith))
        ((min_le_right _ _).trans (by dsimp [d]; rw [← div_eq_mul_inv]; linarith))
    calc
      weight s ≤ (16 * min s d) ^ γ * (min s d) ^ (-(m + 2) / 2) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hnonneg s hs) hcap hγ₀) (by positivity)
      _ = majorant s := by
        dsimp only [majorant]
        rw [Real.mul_rpow (by norm_num : 0 ≤ (16 : ℝ)) (le_min hs₀.le hd.le), mul_assoc,
          ← Real.rpow_add (lt_min hs₀ hd)]
        congr 2
        dsimp [m']
        ring
  have hi : IntegrableOn weight S := integrableOn_of_nonneg_le hS (by dsimp [weight]; fun_prop)
    hmajorant (fun s hs => mul_nonneg (Real.rpow_nonneg (hnonneg s hs) _)
      (Real.rpow_nonneg (le_min (le_of_lt hs.1) hd.le) _)) hdom
  have h16 : (16 : ℝ) ^ γ ≤ 16 := by
    calc
      _ ≤ (16 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ'.le
      _ = _ := Real.rpow_one _
  refine ⟨hi, (setIntegral_mono_on hi hmajorant hS hdom).trans ?_⟩
  calc
    (∫ s in S, majorant s) = 16 ^ γ * (∫ s in S, (min s d) ^ (-(m' / 2))) :=
      integral_const_mul _ _
    _ ≤ 16 ^ γ * (C * N ^ (m' - 2)) := mul_le_mul_of_nonneg_left hminBound (by positivity)
    _ ≤ 16 * (C * N ^ (m' - 2)) := mul_le_mul_of_nonneg_right h16 (by positivity)
    _ = _ := by rw [← mul_assoc, show m' - 2 = m - 2 * γ by dsimp [m']; ring]

end SchauderMajorants

end YangMillsGlobal
