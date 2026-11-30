/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Renorm.MollifierClass

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Provider for the frozen anchor `mollifierClass_nonempty_v1`

Repeated interval averaging of a compressed smooth transition gives the explicit
derivative bounds through order 20 (source L1679–1685; R-027 Q2).

This module is quarantined while the anchor is `DRAFT_SORRY`.
-/

public section

open MeasureTheory Set

namespace YangMillsGlobal.Proofs

private noncomputable def cutoffAverage (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  40 * ∫ y in (x - 1 / 40)..x, f y

private theorem hasDerivAt_cutoffAverage {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (cutoffAverage f) (40 * (f x - f (x - 1 / 40))) x := by
  let F : ℝ → ℝ := fun z => ∫ y in (0 : ℝ)..z, f y
  have hF (z : ℝ) : HasDerivAt F (f z) z :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hshift := (hF (x - 1 / 40)).comp x ((hasDerivAt_id x).sub_const (1 / 40))
  have h : HasDerivAt (fun z => 40 * (F z - F (z - 1 / 40)))
      (40 * (f x - f (x - 1 / 40))) x := by
    simpa only [id_eq, mul_one, Function.comp_def, Pi.sub_apply] using
      ((hF x).sub hshift).const_mul 40
  convert h using 1
  funext z
  rw [cutoffAverage, show F z - F (z - 1 / 40) = ∫ y in (z - 1 / 40)..z, f y from
    intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]

private theorem contDiff_cutoffAverage {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (cutoffAverage f) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (hasDerivAt_cutoffAverage hf.continuous x).differentiableAt, ?_⟩
  rw [show deriv (cutoffAverage f) = fun x => 40 * (f x - f (x - 1 / 40)) from
    funext fun x => (hasDerivAt_cutoffAverage hf.continuous x).deriv]
  exact contDiff_const.mul (hf.sub (hf.comp (contDiff_id.sub contDiff_const)))

private theorem cutoffAverage_mem_Icc {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ x, f x ∈ Icc (0 : ℝ) 1) (x : ℝ) : cutoffAverage f x ∈ Icc (0 : ℝ) 1 := by
  have hab : x - 1 / 40 ≤ x := by linarith
  refine ⟨mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg_of_forall hab
    fun y => (h y).1), ?_⟩
  have hle := intervalIntegral.integral_mono (μ := volume) hab (hf.intervalIntegrable _ _)
    ((continuous_const (y := (1 : ℝ))).intervalIntegrable _ _) (fun y => (h y).2)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
  dsimp [cutoffAverage]
  linarith

private theorem cutoffAverage_eq_of_eqOn {f : ℝ → ℝ} {x c : ℝ}
    (h : EqOn f (fun _ => c) (Icc (x - 1 / 40) x)) : cutoffAverage f x = c := by
  have hab : x - 1 / 40 ≤ x := by linarith
  unfold cutoffAverage
  rw [intervalIntegral.integral_congr (by rwa [uIcc_of_le hab]),
    intervalIntegral.integral_const, smul_eq_mul]
  ring

private theorem monotone_cutoffAverage {f : ℝ → ℝ} (hf : Continuous f) (hm : Monotone f) :
    Monotone (cutoffAverage f) := by
  refine monotone_of_deriv_nonneg (fun x => (hasDerivAt_cutoffAverage hf x).differentiableAt)
    fun x => ?_
  rw [(hasDerivAt_cutoffAverage hf x).deriv]
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr (hm (by linarith)))

private theorem iteratedDeriv_cutoffAverage {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : ℕ) (x : ℝ) :
    iteratedDeriv (k + 1) (cutoffAverage f) x =
      40 * (iteratedDeriv k f x - iteratedDeriv k f (x - 1 / 40)) := by
  have hderiv : deriv (cutoffAverage f) = fun x => 40 * (f x - f (x - 1 / 40)) :=
    funext fun x => (hasDerivAt_cutoffAverage hf.continuous x).deriv
  have hfk : ContDiff ℝ k f := hf.of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
  have hshift : ContDiff ℝ k (fun z => f (z - 1 / 40)) :=
    hfk.comp (contDiff_id.sub contDiff_const)
  rw [iteratedDeriv_succ', hderiv]
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub hfk.contDiffAt hshift.contDiffAt,
    iteratedDeriv_comp_sub_const]

private noncomputable def averagedCutoff : ℕ → ℝ → ℝ
  | 0 => fun x => Real.smoothTransition (2 * (x - 1))
  | n + 1 => cutoffAverage (averagedCutoff n)

private theorem contDiff_averagedCutoff (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (averagedCutoff n) := by
  induction n with
  | zero =>
    exact Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  | succ n ih => exact contDiff_cutoffAverage ih

private theorem averagedCutoff_mem_Icc (n : ℕ) (x : ℝ) : averagedCutoff n x ∈ Icc (0 : ℝ) 1 := by
  induction n generalizing x with
  | zero => exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  | succ n ih => exact cutoffAverage_mem_Icc (contDiff_averagedCutoff n).continuous ih x

private theorem monotone_averagedCutoff (n : ℕ) : Monotone (averagedCutoff n) := by
  induction n with
  | zero =>
    intro x y hxy
    exact Real.smoothTransition.monotone (by linarith)
  | succ n ih => exact monotone_cutoffAverage (contDiff_averagedCutoff n).continuous ih

private theorem averagedCutoff_eq_zero (n : ℕ) {x : ℝ} (hx : x ≤ 1) : averagedCutoff n x = 0 := by
  induction n generalizing x with
  | zero => exact Real.smoothTransition.zero_of_nonpos (by linarith)
  | succ n ih =>
    apply cutoffAverage_eq_of_eqOn
    intro y hy
    exact ih (hy.2.trans hx)

private theorem averagedCutoff_eq_one (n : ℕ) {x : ℝ} (hx : 3 / 2 + (n : ℝ) / 40 ≤ x) :
    averagedCutoff n x = 1 := by
  induction n generalizing x with
  | zero => exact Real.smoothTransition.one_of_one_le (by push_cast at hx; linarith)
  | succ n ih =>
    apply cutoffAverage_eq_of_eqOn
    intro y hy
    apply ih
    push_cast at hx
    linarith [hy.1]

private theorem abs_iteratedDeriv_averagedCutoff_le (k n : ℕ) (hkn : k ≤ n) (x : ℝ) :
    |iteratedDeriv k (averagedCutoff n) x| ≤ (80 : ℝ) ^ k := by
  induction k generalizing n x with
  | zero =>
    rw [iteratedDeriv_zero, pow_zero, abs_of_nonneg (averagedCutoff_mem_Icc n x).1]
    exact (averagedCutoff_mem_Icc n x).2
  | succ k ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hkn' : k ≤ n := Nat.le_of_succ_le_succ hkn
    change |iteratedDeriv (k + 1) (cutoffAverage (averagedCutoff n)) x| ≤ 80 ^ (k + 1)
    rw [iteratedDeriv_cutoffAverage (contDiff_averagedCutoff n), abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 40), pow_succ]
    calc
      _ ≤ 40 * (|iteratedDeriv k (averagedCutoff n) x| +
          |iteratedDeriv k (averagedCutoff n) (x - 1 / 40)|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num)
      _ ≤ 40 * ((80 : ℝ) ^ k + 80 ^ k) :=
        mul_le_mul_of_nonneg_left (add_le_add (ih n hkn' x) (ih n hkn' _)) (by norm_num)
      _ = _ := by ring

/-- Averaging a compressed smooth transition twenty times produces an admissible cutoff. -/
theorem mollifierClass_nonempty : mollifierClass.Nonempty := by
  refine ⟨averagedCutoff 20, contDiff_averagedCutoff 20, fun x _ => averagedCutoff_mem_Icc 20 x,
    fun x hx => averagedCutoff_eq_zero 20 hx.2,
    fun x _ => (monotone_averagedCutoff 20).deriv_nonneg,
    fun x hx => averagedCutoff_eq_one 20 (by norm_num; exact hx), fun k hk x _ => ?_⟩
  have hfac : 80 ^ k ≤ Nat.factorial 1000 := by
    have hbound : (79 : ℕ).factorial * (79 + 1) ^ k ≤ (79 + k).factorial :=
      Nat.factorial_mul_pow_le_factorial
    exact ((Nat.le_mul_of_pos_left _ (Nat.factorial_pos 79)).trans hbound).trans
      (Nat.factorial_le (by omega))
  have hcast := (Nat.cast_le (α := ℝ)).mpr hfac
  exact (abs_iteratedDeriv_averagedCutoff_le k 20 hk x).trans
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast)

end YangMillsGlobal.Proofs

end
