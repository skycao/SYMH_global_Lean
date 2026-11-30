/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicCutoffN
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Frozen.Renorm.RhoEps

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.LocalTheory.SchauderAndParaproduct

/-! # The causal rescaled time-cutoff convolution `ρ_ε ∗ χ_K` and the primitive `Iχ_K`
(TeX lines 11888–11919). Internal estimates for the separated dyadic bands. -/

public section

open MeasureTheory Set

namespace YangMillsGlobal

/-- `(Iχ_K)(t) = ∫₀ᵗ χ_K(r) dr` (TeX L11889). -/
@[expose] noncomputable def dyadicCutoffPrimitive (χ : ℝ → ℝ) (K t : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..t, dyadicCutoffN χ K r

/-- Causal `(ρ_ε ∗ χ_K)(t) = ∫₀ᵗ ρ_ε(t − r) χ_K(r) dr` (TeX L11893). -/
@[expose] noncomputable def rhoEpsDyadicCutoffConv (ρ : ℝ → ℝ) (ε : ℝ) (χ : ℝ → ℝ) (K t : ℝ) :
    ℝ :=
  ∫ r in (0 : ℝ)..t, rhoEps ρ ε (t - r) * dyadicCutoffN χ K r

/-! ### Generic interval-integral bounds -/

private theorem abs_intervalIntegral_le_mul {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (h : ∀ r ∈ Ioc a b, |f r| ≤ C) : |∫ r in a..b, f r| ≤ C * (b - a) := by
  have h' : ∀ r ∈ uIoc a b, ‖f r‖ ≤ C := fun r hr => by
    rw [uIoc_of_le hab] at hr
    simpa only [Real.norm_eq_abs] using h r hr
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] using
    intervalIntegral.norm_integral_le_of_norm_le_const h'

/-- The absolute integral of a `C`-bounded function supported before `a` is at most `C * a`. -/
private theorem abs_intervalIntegral_le_of_bound_of_vanish_gt {f : ℝ → ℝ} {a t C : ℝ}
    (hC : 0 ≤ C) (ha : 0 ≤ a) (ht : 0 ≤ t) (hf : Continuous f)
    (h1 : ∀ r ∈ Ioc (0 : ℝ) t, |f r| ≤ C)
    (hz : ∀ r ∈ Ioc (0 : ℝ) t, a < r → f r = 0) :
    |∫ r in (0 : ℝ)..t, f r| ≤ C * a := by
  rcases le_or_gt t a with hta | hat
  · exact (abs_intervalIntegral_le_mul (f := f) ht h1).trans
      (mul_le_mul_of_nonneg_left (by linarith) hC)
  · have hA := abs_intervalIntegral_le_mul (f := f) (C := C) ha
      fun r hr => h1 r ⟨hr.1, hr.2.trans hat.le⟩
    have hB := abs_intervalIntegral_le_mul (f := f) (C := 0) hat.le fun r hr => by
      simp only [hz r ⟨ha.trans_lt hr.1, hr.2⟩ hr.1, abs_zero, le_refl]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 a)
      (hf.intervalIntegrable a t)]
    calc _ ≤ |∫ r in (0 : ℝ)..a, f r| + |∫ r in a..t, f r| := abs_add_le _ _
      _ ≤ C * (a - 0) + 0 * (t - a) := add_le_add hA hB
      _ = C * a := by ring

/-- A unit-bounded integrand supported before `a` has integral of absolute value at most `a`. -/
private theorem abs_intervalIntegral_le_of_unit_of_vanish_gt {f : ℝ → ℝ} {a t : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hf : Continuous f)
    (h1 : ∀ r ∈ Ioc (0 : ℝ) t, |f r| ≤ 1)
    (hz : ∀ r ∈ Ioc (0 : ℝ) t, a < r → f r = 0) :
    |∫ r in (0 : ℝ)..t, f r| ≤ a := by
  simpa only [one_mul] using
    abs_intervalIntegral_le_of_bound_of_vanish_gt zero_le_one ha ht hf h1 hz

/-- A unit-bounded integrand supported after `t - b` has integral of absolute value at most `b`. -/
private theorem abs_intervalIntegral_le_of_unit_of_vanish_le {f : ℝ → ℝ} {b t : ℝ}
    (hb : 0 ≤ b) (ht : 0 ≤ t) (hf : Continuous f)
    (h1 : ∀ r ∈ Ioc (0 : ℝ) t, |f r| ≤ 1)
    (hz : ∀ r ∈ Ioc (0 : ℝ) t, r ≤ t - b → f r = 0) :
    |∫ r in (0 : ℝ)..t, f r| ≤ b := by
  rcases le_or_gt t b with htb | hbt
  · exact (abs_intervalIntegral_le_mul (f := f) ht h1).trans (by linarith)
  · have hc : 0 ≤ t - b := by linarith
    have hA := abs_intervalIntegral_le_mul (f := f) (C := 0) hc fun r hr => by
      simp only [hz r ⟨hr.1, hr.2.trans (by linarith)⟩ hr.2, abs_zero, le_refl]
    have hB := abs_intervalIntegral_le_mul (f := f) (C := 1) (by linarith : t - b ≤ t)
      fun r hr => h1 r ⟨hc.trans_lt hr.1, hr.2⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 (t - b)) (hf.intervalIntegrable (t - b) t)]
    calc _ ≤ |∫ r in (0 : ℝ)..(t - b), f r| + |∫ r in (t - b)..t, f r| := abs_add_le _ _
      _ ≤ 0 * (t - b - 0) + 1 * (t - (t - b)) := add_le_add hA hB
      _ = b := by ring

/-! ### Cutoff facts -/

/-- Rescaling a mollifier from the source class preserves continuity. -/
theorem continuous_rhoEps_of_mem {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ε : ℝ) :
    Continuous (rhoEps ρ ε) := by
  change Continuous fun t => ρ (ε ^ (-2 : ℤ) * t)
  exact hρ.1.continuous.comp (continuous_const.mul continuous_id)

/-- A scaled dyadic cutoff is continuous at every lag. -/
theorem continuous_dyadicCutoffN {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (K : ℝ) :
    Continuous (dyadicCutoffN χ K) := by
  change Continuous fun u => χ (K ^ 2 * u)
  exact hχ.1.continuous.comp (continuous_const.mul continuous_id)

/-- The scaled cutoff takes values in `[0,1]`, including outside its support. -/
theorem dyadicCutoffN_mem_Icc {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (K u : ℝ) :
    dyadicCutoffN χ K u ∈ Icc (0 : ℝ) 1 := by
  change χ (K ^ 2 * u) ∈ Icc (0 : ℝ) 1
  by_cases hu : χ (K ^ 2 * u) = 0
  · rw [hu]; exact ⟨le_rfl, zero_le_one⟩
  · exact hχ.2.1 _ ((by norm_num : (0 : ℝ) ≤ 1 / 16).trans
      (hχ.2.2.1 (Function.mem_support.mpr hu)).1)

private theorem abs_dyadicCutoffN_le_one {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (K u : ℝ) :
    |dyadicCutoffN χ K u| ≤ 1 := by
  have h := dyadicCutoffN_mem_Icc hχ K u
  rw [abs_of_nonneg h.1]; exact h.2

private theorem dyadicCutoffN_eq_zero_of_lt {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {K u : ℝ} (hu : K ^ 2 * u < 1 / 16) : dyadicCutoffN χ K u = 0 := by
  change χ (K ^ 2 * u) = 0
  exact Function.notMem_support.mp fun h => absurd (hχ.2.2.1 h).1 (not_le.mpr hu)

private theorem dyadicCutoffN_eq_zero_of_gt {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {K u : ℝ} (hK : 0 < K) (hu : 16 * (K ^ 2)⁻¹ < u) : dyadicCutoffN χ K u = 0 := by
  have hK2 : 0 < K ^ 2 := pow_pos hK 2
  have h := mul_lt_mul_of_pos_left hu hK2
  rw [mul_left_comm, mul_inv_cancel₀ hK2.ne', mul_one] at h
  change χ (K ^ 2 * u) = 0
  exact Function.notMem_support.mp fun hs => by linarith [(hχ.2.2.1 hs).2]

private theorem dyadicCutoffN_eq_zero_of_le_of_lt_inv {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) {K t r : ℝ} (hK : 0 < K) (htK : t < (16 * K ^ 2)⁻¹)
    (hr : r ≤ t) : dyadicCutoffN χ K r = 0 := by
  have hK2 : 0 < K ^ 2 := pow_pos hK 2
  have h16 : 0 < 16 * K ^ 2 := by positivity
  have h := mul_lt_mul_of_pos_left htK h16
  rw [mul_inv_cancel₀ h16.ne'] at h
  have hr' : K ^ 2 * r ≤ K ^ 2 * t := mul_le_mul_of_nonneg_left hr hK2.le
  exact dyadicCutoffN_eq_zero_of_lt hχ (by linarith)

private theorem abs_rhoEps_lag_mul_le_one {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : χ ∈ dyadicCutoffClass) {ε K t r : ℝ} (hr : r ≤ t) :
    |rhoEps ρ ε (t - r) * dyadicCutoffN χ K r| ≤ 1 := by
  have ha := rhoEps_mem_Icc_of_nonneg_lag hρ (ε := ε) (sub_nonneg.2 hr)
  have hb := dyadicCutoffN_mem_Icc hχ K r
  rw [abs_of_nonneg (mul_nonneg ha.1 hb.1)]
  exact (mul_le_mul ha.2 hb.2 hb.1 zero_le_one).trans_eq (one_mul 1)

/-! ### Zero support for `t < (16K²)⁻¹` -/

theorem dyadicCutoffPrimitive_eq_zero_of_lt {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {K t : ℝ} (hK : 0 < K) (ht : 0 ≤ t) (htK : t < (16 * K ^ 2)⁻¹) :
    dyadicCutoffPrimitive χ K t = 0 := by
  have h : (∫ r in (0 : ℝ)..t, dyadicCutoffN χ K r) = ∫ r in (0 : ℝ)..t, (0 : ℝ) :=
    intervalIntegral.integral_congr fun r hr => by
      rw [uIcc_of_le ht] at hr
      exact dyadicCutoffN_eq_zero_of_le_of_lt_inv hχ hK htK hr.2
  change (∫ r in (0 : ℝ)..t, dyadicCutoffN χ K r) = 0
  simpa using h

theorem rhoEpsDyadicCutoffConv_eq_zero_of_lt {ρ χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {ε K t : ℝ} (hK : 0 < K) (ht : 0 ≤ t) (htK : t < (16 * K ^ 2)⁻¹) :
    rhoEpsDyadicCutoffConv ρ ε χ K t = 0 := by
  have h : (∫ r in (0 : ℝ)..t, rhoEps ρ ε (t - r) * dyadicCutoffN χ K r) =
      ∫ r in (0 : ℝ)..t, (0 : ℝ) :=
    intervalIntegral.integral_congr fun r hr => by
      rw [uIcc_of_le ht] at hr
      simp only [dyadicCutoffN_eq_zero_of_le_of_lt_inv hχ hK htK hr.2, mul_zero]
  change (∫ r in (0 : ℝ)..t, rhoEps ρ ε (t - r) * dyadicCutoffN χ K r) = 0
  simpa using h

/-! ### Sup bounds `≲ K⁻²` -/

theorem abs_dyadicCutoffPrimitive_le {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {K t : ℝ} (hK : 0 < K) (ht : 0 ≤ t) :
    |dyadicCutoffPrimitive χ K t| ≤ 16 * (K ^ 2)⁻¹ := by
  change |∫ r in (0 : ℝ)..t, dyadicCutoffN χ K r| ≤ _
  exact abs_intervalIntegral_le_of_unit_of_vanish_gt (f := dyadicCutoffN χ K)
    (by positivity) ht (continuous_dyadicCutoffN hχ K)
    (fun r _ => abs_dyadicCutoffN_le_one hχ K r)
    (fun r _ hr => dyadicCutoffN_eq_zero_of_gt hχ hK hr)

theorem abs_rhoEpsDyadicCutoffConv_le {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : χ ∈ dyadicCutoffClass) {ε K t : ℝ} (hK : 0 < K) (ht : 0 ≤ t) :
    |rhoEpsDyadicCutoffConv ρ ε χ K t| ≤ 16 * (K ^ 2)⁻¹ := by
  change |∫ r in (0 : ℝ)..t, rhoEps ρ ε (t - r) * dyadicCutoffN χ K r| ≤ _
  refine abs_intervalIntegral_le_of_unit_of_vanish_gt
    (f := fun r => rhoEps ρ ε (t - r) * dyadicCutoffN χ K r) (by positivity) ht
    (((continuous_rhoEps_of_mem hρ ε).comp (continuous_const.sub continuous_id)).mul
      (continuous_dyadicCutoffN hχ K))
    (fun r hr => abs_rhoEps_lag_mul_le_one hρ hχ hr.2) (fun r _ hr => ?_)
  show rhoEps ρ ε (t - r) * dyadicCutoffN χ K r = 0
  rw [dyadicCutoffN_eq_zero_of_gt hχ hK hr, mul_zero]

/-! ### Difference `≲ min(ε², K⁻²)` -/

theorem abs_rhoEpsDyadicCutoffConv_sub_primitive_le {ρ χ : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) (hχ : χ ∈ dyadicCutoffClass) {ε K t : ℝ}
    (hε : 0 < ε) (hK : 0 < K) (ht : 0 ≤ t) :
    |rhoEpsDyadicCutoffConv ρ ε χ K t - dyadicCutoffPrimitive χ K t| ≤
      32 * min (ε ^ 2) ((K ^ 2)⁻¹) := by
  have hG := continuous_dyadicCutoffN hχ K
  have hL : Continuous fun r => rhoEps ρ ε (t - r) :=
    (continuous_rhoEps_of_mem hρ ε).comp (continuous_const.sub continuous_id)
  have hF : Continuous fun r => rhoEps ρ ε (t - r) * dyadicCutoffN χ K r := hL.mul hG
  have hD : Continuous fun r => (rhoEps ρ ε (t - r) - 1) * dyadicCutoffN χ K r :=
    (hL.sub continuous_const).mul hG
  have hdiff : rhoEpsDyadicCutoffConv ρ ε χ K t - dyadicCutoffPrimitive χ K t =
      ∫ r in (0 : ℝ)..t, (rhoEps ρ ε (t - r) - 1) * dyadicCutoffN χ K r := by
    calc _ = ∫ r in (0 : ℝ)..t,
            (rhoEps ρ ε (t - r) * dyadicCutoffN χ K r - dyadicCutoffN χ K r) :=
          (intervalIntegral.integral_sub (hF.intervalIntegrable 0 t)
            (hG.intervalIntegrable 0 t)).symm
      _ = _ := intervalIntegral.integral_congr fun r _ => by ring
  have hεb : |rhoEpsDyadicCutoffConv ρ ε χ K t - dyadicCutoffPrimitive χ K t| ≤
      2 * ε ^ 2 := by
    rw [hdiff]
    refine abs_intervalIntegral_le_of_unit_of_vanish_le
      (f := fun r => (rhoEps ρ ε (t - r) - 1) * dyadicCutoffN χ K r) (by positivity) ht hD
      (fun r hr => ?_) (fun r _ hrt => ?_)
    · have ha := rhoEps_mem_Icc_of_nonneg_lag hρ (ε := ε) (sub_nonneg.2 hr.2)
      change |(rhoEps ρ ε (t - r) - 1) * dyadicCutoffN χ K r| ≤ 1
      have h1 : |rhoEps ρ ε (t - r) - 1| ≤ 1 :=
        abs_le.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩
      rw [abs_mul]
      exact (mul_le_mul h1 (abs_dyadicCutoffN_le_one hχ K r) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul 1)
    · show (rhoEps ρ ε (t - r) - 1) * dyadicCutoffN χ K r = 0
      rw [rhoEps_eq_one_of_two_sq_le_lag hρ hε (by linarith), sub_self, zero_mul]
  have hKb : |rhoEpsDyadicCutoffConv ρ ε χ K t - dyadicCutoffPrimitive χ K t| ≤
      32 * (K ^ 2)⁻¹ := by
    obtain ⟨h1l, h1u⟩ := abs_le.1 (abs_rhoEpsDyadicCutoffConv_le hρ hχ (ε := ε) hK ht)
    obtain ⟨h2l, h2u⟩ := abs_le.1 (abs_dyadicCutoffPrimitive_le hχ hK ht)
    rw [abs_le]; constructor <;> linarith
  rcases min_cases (ε ^ 2) ((K ^ 2)⁻¹) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · linarith [sq_nonneg ε]
  · exact hKb

/-! ### Weighted band integrals -/

/-- Below the band edge `(16L²)⁻¹`, `χ_L` vanishes. So the singular weight `s⁻²` can be
replaced by the bounded continuous weight `(max s (16L²)⁻¹)⁻²`. The truncation preserves the
product for every real `s`. -/
theorem dyadicCutoffN_mul_inv_sq_eq_max {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {L : ℝ} (hL : 0 < L) (s : ℝ) :
    dyadicCutoffN χ L s * (s ^ 2)⁻¹ =
      dyadicCutoffN χ L s * ((max s (16 * L ^ 2)⁻¹) ^ 2)⁻¹ := by
  rcases lt_or_ge s (16 * L ^ 2)⁻¹ with hs | hs
  · rw [dyadicCutoffN_eq_zero_of_le_of_lt_inv hχ hL hs le_rfl, zero_mul, zero_mul]
  · rw [max_eq_left hs]

/-- If `|A| ≤ M` on `(0, t]`, then `|∫₀ᵗ A χ_L s⁻²| ≤ M · 4096 L²`.
The truncated weight gives a continuous majorant for the norm. -/
theorem abs_integral_mul_dyadicCutoffN_inv_sq_le {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {A : ℝ → ℝ} {L M t : ℝ} (hL : 0 < L) (hM : 0 ≤ M) (ht : 0 ≤ t)
    (hA : ∀ s ∈ Ioc (0 : ℝ) t, |A s| ≤ M) :
    |∫ s in (0 : ℝ)..t, A s * dyadicCutoffN χ L s * (s ^ 2)⁻¹| ≤ M * (4096 * L ^ 2) := by
  set a : ℝ := (16 * L ^ 2)⁻¹ with ha_def
  have ha : 0 < a := inv_pos.2 (by positivity)
  have hmax : ∀ s, 0 < max s a := fun s => ha.trans_le (le_max_right s a)
  set g : ℝ → ℝ := fun s => M * dyadicCutoffN χ L s * ((max s a) ^ 2)⁻¹ with hg_def
  have hgc : Continuous g :=
    (continuous_const.mul (continuous_dyadicCutoffN hχ L)).mul
      (((continuous_id.max continuous_const).pow 2).inv₀ fun s => (pow_pos (hmax s) 2).ne')
  have hdom : ∀ s ∈ Ioc (0 : ℝ) t,
      ‖A s * dyadicCutoffN χ L s * (s ^ 2)⁻¹‖ ≤ g s := by
    intro s hs
    have hχs := dyadicCutoffN_mem_Icc hχ L s
    have hw := dyadicCutoffN_mul_inv_sq_eq_max hχ hL s
    have hinv : 0 ≤ ((max s (16 * L ^ 2)⁻¹) ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg _)
    rw [Real.norm_eq_abs, mul_assoc, hw, ← mul_assoc]
    simp only [abs_mul, abs_of_nonneg hχs.1, abs_of_nonneg hinv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hA s hs) hχs.1)
      (inv_nonneg.2 (sq_nonneg _))
  have hgb : |∫ s in (0 : ℝ)..t, g s| ≤ (M * (a ^ 2)⁻¹) * (16 * (L ^ 2)⁻¹) := by
    refine abs_intervalIntegral_le_of_bound_of_vanish_gt
      (mul_nonneg hM (inv_nonneg.2 (sq_nonneg a))) (by positivity) ht hgc
      (fun s _ => ?_) (fun s _ hs => ?_)
    · have hχs := dyadicCutoffN_mem_Icc hχ L s
      have hinv : ((max s a) ^ 2)⁻¹ ≤ (a ^ 2)⁻¹ :=
        inv_anti₀ (pow_pos ha 2) (pow_le_pow_left₀ ha.le (le_max_right s a) 2)
      have hg0 : 0 ≤ g s :=
        mul_nonneg (mul_nonneg hM hχs.1) (inv_nonneg.2 (sq_nonneg _))
      rw [abs_of_nonneg hg0]
      calc g s ≤ M * 1 * (a ^ 2)⁻¹ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hχs.2 hM) hinv
              (inv_nonneg.2 (sq_nonneg _)) (mul_nonneg hM zero_le_one)
        _ = M * (a ^ 2)⁻¹ := by ring
    · simp only [hg_def, dyadicCutoffN_eq_zero_of_gt hχ hL hs, mul_zero, zero_mul]
  have harith : M * (a ^ 2)⁻¹ * (16 * (L ^ 2)⁻¹) = M * (4096 * L ^ 2) := by
    rw [ha_def]
    field_simp [hL.ne']
    ring
  calc |∫ s in (0 : ℝ)..t, A s * dyadicCutoffN χ L s * (s ^ 2)⁻¹|
      = ‖∫ s in (0 : ℝ)..t, A s * dyadicCutoffN χ L s * (s ^ 2)⁻¹‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ s in (0 : ℝ)..t, g s :=
        intervalIntegral.norm_integral_le_of_norm_le ht (ae_of_all _ hdom)
          (hgc.intervalIntegrable 0 t)
    _ ≤ |∫ s in (0 : ℝ)..t, g s| := le_abs_self _
    _ ≤ _ := hgb
    _ = _ := harith

/-- (p4) single pair: `|∫₀ᵗ (ρ_ε∗χ_K − Iχ_K) ρ_ε χ_L s⁻²| ≤ 32 min(ε², K⁻²) · 4096 L²`. -/
theorem abs_rhoEpsConvSubPrimitive_pairIntegral_le {ρ χ : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) (hχ : χ ∈ dyadicCutoffClass) {ε K L t : ℝ}
    (hε : 0 < ε) (hK : 0 < K) (hL : 0 < L) (ht : 0 ≤ t) :
    |∫ s in (0 : ℝ)..t,
        (rhoEpsDyadicCutoffConv ρ ε χ K s - dyadicCutoffPrimitive χ K s) *
          (rhoEps ρ ε s * dyadicCutoffN χ L s) * (s ^ 2)⁻¹| ≤
      32 * min (ε ^ 2) ((K ^ 2)⁻¹) * (4096 * L ^ 2) := by
  have hm : 0 ≤ 32 * min (ε ^ 2) ((K ^ 2)⁻¹) :=
    mul_nonneg (by norm_num) (le_min (sq_nonneg ε) (inv_nonneg.2 (sq_nonneg K)))
  rw [intervalIntegral.integral_congr (g := fun s =>
      ((rhoEpsDyadicCutoffConv ρ ε χ K s - dyadicCutoffPrimitive χ K s) * rhoEps ρ ε s) *
        dyadicCutoffN χ L s * (s ^ 2)⁻¹) fun s _ => by ring]
  refine abs_integral_mul_dyadicCutoffN_inv_sq_le hχ hL hm ht fun s hs => ?_
  have hr := rhoEps_mem_Icc_of_nonneg_lag hρ (ε := ε) hs.1.le
  rw [abs_mul, abs_of_nonneg hr.1]
  calc _ ≤ 32 * min (ε ^ 2) ((K ^ 2)⁻¹) * 1 :=
        mul_le_mul (abs_rhoEpsDyadicCutoffConv_sub_primitive_le hρ hχ hε hK hs.1.le)
          hr.2 hr.1 hm
    _ = _ := mul_one _

/-- On the whole line, `(ρ_ε − 1) χ_L = 0` once `6 L ε ≤ 1`. -/
theorem rhoEps_sub_one_mul_dyadicCutoffN_eq_zero {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : χ ∈ dyadicCutoffClass) {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L)
    (hLε : 6 * L * ε ≤ 1) (s : ℝ) :
    (rhoEps ρ ε s - 1) * dyadicCutoffN χ L s = 0 := by
  rcases lt_or_ge s (16 * L ^ 2)⁻¹ with hs | hs
  · rw [dyadicCutoffN_eq_zero_of_le_of_lt_inv hχ hL hs le_rfl, mul_zero]
  · have hL2 : 0 < 16 * L ^ 2 := by positivity
    have h36 : (6 * L * ε) * (6 * L * ε) ≤ 1 := by
      simpa only [one_mul] using mul_le_mul hLε hLε (by positivity) (by norm_num : (0 : ℝ) ≤ 1)
    have hkey : 2 * ε ^ 2 * (16 * L ^ 2) ≤ 1 := by nlinarith [sq_nonneg (L * ε)]
    have hedge : 2 * ε ^ 2 ≤ (16 * L ^ 2)⁻¹ := by
      rw [← one_div]; exact (le_div_iff₀ hL2).2 hkey
    rw [rhoEps_eq_one_of_two_sq_le_lag hρ hε (hedge.trans hs), sub_self, zero_mul]

/-- (p5) single pair vanishes when `6 L ε ≤ 1`, i.e. it is nonzero only if `ε⁻¹ < 6 L`. -/
theorem primitive_rhoEpsSubOne_pairIntegral_eq_zero {ρ χ : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) (hχ : χ ∈ dyadicCutoffClass) {ε K L t : ℝ}
    (hε : 0 < ε) (hL : 0 < L) (hLε : 6 * L * ε ≤ 1) :
    (∫ s in (0 : ℝ)..t, dyadicCutoffPrimitive χ K s * (rhoEps ρ ε s - 1) *
        dyadicCutoffN χ L s * (s ^ 2)⁻¹) = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s _ => by
      linear_combination (dyadicCutoffPrimitive χ K s * (s ^ 2)⁻¹) *
        rhoEps_sub_one_mul_dyadicCutoffN_eq_zero hρ hχ hε hL hLε s,
    intervalIntegral.integral_zero]

/-- (p5) single pair, absolute: `≤ 16 K⁻² · 4096 L²`, from `‖Iχ_K‖∞ ≤ 16K⁻²` and `|ρ_ε−1| ≤ 1`. -/
theorem abs_primitive_rhoEpsSubOne_pairIntegral_le {ρ χ : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) (hχ : χ ∈ dyadicCutoffClass) {ε K L t : ℝ}
    (hK : 0 < K) (hL : 0 < L) (ht : 0 ≤ t) :
    |∫ s in (0 : ℝ)..t, dyadicCutoffPrimitive χ K s * (rhoEps ρ ε s - 1) *
        dyadicCutoffN χ L s * (s ^ 2)⁻¹| ≤ 16 * (K ^ 2)⁻¹ * (4096 * L ^ 2) := by
  refine abs_integral_mul_dyadicCutoffN_inv_sq_le hχ
    (A := fun s => dyadicCutoffPrimitive χ K s * (rhoEps ρ ε s - 1)) hL (by positivity) ht
    fun s hs => ?_
  have hr := rhoEps_mem_Icc_of_nonneg_lag hρ (ε := ε) hs.1.le
  have h1 : |rhoEps ρ ε s - 1| ≤ 1 := abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
  change |dyadicCutoffPrimitive χ K s * (rhoEps ρ ε s - 1)| ≤ 16 * (K ^ 2)⁻¹
  rw [abs_mul]
  calc _ ≤ 16 * (K ^ 2)⁻¹ * 1 :=
        mul_le_mul (abs_dyadicCutoffPrimitive_le hχ hK hs.1.le) h1 (abs_nonneg _)
          (by positivity)
    _ = _ := mul_one _

/-- (p5) combined: `≤ 1{ε⁻¹ < 6L} · 65536 L² K⁻²`. -/
theorem abs_primitive_rhoEpsSubOne_pairIntegral_le_ite {ρ χ : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) (hχ : χ ∈ dyadicCutoffClass) {ε K L t : ℝ}
    (hε : 0 < ε) (hK : 0 < K) (hL : 0 < L) (ht : 0 ≤ t) :
    |∫ s in (0 : ℝ)..t, dyadicCutoffPrimitive χ K s * (rhoEps ρ ε s - 1) *
        dyadicCutoffN χ L s * (s ^ 2)⁻¹| ≤
      if 6 * L * ε ≤ 1 then 0 else 16 * (K ^ 2)⁻¹ * (4096 * L ^ 2) := by
  split_ifs with h
  · rw [primitive_rhoEpsSubOne_pairIntegral_eq_zero hρ hχ hε hL h, abs_zero]
  · exact abs_primitive_rhoEpsSubOne_pairIntegral_le hρ hχ hK hL ht

/-- If `16K < L`, the K-band and the L-band are disjoint on `[0, ∞)`. -/
theorem kFactor_mul_dyadicCutoffN_eq_zero_of_lt {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {F : ℝ → ℝ} {K L : ℝ} (hK : 0 < K) (hLK : 16 * K < L)
    (hF : ∀ s, 0 ≤ s → s < (16 * K ^ 2)⁻¹ → F s = 0) {s : ℝ} (hs : 0 ≤ s) :
    F s * dyadicCutoffN χ L s = 0 := by
  rcases lt_or_ge s (16 * K ^ 2)⁻¹ with h | h
  · rw [hF s hs h, zero_mul]
  · have hL : 0 < L := by linarith
    have h1 : 16 * K ^ 2 < L ^ 2 / 16 := by
      nlinarith only [mul_pos (sub_pos.mpr hLK) (show 0 < L + 16 * K by positivity)]
    have h2 : 16 * (L ^ 2)⁻¹ < (16 * K ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, ← inv_div]
      exact inv_strictAnti₀ (by positivity) h1
    rw [dyadicCutoffN_eq_zero_of_gt hχ hL (h2.trans_le h), mul_zero]

theorem rpow_theta_le_sixteen_of_sep {θ K L : ℝ} (hL : 0 < L)
    (hKL : K ≤ L ^ (1 - θ)) (hL16 : L ≤ 16 * K) : L ^ θ ≤ 16 := by
  have hpos : 0 < L ^ (1 - θ) := Real.rpow_pos_of_pos hL _
  have hsplit : L ^ θ * L ^ (1 - θ) = L := by
    rw [← Real.rpow_add hL, show θ + (1 - θ) = 1 by ring, Real.rpow_one]
  have h : L ^ θ * L ^ (1 - θ) ≤ 16 * L ^ (1 - θ) := by
    rw [hsplit]; linarith [mul_le_mul_of_nonneg_left hKL (by norm_num : (0:ℝ) ≤ 16)]
  exact le_of_mul_le_mul_right h hpos

theorem continuous_dyadicCutoffPrimitive {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (K : ℝ) :
    Continuous (dyadicCutoffPrimitive χ K) :=
  intervalIntegral.continuous_primitive
    (fun a b => (continuous_dyadicCutoffN hχ K).intervalIntegrable a b) 0

theorem continuous_rhoEpsDyadicCutoffConv {ρ χ : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) (hχ : χ ∈ dyadicCutoffClass) (ε K : ℝ) :
    Continuous (rhoEpsDyadicCutoffConv ρ ε χ K) := by
  have hContinuous : Continuous (fun p : ℝ × ℝ =>
      rhoEps ρ ε (p.1 - p.2) * dyadicCutoffN χ K p.2) :=
    ((continuous_rhoEps_of_mem hρ ε).comp (continuous_fst.sub continuous_snd)).mul
      ((continuous_dyadicCutoffN hχ K).comp continuous_snd)
  exact (intervalIntegral.continuous_parametric_primitive_of_continuous
    (μ := volume) (a₀ := 0) (f := fun s r => rhoEps ρ ε (s - r) * dyadicCutoffN χ K r)
    hContinuous).comp (continuous_id.prodMk continuous_id)

/-- The weighted finite sum of the separated-band errors has order `ε^(2θ)`. -/
theorem exists_sum_dyadic_separated_band_errors_le {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ}, 0 < ε → ∀ s : Finset ℕ,
      (∑ n ∈ s, min (ε ^ 2) (((2 : ℝ) ^ n) ^ 2)⁻¹ *
        ((2 : ℝ) ^ n) ^ (2 * (1 - θ))) ≤ C * ε ^ (2 * θ) := by
  classical
  obtain ⟨C, hC, hSum⟩ := sum_dyadic_min_rpow_neg_le hθ hθ₁
  refine ⟨C, hC, ?_⟩
  intro ε hε s
  let E := ε ^ 2
  have hE : 0 < E := sq_pos_of_pos hε
  let d (n : ℕ) := n * 2
  let W (m : ℕ) := min E⁻¹ ((2 : ℝ) ^ m) * ((2 : ℝ) ^ m) ^ (-θ)
  have hInj : Function.Injective d := by
    intro a b h
    dsimp only [d] at h
    omega
  have hBase (n : ℕ) : (2 : ℝ) ^ d n = (((2 : ℝ) ^ n) ^ 2) := pow_mul _ _ _
  have hTerm (n : ℕ) :
      min (ε ^ 2) (((2 : ℝ) ^ n) ^ 2)⁻¹ * ((2 : ℝ) ^ n) ^ (2 * (1 - θ)) =
        E * W (d n) := by
    let B := ((2 : ℝ) ^ n) ^ 2
    have hB : 0 < B := by positivity
    rw [Real.rpow_mul (by positivity : 0 ≤ (2 : ℝ) ^ n), Real.rpow_two]
    change min E B⁻¹ * B ^ (1 - θ) = E * W (d n)
    have hMin : min E B⁻¹ * B = E * min E⁻¹ B := by
      rw [min_mul_of_nonneg _ _ hB.le, mul_min_of_nonneg _ _ hE.le,
        inv_mul_cancel₀ hB.ne', mul_inv_cancel₀ hE.ne', min_comm]
    rw [sub_eq_add_neg, Real.rpow_add hB, Real.rpow_one, ← mul_assoc, hMin]
    simp only [W, hBase, mul_assoc, B]
  have hSubset : s.image d ⊆ Finset.range (2 * (s.sup id + 1)) := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    have hn' : n ≤ s.sup id := Finset.le_sup (f := id) hn
    exact Finset.mem_range.mpr (by dsimp only [d]; omega)
  have hExponent : E * E⁻¹ ^ (1 - θ) = ε ^ (2 * θ) := by
    rw [Real.inv_rpow hE.le, ← Real.rpow_neg hE.le]
    calc
      E * E ^ (-(1 - θ)) = E ^ (1 : ℝ) * E ^ (-(1 - θ)) := by rw [Real.rpow_one]
      _ = E ^ θ := by rw [← Real.rpow_add hE]; congr 1; ring
      _ = ε ^ (2 * θ) := by rw [Real.rpow_mul hε.le, Real.rpow_two]
  calc
    _ = E * ∑ n ∈ s, W (d n) := by simp only [hTerm, Finset.mul_sum]
    _ = E * ∑ m ∈ s.image d, W m := by rw [Finset.sum_image hInj.injOn]
    _ ≤ E * (C * E⁻¹ ^ (1 - θ)) :=
      mul_le_mul_of_nonneg_left (hSum _ (inv_pos.mpr hE) _ _ hSubset) hE.le
    _ = C * ε ^ (2 * θ) := by rw [mul_left_comm, hExponent]

/-! ### The two-sided separated-band sum (TeX L11853, L11888–11919) -/

/-- p2 pair integral `∫₀ᵗ (ρ_ε ∗ χ_K)(s) (ρ_ε χ_L)(s) s⁻² ds`, causal convolution (L11853). -/
@[expose] noncomputable def rhoEpsBandPairIntegral (ρ χ : ℝ → ℝ) (ε K L t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t,
    rhoEpsDyadicCutoffConv ρ ε χ K s * (rhoEps ρ ε s * dyadicCutoffN χ L s) * (s ^ 2)⁻¹

/-- `C₂` pair integral `∫₀ᵗ (Iχ_K)(s) χ_L(s) s⁻² ds` (L11888). -/
@[expose] noncomputable def primitiveBandPairIntegral (χ : ℝ → ℝ) (K L t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, dyadicCutoffPrimitive χ K s * dyadicCutoffN χ L s * (s ^ 2)⁻¹

/-- `{(j,k) : 2^j, 2^k ≥ N_lo = 2^n₀, 2^j ≁_θ 2^k}` (L7939–7942). -/
@[expose] def separatedBandIndex (θ : ℝ) (n₀ : ℕ) : Set (ℕ × ℕ) :=
  {p | n₀ ≤ p.1 ∧ n₀ ≤ p.2 ∧
    ((2 : ℝ) ^ p.1 ≤ ((2 : ℝ) ^ p.2) ^ (1 - θ) ∨ (2 : ℝ) ^ p.2 ≤ ((2 : ℝ) ^ p.1) ^ (1 - θ))}

/-- Majorant `min(ε², K⁻²) L² 1{L ≤ 16^{1/θ} K^{1−θ}}`, `K = 2^j`, `L = 2^k`. -/
private noncomputable def separatedBandMajorant (θ ε : ℝ) (p : ℕ × ℕ) : ℝ :=
  min (ε ^ 2) (((2 : ℝ) ^ p.1) ^ 2)⁻¹ *
    if (2 : ℝ) ^ p.2 ≤ (16 : ℝ) ^ θ⁻¹ * ((2 : ℝ) ^ p.1) ^ (1 - θ) then ((2 : ℝ) ^ p.2) ^ 2 else 0

private theorem separatedBandMajorant_nonneg (θ ε : ℝ) (p : ℕ × ℕ) :
    0 ≤ separatedBandMajorant θ ε p := by
  unfold separatedBandMajorant
  refine mul_nonneg (le_min (sq_nonneg ε) (by positivity)) ?_
  split_ifs <;> positivity

/-- Both separated sides with `L ≤ 16K`, `K ≥ 1` give `L ≤ 16^{1/θ} K^{1−θ}`. -/
private theorem le_sixteen_rpow_inv_mul_rpow_of_sep {θ K L : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hK : 1 ≤ K) (hL : 0 < L) (hsep : K ≤ L ^ (1 - θ) ∨ L ≤ K ^ (1 - θ))
    (hL16 : L ≤ 16 * K) : L ≤ (16 : ℝ) ^ θ⁻¹ * K ^ (1 - θ) := by
  have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ θ⁻¹ := Real.one_le_rpow (by norm_num) (inv_nonneg.2 hθ.le)
  have hK1 : (1 : ℝ) ≤ K ^ (1 - θ) := Real.one_le_rpow hK (by linarith)
  rcases hsep with h | h
  · have hLθ : L ^ θ ≤ 16 := rpow_theta_le_sixteen_of_sep hL h hL16
    have hL' : L ≤ (16 : ℝ) ^ θ⁻¹ :=
      calc L = (L ^ θ) ^ θ⁻¹ := (Real.rpow_rpow_inv hL.le hθ.ne').symm
        _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hL.le _) hLθ (inv_nonneg.2 hθ.le)
    calc L ≤ (16 : ℝ) ^ θ⁻¹ * 1 := by rw [mul_one]; exact hL'
      _ ≤ _ := mul_le_mul_of_nonneg_left hK1 (by positivity)
  · calc L ≤ 1 * K ^ (1 - θ) := by rw [one_mul]; exact h
      _ ≤ _ := mul_le_mul_of_nonneg_right h16 (by positivity)

/-- Finite sums of the majorant are `≤ C ε^{2θ}`: inner geometric head in `L`, then the
checked outer sum in `K`. -/
private theorem exists_sum_separatedBandMajorant_le {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ}, 0 < ε → ∀ u : Finset (ℕ × ℕ),
      (∑ p ∈ u, separatedBandMajorant θ ε p) ≤ C * ε ^ (2 * θ) := by
  classical
  obtain ⟨A, hA, hHead⟩ := sum_dyadic_head_rpow_le (a := 2) two_pos
  obtain ⟨B, hB, hOuter⟩ := exists_sum_dyadic_separated_band_errors_le hθ hθ₁
  have hc : 0 < (16 : ℝ) ^ θ⁻¹ := by positivity
  refine ⟨A * ((16 : ℝ) ^ θ⁻¹) ^ (2 : ℝ) * B,
    mul_pos (mul_pos hA (Real.rpow_pos_of_pos hc _)) hB, ?_⟩
  intro ε hε u
  set J := u.image Prod.fst
  set T := u.image Prod.snd
  have hTN : T ⊆ Finset.range (T.sup id + 1) := fun k hk =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  have hsub : u ⊆ J ×ˢ T := fun p hp =>
    Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  have hInner : ∀ j : ℕ, (∑ k ∈ T, separatedBandMajorant θ ε (j, k)) ≤
      min (ε ^ 2) (((2 : ℝ) ^ j) ^ 2)⁻¹ *
        (A * ((16 : ℝ) ^ θ⁻¹) ^ (2 : ℝ) * ((2 : ℝ) ^ j) ^ (2 * (1 - θ))) := by
    intro j
    set X : ℝ := (16 : ℝ) ^ θ⁻¹ * ((2 : ℝ) ^ j) ^ (1 - θ) with hX_def
    have hX : 0 < X := by positivity
    have hm : 0 ≤ min (ε ^ 2) (((2 : ℝ) ^ j) ^ 2)⁻¹ := le_min (sq_nonneg _) (by positivity)
    have hsumT : (∑ k ∈ T, if (2 : ℝ) ^ k ≤ X then ((2 : ℝ) ^ k) ^ 2 else 0) ≤
        A * X ^ (2 : ℝ) := by
      rw [← Finset.sum_filter]
      calc (∑ k ∈ T.filter (fun k => (2 : ℝ) ^ k ≤ X), ((2 : ℝ) ^ k) ^ 2)
          = ∑ k ∈ T.filter (fun k => (2 : ℝ) ^ k ≤ X), ((2 : ℝ) ^ k) ^ (2 : ℝ) := by
            simp only [Real.rpow_two]
        _ ≤ ∑ k ∈ (Finset.range (T.sup id + 1)).filter (fun k => (2 : ℝ) ^ k ≤ X),
              ((2 : ℝ) ^ k) ^ (2 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hTN)
              (fun _ _ _ => by positivity)
        _ ≤ A * X ^ (2 : ℝ) := hHead X hX _
    have hXpow : X ^ (2 : ℝ) =
        ((16 : ℝ) ^ θ⁻¹) ^ (2 : ℝ) * ((2 : ℝ) ^ j) ^ (2 * (1 - θ)) := by
      rw [hX_def, Real.mul_rpow hc.le (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ j) ^ (1 - θ)),
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j), mul_comm (1 - θ) 2]
    calc (∑ k ∈ T, separatedBandMajorant θ ε (j, k))
        = min (ε ^ 2) (((2 : ℝ) ^ j) ^ 2)⁻¹ *
            ∑ k ∈ T, (if (2 : ℝ) ^ k ≤ X then ((2 : ℝ) ^ k) ^ 2 else 0) := by
          rw [Finset.mul_sum]; rfl
      _ ≤ min (ε ^ 2) (((2 : ℝ) ^ j) ^ 2)⁻¹ * (A * X ^ (2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsumT hm
      _ = _ := by rw [hXpow]; ring
  calc (∑ p ∈ u, separatedBandMajorant θ ε p)
      ≤ ∑ p ∈ J ×ˢ T, separatedBandMajorant θ ε p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun p _ _ => separatedBandMajorant_nonneg θ ε p)
    _ = ∑ j ∈ J, ∑ k ∈ T, separatedBandMajorant θ ε (j, k) := Finset.sum_product _ _ _
    _ ≤ ∑ j ∈ J, min (ε ^ 2) (((2 : ℝ) ^ j) ^ 2)⁻¹ *
          (A * ((16 : ℝ) ^ θ⁻¹) ^ (2 : ℝ) * ((2 : ℝ) ^ j) ^ (2 * (1 - θ))) :=
        Finset.sum_le_sum fun j _ => hInner j
    _ = A * ((16 : ℝ) ^ θ⁻¹) ^ (2 : ℝ) * ∑ j ∈ J,
          min (ε ^ 2) (((2 : ℝ) ^ j) ^ 2)⁻¹ * ((2 : ℝ) ^ j) ^ (2 * (1 - θ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ A * ((16 : ℝ) ^ θ⁻¹) ^ (2 : ℝ) * (B * ε ^ (2 * θ)) :=
        mul_le_mul_of_nonneg_left (hOuter hε J) (by positivity)
    _ = _ := by ring

/-- The lag cutoff removes the inverse-square singularity from a continuous multiplier. -/
theorem intervalIntegrable_mul_dyadicCutoffN_inv_sq {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {A : ℝ → ℝ} (hA : Continuous A) {L : ℝ} (hL : 0 < L) (a b : ℝ) :
    IntervalIntegrable (fun s => A s * dyadicCutoffN χ L s * (s ^ 2)⁻¹) volume a b := by
  have hpos : ∀ s, 0 < max s (16 * L ^ 2)⁻¹ := fun s =>
    (inv_pos.2 (by positivity)).trans_le (le_max_right _ _)
  have hc : Continuous fun s => A s * dyadicCutoffN χ L s * ((max s (16 * L ^ 2)⁻¹) ^ 2)⁻¹ :=
    (hA.mul (continuous_dyadicCutoffN hχ L)).mul
      (((continuous_id.max continuous_const).pow 2).inv₀ fun s => (pow_pos (hpos s) 2).ne')
  have heq : (fun s => A s * dyadicCutoffN χ L s * (s ^ 2)⁻¹) =
      fun s => A s * dyadicCutoffN χ L s * ((max s (16 * L ^ 2)⁻¹) ^ 2)⁻¹ := by
    funext s; rw [mul_assoc, dyadicCutoffN_mul_inv_sq_eq_max hχ hL s, ← mul_assoc]
  rw [heq]; exact hc.intervalIntegrable a b

private theorem rhoEpsBandPairIntegral_eq_zero_of_lt {ρ χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {ε K L t : ℝ} (hK : 0 < K) (hLK : 16 * K < L) (ht : 0 ≤ t) :
    rhoEpsBandPairIntegral ρ χ ε K L t = 0 := by
  unfold rhoEpsBandPairIntegral
  refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_).trans
    intervalIntegral.integral_zero
  rw [uIcc_of_le ht] at hs
  have h := kFactor_mul_dyadicCutoffN_eq_zero_of_lt hχ (F := rhoEpsDyadicCutoffConv ρ ε χ K)
    hK hLK (fun r hr hrK => rhoEpsDyadicCutoffConv_eq_zero_of_lt hχ hK hr hrK) hs.1
  linear_combination (rhoEps ρ ε s * (s ^ 2)⁻¹) * h

private theorem primitiveBandPairIntegral_eq_zero_of_lt {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {K L t : ℝ} (hK : 0 < K) (hLK : 16 * K < L) (ht : 0 ≤ t) :
    primitiveBandPairIntegral χ K L t = 0 := by
  unfold primitiveBandPairIntegral
  refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_).trans
    intervalIntegral.integral_zero
  rw [uIcc_of_le ht] at hs
  have h := kFactor_mul_dyadicCutoffN_eq_zero_of_lt hχ (F := dyadicCutoffPrimitive χ K)
    hK hLK (fun r hr hrK => dyadicCutoffPrimitive_eq_zero_of_lt hχ hK hr hrK) hs.1
  linear_combination (s ^ 2)⁻¹ * h

/-- An individual mollified pair integral is bounded by a constant times `K⁻² L²`. -/
theorem abs_rhoEpsBandPairIntegral_le {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : χ ∈ dyadicCutoffClass) {ε K L t : ℝ} (hK : 0 < K) (hL : 0 < L) (ht : 0 ≤ t) :
    |rhoEpsBandPairIntegral ρ χ ε K L t| ≤ 16 * (K ^ 2)⁻¹ * (4096 * L ^ 2) := by
  unfold rhoEpsBandPairIntegral
  rw [intervalIntegral.integral_congr (g := fun s =>
      (rhoEpsDyadicCutoffConv ρ ε χ K s * rhoEps ρ ε s) * dyadicCutoffN χ L s * (s ^ 2)⁻¹)
      fun s _ => by ring]
  refine abs_integral_mul_dyadicCutoffN_inv_sq_le hχ hL (by positivity) ht fun s hs => ?_
  have hr := rhoEps_mem_Icc_of_nonneg_lag hρ (ε := ε) hs.1.le
  rw [abs_mul, abs_of_nonneg hr.1]
  calc _ ≤ 16 * (K ^ 2)⁻¹ * 1 :=
        mul_le_mul (abs_rhoEpsDyadicCutoffConv_le hρ hχ hK hs.1.le) hr.2 hr.1 (by positivity)
    _ = _ := mul_one _

private theorem abs_primitiveBandPairIntegral_le {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {K L t : ℝ} (hK : 0 < K) (hL : 0 < L) (ht : 0 ≤ t) :
    |primitiveBandPairIntegral χ K L t| ≤ 16 * (K ^ 2)⁻¹ * (4096 * L ^ 2) := by
  unfold primitiveBandPairIntegral
  exact abs_integral_mul_dyadicCutoffN_inv_sq_le hχ hL (by positivity) ht
    fun s hs => abs_dyadicCutoffPrimitive_le hχ hK hs.1.le

/-- When the two bands overlap and the second error term is active, its tail weight
is controlled by the same minimum as the first error term. -/
private theorem inv_sq_le_mul_min_of_active_cutoff_pair {ε K L : ℝ}
    (hε : 0 < ε) (hK : 0 < K) (hLK : L ≤ 16 * K) (hactive : 1 < 6 * L * ε) :
    (K ^ 2)⁻¹ ≤ 9216 * min (ε ^ 2) ((K ^ 2)⁻¹) := by
  have hProd : 1 ≤ (96 * ε) * K := by
    have h := mul_le_mul_of_nonneg_right hLK hε.le
    nlinarith only [h, hactive]
  have hInv : K⁻¹ ≤ 96 * ε := (inv_le_iff_one_le_mul₀ hK).2 hProd
  have hSq := pow_le_pow_left₀ (inv_nonneg.2 hK.le) hInv 2
  rw [inv_pow] at hSq
  rw [mul_min_of_nonneg _ _ (by norm_num)]
  exact le_min (by nlinarith only [hSq])
    (le_mul_of_one_le_left (by positivity) (by norm_num))

/-- A bound for the difference of the regularized and limiting pair integrals
when the two time bands overlap. -/
private theorem abs_bandPairIntegral_sub_le {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : χ ∈ dyadicCutoffClass) {ε K L t : ℝ} (hε : 0 < ε) (hK : 0 < K) (hL : 0 < L)
    (hLK : L ≤ 16 * K) (ht : 0 ≤ t) :
    |rhoEpsBandPairIntegral ρ χ ε K L t - primitiveBandPairIntegral χ K L t| ≤
      (32 + 16 * 96 ^ 2) * min (ε ^ 2) ((K ^ 2)⁻¹) * (4096 * L ^ 2) := by
  have hC := continuous_rhoEpsDyadicCutoffConv hρ hχ ε K
  have hP := continuous_dyadicCutoffPrimitive hχ K
  have hR := continuous_rhoEps_of_mem hρ ε
  have hfA : IntervalIntegrable (fun s => rhoEpsDyadicCutoffConv ρ ε χ K s *
      (rhoEps ρ ε s * dyadicCutoffN χ L s) * (s ^ 2)⁻¹) volume 0 t := by
    simpa only [Pi.mul_apply, mul_assoc] using
      intervalIntegrable_mul_dyadicCutoffN_inv_sq hχ (hC.mul hR) hL 0 t
  have hfB : IntervalIntegrable (fun s => dyadicCutoffPrimitive χ K s *
      dyadicCutoffN χ L s * (s ^ 2)⁻¹) volume 0 t :=
    intervalIntegrable_mul_dyadicCutoffN_inv_sq hχ hP hL 0 t
  have hf4 : IntervalIntegrable (fun s =>
      (rhoEpsDyadicCutoffConv ρ ε χ K s - dyadicCutoffPrimitive χ K s) *
        (rhoEps ρ ε s * dyadicCutoffN χ L s) * (s ^ 2)⁻¹) volume 0 t := by
    simpa only [Pi.mul_apply, Pi.sub_apply, mul_assoc] using
      intervalIntegrable_mul_dyadicCutoffN_inv_sq hχ ((hC.sub hP).mul hR) hL 0 t
  have hf5 : IntervalIntegrable (fun s => dyadicCutoffPrimitive χ K s * (rhoEps ρ ε s - 1) *
      dyadicCutoffN χ L s * (s ^ 2)⁻¹) volume 0 t := by
    simpa only [Pi.mul_apply, Pi.sub_apply, mul_assoc] using
      intervalIntegrable_mul_dyadicCutoffN_inv_sq hχ
      (hP.mul (hR.sub (continuous_const : Continuous fun _ : ℝ => (1 : ℝ)))) hL 0 t
  have hsplit : rhoEpsBandPairIntegral ρ χ ε K L t - primitiveBandPairIntegral χ K L t =
      (∫ s in (0 : ℝ)..t,
        (rhoEpsDyadicCutoffConv ρ ε χ K s - dyadicCutoffPrimitive χ K s) *
          (rhoEps ρ ε s * dyadicCutoffN χ L s) * (s ^ 2)⁻¹) +
      ∫ s in (0 : ℝ)..t, dyadicCutoffPrimitive χ K s * (rhoEps ρ ε s - 1) *
        dyadicCutoffN χ L s * (s ^ 2)⁻¹ := by
    unfold rhoEpsBandPairIntegral primitiveBandPairIntegral
    rw [← intervalIntegral.integral_sub hfA hfB, ← intervalIntegral.integral_add hf4 hf5]
    exact intervalIntegral.integral_congr fun s _ => by ring
  have hm : 0 ≤ min (ε ^ 2) ((K ^ 2)⁻¹) := le_min (sq_nonneg ε) (inv_nonneg.2 (sq_nonneg K))
  have h4 := abs_rhoEpsConvSubPrimitive_pairIntegral_le hρ hχ hε hK hL ht
  have h5 : |∫ s in (0 : ℝ)..t, dyadicCutoffPrimitive χ K s * (rhoEps ρ ε s - 1) *
      dyadicCutoffN χ L s * (s ^ 2)⁻¹| ≤
      16 * 96 ^ 2 * min (ε ^ 2) ((K ^ 2)⁻¹) * (4096 * L ^ 2) := by
    refine (abs_primitive_rhoEpsSubOne_pairIntegral_le_ite hρ hχ hε hK hL ht).trans ?_
    split_ifs with hLε
    · exact mul_nonneg (mul_nonneg (by norm_num) hm) (by positivity)
    · have hmin : (K ^ 2)⁻¹ ≤ 96 ^ 2 * min (ε ^ 2) ((K ^ 2)⁻¹) := by
        norm_num only [show (96 : ℝ) ^ 2 = 9216 by norm_num]
        exact inv_sq_le_mul_min_of_active_cutoff_pair hε hK hLK (lt_of_not_ge hLε)
      calc 16 * (K ^ 2)⁻¹ * (4096 * L ^ 2)
          ≤ 16 * (96 ^ 2 * min (ε ^ 2) ((K ^ 2)⁻¹)) * (4096 * L ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin (by norm_num))
              (by positivity)
        _ = _ := by ring
  rw [hsplit]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ 32 * min (ε ^ 2) ((K ^ 2)⁻¹) * (4096 * L ^ 2) +
          16 * 96 ^ 2 * min (ε ^ 2) ((K ^ 2)⁻¹) * (4096 * L ^ 2) := add_le_add h4 h5
    _ = _ := by ring

private theorem le_mul_separatedBandMajorant {θ ε c x : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hc : 0 ≤ c) {p : ℕ × ℕ}
    (hsep : (2 : ℝ) ^ p.1 ≤ ((2 : ℝ) ^ p.2) ^ (1 - θ) ∨
      (2 : ℝ) ^ p.2 ≤ ((2 : ℝ) ^ p.1) ^ (1 - θ))
    (h0 : 16 * (2 : ℝ) ^ p.1 < (2 : ℝ) ^ p.2 → x = 0)
    (h1 : (2 : ℝ) ^ p.2 ≤ 16 * (2 : ℝ) ^ p.1 →
      |x| ≤ c * min (ε ^ 2) (((2 : ℝ) ^ p.1) ^ 2)⁻¹ * ((2 : ℝ) ^ p.2) ^ 2) :
    |x| ≤ c * separatedBandMajorant θ ε p := by
  rcases lt_or_ge (16 * (2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) with h | h
  · rw [h0 h, abs_zero]; exact mul_nonneg hc (separatedBandMajorant_nonneg θ ε p)
  · have hX := le_sixteen_rpow_inv_mul_rpow_of_sep hθ hθ₁
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by positivity) hsep h
    unfold separatedBandMajorant
    simp only [hX, ite_true]
    exact (h1 h).trans_eq (by ring)

private theorem abs_tsum_le_of_mul_majorant {f m : ℕ × ℕ → ℝ} {c B : ℝ}
    (hm : Summable m) (hB : (∑' p, m p) ≤ B) (hc : 0 ≤ c)
    (hf : ∀ p, |f p| ≤ c * m p) : |∑' p, f p| ≤ c * B := by
  have hUpper := hm.mul_left c
  have hNorm : Summable (fun p => ‖f p‖) :=
    hUpper.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => by
      simpa only [Real.norm_eq_abs] using hf p)
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∑' p, ‖f p‖ := norm_tsum_le_tsum_norm hNorm
    _ ≤ ∑' p, c * m p := hNorm.tsum_le_tsum
      (fun p => by simpa only [Real.norm_eq_abs] using hf p) hUpper
    _ = c * ∑' p, m p := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left hB hc

/-- (p2) internal two-sided form: both separated-band families are summable, the `C₂` sum
is bounded uniformly in `t ≥ 0`, and the difference is `≤ C ε^{2θ}`; `C` depends only on `θ`. -/
theorem exists_separatedBand_tsum_sub_le {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass → χ ∈ dyadicCutoffClass →
      ∀ {ε : ℝ}, 0 < ε → ∀ (n₀ : ℕ) {t : ℝ}, 0 ≤ t →
        Summable ((separatedBandIndex θ n₀).indicator fun p =>
          rhoEpsBandPairIntegral ρ χ ε ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) t) ∧
        Summable ((separatedBandIndex θ n₀).indicator fun p =>
          primitiveBandPairIntegral χ ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) t) ∧
        |∑' p, (separatedBandIndex θ n₀).indicator (fun p =>
            primitiveBandPairIntegral χ ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) t) p| ≤ C ∧
        |(∑' p, (separatedBandIndex θ n₀).indicator (fun p =>
            rhoEpsBandPairIntegral ρ χ ε ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) t) p) -
          ∑' p, (separatedBandIndex θ n₀).indicator (fun p =>
            primitiveBandPairIntegral χ ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) t) p| ≤
          C * ε ^ (2 * θ) := by
  classical
  obtain ⟨M, hM, hMaj⟩ := exists_sum_separatedBandMajorant_le hθ hθ₁
  refine ⟨max (65536 * M) ((32 + 16 * 96 ^ 2) * 4096 * M), by positivity, ?_⟩
  intro ρ χ hρ hχ ε hε n₀ t ht
  set S := separatedBandIndex θ n₀
  set A : ℕ × ℕ → ℝ := S.indicator fun p =>
    rhoEpsBandPairIntegral ρ χ ε ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) t with hA_def
  set B : ℕ × ℕ → ℝ := S.indicator fun p =>
    primitiveBandPairIntegral χ ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) t with hB_def
  have hpow : ∀ j : ℕ, (0 : ℝ) < (2 : ℝ) ^ j := fun j => by positivity
  have hmin1 : ∀ j : ℕ, min ((1 : ℝ) ^ 2) (((2 : ℝ) ^ j) ^ 2)⁻¹ = (((2 : ℝ) ^ j) ^ 2)⁻¹ :=
    fun j => by
      rw [one_pow]
      exact min_eq_right (inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_pow₀ (by norm_num))))
  have hAb : ∀ p, |A p| ≤ 65536 * separatedBandMajorant θ 1 p := by
    intro p
    by_cases hp : p ∈ S
    · simp only [hA_def, Set.indicator_of_mem hp]
      refine le_mul_separatedBandMajorant hθ hθ₁ (by norm_num) hp.2.2
        (fun h => rhoEpsBandPairIntegral_eq_zero_of_lt hχ (hpow _) h ht) (fun _ => ?_)
      rw [hmin1]
      exact (abs_rhoEpsBandPairIntegral_le hρ hχ (hpow _) (hpow _) ht).trans_eq (by ring)
    · simp only [hA_def, Set.indicator_of_notMem hp, abs_zero]
      exact mul_nonneg (by norm_num) (separatedBandMajorant_nonneg θ 1 p)
  have hBb : ∀ p, |B p| ≤ 65536 * separatedBandMajorant θ 1 p := by
    intro p
    by_cases hp : p ∈ S
    · simp only [hB_def, Set.indicator_of_mem hp]
      refine le_mul_separatedBandMajorant hθ hθ₁ (by norm_num) hp.2.2
        (fun h => primitiveBandPairIntegral_eq_zero_of_lt hχ (hpow _) h ht) (fun _ => ?_)
      rw [hmin1]
      exact (abs_primitiveBandPairIntegral_le hχ (hpow _) (hpow _) ht).trans_eq (by ring)
    · simp only [hB_def, Set.indicator_of_notMem hp, abs_zero]
      exact mul_nonneg (by norm_num) (separatedBandMajorant_nonneg θ 1 p)
  have hDb : ∀ p, |A p - B p| ≤ (32 + 16 * 96 ^ 2) * 4096 * separatedBandMajorant θ ε p := by
    intro p
    by_cases hp : p ∈ S
    · simp only [hA_def, hB_def, Set.indicator_of_mem hp]
      refine le_mul_separatedBandMajorant hθ hθ₁ (by norm_num) hp.2.2 (fun h => ?_)
        (fun h => (abs_bandPairIntegral_sub_le hρ hχ hε (hpow _) (hpow _) h ht).trans_eq
          (by ring))
      rw [rhoEpsBandPairIntegral_eq_zero_of_lt hχ (hpow _) h ht,
        primitiveBandPairIntegral_eq_zero_of_lt hχ (hpow _) h ht, sub_zero]
    · simp only [hA_def, hB_def, Set.indicator_of_notMem hp, sub_zero, abs_zero]
      exact mul_nonneg (by norm_num) (separatedBandMajorant_nonneg θ ε p)
  have hSum1 : Summable (separatedBandMajorant θ 1) :=
    summable_of_sum_le (fun p => separatedBandMajorant_nonneg θ 1 p) (fun u => hMaj one_pos u)
  have hA : Summable A := (hSum1.mul_left 65536).of_norm_bounded fun p => by
    rw [Real.norm_eq_abs]; exact hAb p
  have hB : Summable B := (hSum1.mul_left 65536).of_norm_bounded fun p => by
    rw [Real.norm_eq_abs]; exact hBb p
  have hOne : (∑' p, separatedBandMajorant θ 1 p) ≤ M :=
    hSum1.tsum_le_of_sum_le (fun u => by simpa only [Real.one_rpow, mul_one] using hMaj one_pos u)
  have hSumε : Summable (separatedBandMajorant θ ε) :=
    summable_of_sum_le (fun p => separatedBandMajorant_nonneg θ ε p) (hMaj hε)
  have hSmall : (∑' p, separatedBandMajorant θ ε p) ≤ M * ε ^ (2 * θ) :=
    hSumε.tsum_le_of_sum_le (hMaj hε)
  refine ⟨hA, hB, ?_, ?_⟩
  · exact (abs_tsum_le_of_mul_majorant hSum1 hOne (by norm_num) hBb).trans (le_max_left _ _)
  · rw [← hA.tsum_sub hB]
    calc
      |∑' p, (A p - B p)| ≤ (32 + 16 * 96 ^ 2) * 4096 * (M * ε ^ (2 * θ)) :=
        abs_tsum_le_of_mul_majorant hSumε hSmall (by norm_num) hDb
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hε.le _)

/-- The sum of the regularized two-sided separated-band terms. -/
@[expose] noncomputable def separatedBandMollifiedSum (ρ χ : ℝ → ℝ)
    (θ ε : ℝ) (n₀ : ℕ) (t : ℝ) : ℝ :=
  ∑' p, (separatedBandIndex θ n₀).indicator (fun p =>
    rhoEpsBandPairIntegral ρ χ ε ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) t) p

/-- The limiting correction `C₂` for the separated time bands (TeX line 11888). -/
@[expose] noncomputable def separatedBandCorrection (χ : ℝ → ℝ)
    (θ : ℝ) (n₀ : ℕ) (t : ℝ) : ℝ :=
  (8 * Real.pi)⁻¹ * ∑' p, (separatedBandIndex θ n₀).indicator (fun p =>
    primitiveBandPairIntegral χ ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) t) p

private theorem continuous_rhoEpsBandPairIntegral {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : χ ∈ dyadicCutoffClass) (ε K : ℝ) {L : ℝ} (hL : 0 < L) :
    Continuous (rhoEpsBandPairIntegral ρ χ ε K L) := by
  have h := intervalIntegral.continuous_primitive (μ := volume)
    (fun a b => intervalIntegrable_mul_dyadicCutoffN_inv_sq hχ
      ((continuous_rhoEpsDyadicCutoffConv hρ hχ ε K).mul (continuous_rhoEps_of_mem hρ ε)) hL a b) 0
  change Continuous (fun t : ℝ => ∫ s in (0 : ℝ)..t,
    rhoEpsDyadicCutoffConv ρ ε χ K s * (rhoEps ρ ε s * dyadicCutoffN χ L s) * (s ^ 2)⁻¹)
  simpa only [Pi.mul_apply, mul_assoc] using h

private theorem continuous_primitiveBandPairIntegral {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (K : ℝ) {L : ℝ} (hL : 0 < L) : Continuous (primitiveBandPairIntegral χ K L) :=
  intervalIntegral.continuous_primitive
    (fun a b => intervalIntegrable_mul_dyadicCutoffN_inv_sq hχ
      (continuous_dyadicCutoffPrimitive hχ K) hL a b) 0

private theorem measurable_separatedBandMollifiedSum {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : χ ∈ dyadicCutoffClass) (θ ε : ℝ) (n₀ : ℕ) :
    Measurable (separatedBandMollifiedSum ρ χ θ ε n₀) := by
  classical
  unfold separatedBandMollifiedSum
  refine Measurable.tsum fun p => ?_
  by_cases hp : p ∈ separatedBandIndex θ n₀
  · simpa only [Set.indicator_of_mem hp] using
      (continuous_rhoEpsBandPairIntegral hρ hχ ε ((2 : ℝ) ^ p.1)
        (show 0 < (2 : ℝ) ^ p.2 by positivity)).measurable
  · simp only [Set.indicator_of_notMem hp]
    exact measurable_const

private theorem measurable_separatedBandCorrection {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (θ : ℝ) (n₀ : ℕ) : Measurable (separatedBandCorrection χ θ n₀) := by
  classical
  unfold separatedBandCorrection
  refine measurable_const.mul (Measurable.tsum fun p => ?_)
  by_cases hp : p ∈ separatedBandIndex θ n₀
  · simpa only [Set.indicator_of_mem hp] using
      (continuous_primitiveBandPairIntegral hχ ((2 : ℝ) ^ p.1)
        (show 0 < (2 : ℝ) ^ p.2 by positivity)).measurable
  · simp only [Set.indicator_of_notMem hp]
    exact measurable_const

/-- The separated-band error in the source's time supremum norm, with a bounded
limiting correction independent of the mollifier. -/
theorem exists_eLpNorm_separatedBandMollifiedSum_sub_le {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass → χ ∈ dyadicCutoffClass →
      ∀ {ε : ℝ}, 0 < ε → ∀ n₀ : ℕ,
        MemLp (separatedBandCorrection χ θ n₀) ⊤ (volume.restrict (Ici 0)) ∧
        eLpNorm (fun t => separatedBandMollifiedSum ρ χ θ ε n₀ t -
          8 * Real.pi * separatedBandCorrection χ θ n₀ t) ⊤ (volume.restrict (Ici 0)) ≤
            ENNReal.ofReal (C * ε ^ (2 * θ)) := by
  obtain ⟨C, hC, hSum⟩ := exists_separatedBand_tsum_sub_le hθ hθ₁
  refine ⟨C, hC, ?_⟩
  intro ρ χ hρ hχ ε hε n₀
  have hπ : 0 < 8 * Real.pi := by positivity
  have hMeas := measurable_separatedBandCorrection hχ θ n₀
  have hMeasError : Measurable (fun t => separatedBandMollifiedSum ρ χ θ ε n₀ t -
      8 * Real.pi * separatedBandCorrection χ θ n₀ t) :=
    (measurable_separatedBandMollifiedSum hρ hχ θ ε n₀).sub (measurable_const.mul hMeas)
  have hBound : eLpNorm (separatedBandCorrection χ θ n₀) ⊤
      (volume.restrict (Ici 0)) ≤ ENNReal.ofReal ((8 * Real.pi)⁻¹ * C) := by
    rw [eLpNorm_exponent_top hMeas.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [Real.norm_eq_abs, separatedBandCorrection, abs_mul, abs_of_nonneg (inv_nonneg.2 hπ.le)]
    exact mul_le_mul_of_nonneg_left (hSum hρ hχ hε n₀ ht).2.2.1 (inv_nonneg.2 hπ.le)
  refine ⟨memLp_iff.mpr (hBound.trans_lt ENNReal.ofReal_lt_top), ?_⟩
  rw [eLpNorm_exponent_top hMeasError.aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  simp only [Real.norm_eq_abs, separatedBandMollifiedSum, separatedBandCorrection,
    ← mul_assoc, mul_inv_cancel₀ hπ.ne', one_mul]
  exact (hSum hρ hχ hε n₀ ht).2.2.2

/-! ### Dyadic pair sums with a decaying time weight -/

private theorem le_of_dyadicCutoffN_ne_zero {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {L s : ℝ} (hL : 0 < L) (h : dyadicCutoffN χ L s ≠ 0) : s ≤ 16 * (L ^ 2)⁻¹ :=
  le_of_not_gt fun hlt => h (dyadicCutoffN_eq_zero_of_gt hχ hL hlt)

private theorem abs_integral_mul_dyadicCutoffN_le {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {G : ℝ → ℝ} {L M t : ℝ} (hL : 0 < L) (hM : 0 ≤ M) (ht : 0 ≤ t)
    (hG : ∀ s ∈ Ioc (0 : ℝ) t, dyadicCutoffN χ L s ≠ 0 → |G s| ≤ M) :
    |∫ s in (0 : ℝ)..t, G s * dyadicCutoffN χ L s| ≤ M * (16 * (L ^ 2)⁻¹) := by
  have hdom : ∀ s ∈ Ioc (0 : ℝ) t,
      ‖G s * dyadicCutoffN χ L s‖ ≤ M * dyadicCutoffN χ L s := by
    intro s hs
    have hχs := dyadicCutoffN_mem_Icc hχ L s
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hχs.1]
    by_cases h0 : dyadicCutoffN χ L s = 0
    · rw [h0, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (hG s hs h0) hχs.1
  have h := intervalIntegral.norm_integral_le_of_norm_le ht (ae_of_all volume hdom)
    ((continuous_const.mul (continuous_dyadicCutoffN hχ L)).intervalIntegrable 0 t)
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hM)
  exact (le_abs_self (dyadicCutoffPrimitive χ L t)).trans (abs_dyadicCutoffPrimitive_le hχ hL ht)

private theorem abs_weight_le_on_dyadicCutoff_support {χ w : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {Cw L t s : ℝ} (hCw : 0 ≤ Cw) (hw : ∀ r, 0 < r → r ≤ 1 / 2 → |w r| ≤ Cw * r ^ 10)
    (hL : 0 < L) (ht1 : t ≤ 1 / 2) (hs : s ∈ Ioc (0 : ℝ) t) (h0 : dyadicCutoffN χ L s ≠ 0) :
    |w s| ≤ Cw * (16 * (L ^ 2)⁻¹) ^ 10 :=
  (hw s hs.1 (hs.2.trans ht1)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hs.1.le (le_of_dyadicCutoffN_ne_zero hχ hL h0) 10) hCw)

theorem intervalIntegrable_mul_dyadicCutoffN_weight {χ w A : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass)
    {Cw L t : ℝ} (hA : Continuous A) (hwc : ContinuousOn w (Ioi 0))
    (hw : ∀ r, 0 < r → r ≤ 1 / 2 → |w r| ≤ Cw * r ^ 10) (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    IntervalIntegrable (fun s => A s * dyadicCutoffN χ L s * w s) volume 0 t := by
  have hc : ContinuousOn (fun s => A s * dyadicCutoffN χ L s * w s) (Ioc 0 t) :=
    (hA.mul (continuous_dyadicCutoffN hχ L)).continuousOn.mul
      (hwc.mono Ioc_subset_Ioi_self)
  have hg : IntervalIntegrable (fun s => |A s| * (Cw * s ^ 10)) volume 0 t :=
    (hA.abs.mul (continuous_const.mul (continuous_id.pow 10))).intervalIntegrable 0 t
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at hg ⊢
  refine hg.mono' (hc.aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hχs := dyadicCutoffN_mem_Icc hχ L s
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hχs.1]
  calc |A s| * dyadicCutoffN χ L s * |w s| ≤ |A s| * 1 * (Cw * s ^ 10) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hχs.2 (abs_nonneg _))
          (hw s hs.1 (hs.2.trans ht1)) (abs_nonneg _) (mul_nonneg (abs_nonneg _) zero_le_one)
    _ = |A s| * (Cw * s ^ 10) := by rw [mul_one]

/-- Time continuity of a dyadic pair primitive with a decaying multiplier. -/
theorem continuousOn_weightedDyadicCutoffPrimitive {χ w A : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) {Cw L T : ℝ}
    (hA : Continuous A) (hwc : ContinuousOn w (Ioi 0))
    (hw : ∀ r, 0 < r → r ≤ 1 / 2 → |w r| ≤ Cw * r ^ 10)
    (hT : 0 ≤ T) (hT₁ : T ≤ 1 / 2) :
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, A s * dyadicCutoffN χ L s * w s) (Icc 0 T) := by
  rw [← uIcc_of_le hT]
  exact intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_mul_dyadicCutoffN_weight hχ hA hwc hw hT hT₁) left_mem_uIcc

private theorem min_le_rpow_mul_rpow {a b ν : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) : min a b ≤ a ^ ν * b ^ (1 - ν) := by
  have hm : 0 ≤ min a b := le_min ha hb
  have h1 : ν + (1 - ν) = 1 := by ring
  calc min a b = (min a b) ^ ν * (min a b) ^ (1 - ν) := by
        rw [← Real.rpow_add' hm (by rw [h1]; norm_num), h1, Real.rpow_one]
    _ ≤ a ^ ν * b ^ (1 - ν) :=
        mul_le_mul (Real.rpow_le_rpow hm (min_le_left a b) hν0)
          (Real.rpow_le_rpow hm (min_le_right a b) (by linarith))
          (Real.rpow_nonneg hm _) (Real.rpow_nonneg ha _)

private theorem sq_rpow_eq_rpow_two_mul {ε ν : ℝ} (hε : 0 < ε) : (ε ^ 2) ^ ν = ε ^ (2 * ν) := by
  rw [Real.rpow_mul hε.le, Real.rpow_two]

private theorem min_one_two_sq_le_two_rpow {ε ν : ℝ} (hε : 0 < ε) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    min 1 (2 * ε ^ 2) ≤ 2 * ε ^ (2 * ν) := by
  have h := min_le_rpow_mul_rpow (by positivity : (0 : ℝ) ≤ 2 * ε ^ 2) zero_le_one hν0 hν1
  rw [Real.one_rpow, mul_one, Real.mul_rpow (by norm_num) (sq_nonneg ε),
    sq_rpow_eq_rpow_two_mul hε] at h
  have h2 : (2 : ℝ) ^ ν ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hν1
  rw [min_comm]
  exact h.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hε.le _))

/-! ### Single-pair bounds for a general weight `w` -/

private theorem abs_weightedRhoEpsBandPairIntegral_le {ρ χ w : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : χ ∈ dyadicCutoffClass) {Cw ε K L t : ℝ} (hCw : 0 ≤ Cw)
    (hw : ∀ r, 0 < r → r ≤ 1 / 2 → |w r| ≤ Cw * r ^ 10) (hK : 0 < K) (hL : 0 < L)
    (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    |∫ s in (0 : ℝ)..t,
        rhoEpsDyadicCutoffConv ρ ε χ K s * (rhoEps ρ ε s * dyadicCutoffN χ L s) * w s| ≤
      16 * (K ^ 2)⁻¹ * (Cw * (16 * (L ^ 2)⁻¹) ^ 10) * (16 * (L ^ 2)⁻¹) := by
  rw [intervalIntegral.integral_congr (g := fun s =>
      (rhoEpsDyadicCutoffConv ρ ε χ K s * rhoEps ρ ε s * w s) * dyadicCutoffN χ L s)
      fun s _ => by ring]
  refine abs_integral_mul_dyadicCutoffN_le hχ hL (by positivity) ht fun s hs h0 => ?_
  have hr := rhoEps_mem_Icc_of_nonneg_lag hρ (ε := ε) hs.1.le
  rw [abs_mul, abs_mul, abs_of_nonneg hr.1]
  calc _ ≤ 16 * (K ^ 2)⁻¹ * 1 * (Cw * (16 * (L ^ 2)⁻¹) ^ 10) :=
        mul_le_mul (mul_le_mul (abs_rhoEpsDyadicCutoffConv_le hρ hχ hK hs.1.le) hr.2 hr.1
            (by positivity))
          (abs_weight_le_on_dyadicCutoff_support hχ hCw hw hL ht1 hs h0)
          (abs_nonneg _) (by positivity)
    _ = _ := by ring

private theorem abs_weightedPrimitiveBandPairIntegral_le {χ w : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {Cw K L t : ℝ} (hCw : 0 ≤ Cw) (hw : ∀ r, 0 < r → r ≤ 1 / 2 → |w r| ≤ Cw * r ^ 10)
    (hK : 0 < K) (hL : 0 < L) (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    |∫ s in (0 : ℝ)..t, dyadicCutoffPrimitive χ K s * dyadicCutoffN χ L s * w s| ≤
      16 * (K ^ 2)⁻¹ * (Cw * (16 * (L ^ 2)⁻¹) ^ 10) * (16 * (L ^ 2)⁻¹) := by
  rw [intervalIntegral.integral_congr (g := fun s =>
      (dyadicCutoffPrimitive χ K s * w s) * dyadicCutoffN χ L s) fun s _ => by ring]
  refine abs_integral_mul_dyadicCutoffN_le hχ hL (by positivity) ht fun s hs h0 => ?_
  rw [abs_mul]
  exact mul_le_mul (abs_dyadicCutoffPrimitive_le hχ hK hs.1.le)
    (abs_weight_le_on_dyadicCutoff_support hχ hCw hw hL ht1 hs h0) (abs_nonneg _) (by positivity)

private theorem abs_weightedBandPairIntegral_sub_le {ρ χ w : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : χ ∈ dyadicCutoffClass) {Cw ε K L t : ℝ} (hCw : 0 ≤ Cw)
    (hwc : ContinuousOn w (Ioi 0)) (hw : ∀ r, 0 < r → r ≤ 1 / 2 → |w r| ≤ Cw * r ^ 10)
    (hε : 0 < ε) (hK : 0 < K) (hL : 0 < L) (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    |(∫ s in (0 : ℝ)..t,
          rhoEpsDyadicCutoffConv ρ ε χ K s * (rhoEps ρ ε s * dyadicCutoffN χ L s) * w s) -
        ∫ s in (0 : ℝ)..t, dyadicCutoffPrimitive χ K s * dyadicCutoffN χ L s * w s| ≤
      (32 * min (ε ^ 2) ((K ^ 2)⁻¹) * (Cw * (16 * (L ^ 2)⁻¹) ^ 10) +
        16 * (K ^ 2)⁻¹ * (Cw * min 1 (2 * ε ^ 2) * (16 * (L ^ 2)⁻¹) ^ 9)) *
        (16 * (L ^ 2)⁻¹) := by
  have hC := continuous_rhoEpsDyadicCutoffConv hρ hχ ε K
  have hP := continuous_dyadicCutoffPrimitive hχ K
  have hR := continuous_rhoEps_of_mem hρ ε
  have hfA : IntervalIntegrable (fun s => rhoEpsDyadicCutoffConv ρ ε χ K s *
      (rhoEps ρ ε s * dyadicCutoffN χ L s) * w s) volume 0 t := by
    simpa only [Pi.mul_apply, mul_assoc] using
      intervalIntegrable_mul_dyadicCutoffN_weight hχ (L := L) (hC.mul hR) hwc hw ht ht1
  have hfB := intervalIntegrable_mul_dyadicCutoffN_weight hχ (L := L) hP hwc hw ht ht1
  rw [← intervalIntegral.integral_sub hfA hfB,
    intervalIntegral.integral_congr (g := fun s =>
      ((rhoEpsDyadicCutoffConv ρ ε χ K s * rhoEps ρ ε s - dyadicCutoffPrimitive χ K s) * w s) *
        dyadicCutoffN χ L s) fun s _ => by ring]
  refine abs_integral_mul_dyadicCutoffN_le hχ hL (by positivity) ht fun s hs h0 => ?_
  have hs0 : 0 ≤ s := hs.1.le
  have hr := rhoEps_mem_Icc_of_nonneg_lag hρ (ε := ε) hs0
  have hwL := abs_weight_le_on_dyadicCutoff_support hχ hCw hw hL ht1 hs h0
  have hD := abs_rhoEpsDyadicCutoffConv_sub_primitive_le hρ hχ hε hK hs0
  have hPb := abs_dyadicCutoffPrimitive_le hχ hK hs0
  have hsupp := le_of_dyadicCutoffN_ne_zero hχ hL h0
  have hRw : |rhoEps ρ ε s - 1| * |w s| ≤
      Cw * min 1 (2 * ε ^ 2) * (16 * (L ^ 2)⁻¹) ^ 9 := by
    rcases le_or_gt (2 * ε ^ 2) s with hbig | hsmall
    · rw [rhoEps_eq_one_of_two_sq_le_lag hρ hε hbig, sub_self, abs_zero, zero_mul]
      positivity
    · have h1 : |rhoEps ρ ε s - 1| ≤ 1 := abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hmin : s ≤ min 1 (2 * ε ^ 2) := le_min (by linarith [hs.2]) hsmall.le
      calc |rhoEps ρ ε s - 1| * |w s| ≤ 1 * (Cw * s ^ 10) :=
            mul_le_mul h1 (hw s hs.1 (hs.2.trans ht1)) (abs_nonneg _) zero_le_one
        _ = Cw * s * s ^ 9 := by ring
        _ ≤ Cw * min 1 (2 * ε ^ 2) * (16 * (L ^ 2)⁻¹) ^ 9 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hmin hCw)
              (pow_le_pow_left₀ hs0 hsupp 9) (by positivity) (by positivity)
  have hsplit : rhoEpsDyadicCutoffConv ρ ε χ K s * rhoEps ρ ε s - dyadicCutoffPrimitive χ K s =
      (rhoEpsDyadicCutoffConv ρ ε χ K s - dyadicCutoffPrimitive χ K s) * rhoEps ρ ε s +
        dyadicCutoffPrimitive χ K s * (rhoEps ρ ε s - 1) := by ring
  rw [hsplit, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul, abs_of_nonneg hr.1]
    exact mul_le_mul ((mul_le_mul hD hr.2 hr.1 (by positivity)).trans_eq (mul_one _)) hwL
      (abs_nonneg _) (by positivity)
  · rw [abs_mul, abs_mul]
    calc |dyadicCutoffPrimitive χ K s| * |rhoEps ρ ε s - 1| * |w s|
        = |dyadicCutoffPrimitive χ K s| * (|rhoEps ρ ε s - 1| * |w s|) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul hPb hRw (by positivity) (by positivity)

/-! ### The dyadic majorant -/

/-- `(K⁻²)^{1-ν} (16 L⁻²)^{10}` with `K = 2^j`, `L = 2^k`. -/
private noncomputable def decayingBandMajorant (ν : ℝ) (p : ℕ × ℕ) : ℝ :=
  ((((2 : ℝ) ^ p.1) ^ 2)⁻¹) ^ (1 - ν) * (16 * (((2 : ℝ) ^ p.2) ^ 2)⁻¹) ^ 10

private theorem decayingBandMajorant_nonneg (ν : ℝ) (p : ℕ × ℕ) :
    0 ≤ decayingBandMajorant ν p := by
  unfold decayingBandMajorant; positivity

private theorem summable_decayingBandMajorant {ν : ℝ} (hν₁ : ν < 1) :
    Summable (decayingBandMajorant ν) := by
  have h4 (n : ℕ) : (((2 : ℝ) ^ n) ^ 2)⁻¹ = ((4 : ℝ)⁻¹) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, inv_pow]; norm_num
  have hx : (0 : ℝ) ≤ (4 : ℝ)⁻¹ := by norm_num
  have h1 : Summable fun j : ℕ => ((((2 : ℝ) ^ j) ^ 2)⁻¹) ^ (1 - ν) := by
    refine (summable_geometric_of_lt_one (Real.rpow_nonneg hx _)
      (Real.rpow_lt_one hx (by norm_num) (sub_pos.mpr hν₁))).congr fun j => ?_
    rw [h4, ← Real.rpow_natCast ((4 : ℝ)⁻¹ ^ (1 - ν)) j, ← Real.rpow_natCast ((4 : ℝ)⁻¹) j,
      ← Real.rpow_mul hx, ← Real.rpow_mul hx, mul_comm]
  have h2 : Summable fun k : ℕ => (16 * (((2 : ℝ) ^ k) ^ 2)⁻¹) ^ 10 := by
    refine ((summable_geometric_of_lt_one (pow_nonneg hx 10) (by norm_num)).mul_left
      ((16 : ℝ) ^ 10)).congr fun k => ?_
    rw [h4, mul_pow, pow_right_comm]
  exact h1.mul_of_nonneg h2 (fun j => Real.rpow_nonneg (by positivity) _)
    (fun k => pow_nonneg (by positivity) _)

private theorem dyadic_inv_sq_le_rpow {ν : ℝ} (hν0 : 0 ≤ ν) (j : ℕ) :
    (((2 : ℝ) ^ j) ^ 2)⁻¹ ≤ ((((2 : ℝ) ^ j) ^ 2)⁻¹) ^ (1 - ν) := by
  have h0 : 0 < (((2 : ℝ) ^ j) ^ 2)⁻¹ := by positivity
  have h1 : (((2 : ℝ) ^ j) ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_pow₀ (by norm_num)))
  calc _ = ((((2 : ℝ) ^ j) ^ 2)⁻¹) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge h0 h1 (by linarith)

private theorem dyadic_cutoff_scale_le_sixteen (k : ℕ) : 16 * (((2 : ℝ) ^ k) ^ 2)⁻¹ ≤ 16 := by
  have h1 : (((2 : ℝ) ^ k) ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_pow₀ (by norm_num)))
  linarith

private theorem weightedBandPair_bound_le_majorant {Cw ν : ℝ}
    (hCw : 0 ≤ Cw) (hν0 : 0 ≤ ν) (p : ℕ × ℕ) :
    16 * (((2 : ℝ) ^ p.1) ^ 2)⁻¹ * (Cw * (16 * (((2 : ℝ) ^ p.2) ^ 2)⁻¹) ^ 10) *
        (16 * (((2 : ℝ) ^ p.2) ^ 2)⁻¹) ≤ 256 * Cw * decayingBandMajorant ν p := by
  have hk := dyadic_inv_sq_le_rpow hν0 p.1
  have hl := dyadic_cutoff_scale_le_sixteen p.2
  have ha : 0 ≤ (((2 : ℝ) ^ p.1) ^ 2)⁻¹ := by positivity
  have hl0 : 0 ≤ 16 * (((2 : ℝ) ^ p.2) ^ 2)⁻¹ := by positivity
  have hb0 : 0 ≤ ((((2 : ℝ) ^ p.1) ^ 2)⁻¹) ^ (1 - ν) := Real.rpow_nonneg ha _
  unfold decayingBandMajorant
  generalize ((((2 : ℝ) ^ p.1) ^ 2)⁻¹) ^ (1 - ν) = b at hk hb0 ⊢
  generalize (((2 : ℝ) ^ p.1) ^ 2)⁻¹ = a at hk ha ⊢
  generalize 16 * (((2 : ℝ) ^ p.2) ^ 2)⁻¹ = l at hl hl0 ⊢
  calc 16 * a * (Cw * l ^ 10) * l = 16 * Cw * l ^ 10 * (a * l) := by ring
    _ ≤ 16 * Cw * l ^ 10 * (b * 16) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hk hl hl0 hb0) (by positivity)
    _ = 256 * Cw * (b * l ^ 10) := by ring

private theorem weightedBandPair_sub_bound_le_majorant {Cw ν ε : ℝ} (hCw : 0 ≤ Cw) (hν0 : 0 ≤ ν)
    (hν1 : ν ≤ 1) (hε : 0 < ε) (p : ℕ × ℕ) :
    (32 * min (ε ^ 2) ((((2 : ℝ) ^ p.1) ^ 2)⁻¹) * (Cw * (16 * (((2 : ℝ) ^ p.2) ^ 2)⁻¹) ^ 10) +
        16 * (((2 : ℝ) ^ p.1) ^ 2)⁻¹ *
          (Cw * min 1 (2 * ε ^ 2) * (16 * (((2 : ℝ) ^ p.2) ^ 2)⁻¹) ^ 9)) *
        (16 * (((2 : ℝ) ^ p.2) ^ 2)⁻¹) ≤
      544 * Cw * ε ^ (2 * ν) * decayingBandMajorant ν p := by
  have hk := dyadic_inv_sq_le_rpow hν0 p.1
  have hl := dyadic_cutoff_scale_le_sixteen p.2
  have ha : 0 ≤ (((2 : ℝ) ^ p.1) ^ 2)⁻¹ := by positivity
  have hl0 : 0 ≤ 16 * (((2 : ℝ) ^ p.2) ^ 2)⁻¹ := by positivity
  have hb0 : 0 ≤ ((((2 : ℝ) ^ p.1) ^ 2)⁻¹) ^ (1 - ν) := Real.rpow_nonneg ha _
  have hm1 := min_le_rpow_mul_rpow (sq_nonneg ε) ha hν0 hν1
  rw [sq_rpow_eq_rpow_two_mul hε] at hm1
  have hm2 := min_one_two_sq_le_two_rpow hε hν0 hν1
  have hm20 : 0 ≤ min 1 (2 * ε ^ 2) := by positivity
  have hE0 : 0 ≤ ε ^ (2 * ν) := Real.rpow_nonneg hε.le _
  unfold decayingBandMajorant
  generalize ((((2 : ℝ) ^ p.1) ^ 2)⁻¹) ^ (1 - ν) = b at hk hb0 hm1 ⊢
  generalize min (ε ^ 2) ((((2 : ℝ) ^ p.1) ^ 2)⁻¹) = m1 at hm1 ⊢
  generalize (((2 : ℝ) ^ p.1) ^ 2)⁻¹ = a at hk ha ⊢
  generalize 16 * (((2 : ℝ) ^ p.2) ^ 2)⁻¹ = l at hl hl0 ⊢
  generalize min 1 (2 * ε ^ 2) = m2 at hm2 hm20 ⊢
  generalize ε ^ (2 * ν) = E at hm1 hm2 hE0 ⊢
  calc (32 * m1 * (Cw * l ^ 10) + 16 * a * (Cw * m2 * l ^ 9)) * l
      = 32 * Cw * l ^ 10 * (m1 * l) + 16 * Cw * l ^ 10 * (a * m2) := by ring
    _ ≤ 32 * Cw * l ^ 10 * (E * b * 16) + 16 * Cw * l ^ 10 * (b * (2 * E)) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (mul_le_mul hm1 hl hl0 (by positivity)) (by positivity))
          (mul_le_mul_of_nonneg_left (mul_le_mul hk hm2 hm20 hb0) (by positivity))
    _ = 544 * Cw * E * (b * l ^ 10) := by ring

/-! ### Summation -/

private theorem abs_indicator_le_bandMajorant {S : Set (ℕ × ℕ)} {f g : ℕ × ℕ → ℝ}
    (hg : ∀ p, 0 ≤ g p) (hf : ∀ p, |f p| ≤ g p) : ∀ p, |S.indicator f p| ≤ g p := by
  intro p
  by_cases hp : p ∈ S
  · rw [Set.indicator_of_mem hp]; exact hf p
  · rw [Set.indicator_of_notMem hp, abs_zero]; exact hg p

private theorem abs_indicator_sub_le_bandMajorant {S : Set (ℕ × ℕ)} {A B g : ℕ × ℕ → ℝ}
    (hg : ∀ p, 0 ≤ g p) (hf : ∀ p, |A p - B p| ≤ g p) :
    ∀ p, |S.indicator A p - S.indicator B p| ≤ g p := by
  intro p
  by_cases hp : p ∈ S
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]; exact hf p
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, sub_zero, abs_zero]
    exact hg p

/-- For a weight `w` continuous on `(0, ∞)` with `|w r| ≤ C_w r¹⁰` on `(0, 1/2]`, both dyadic
families over any set of index pairs are summable, the limit is bounded, and the difference is
`≤ C ε^{2ν}`, where `C` depends only on `ν` and `C_w`. -/
theorem exists_weightedBand_tsum_sub_le {ν : ℝ} (hν0 : 0 ≤ ν) (hν₁ : ν < 1)
    {Cw : ℝ} (hCw : 0 ≤ Cw) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : ℝ → ℝ}, ContinuousOn w (Ioi 0) →
      (∀ r, 0 < r → r ≤ 1 / 2 → |w r| ≤ Cw * r ^ 10) →
      ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass → χ ∈ dyadicCutoffClass →
      ∀ {ε : ℝ}, 0 < ε → ∀ (S : Set (ℕ × ℕ)) {t : ℝ}, 0 ≤ t → t ≤ 1 / 2 →
        Summable (S.indicator fun p => ∫ s in (0 : ℝ)..t,
          rhoEpsDyadicCutoffConv ρ ε χ ((2 : ℝ) ^ p.1) s *
            (rhoEps ρ ε s * dyadicCutoffN χ ((2 : ℝ) ^ p.2) s) * w s) ∧
        Summable (S.indicator fun p => ∫ s in (0 : ℝ)..t,
          dyadicCutoffPrimitive χ ((2 : ℝ) ^ p.1) s * dyadicCutoffN χ ((2 : ℝ) ^ p.2) s * w s) ∧
        |∑' p, S.indicator (fun p => ∫ s in (0 : ℝ)..t,
          dyadicCutoffPrimitive χ ((2 : ℝ) ^ p.1) s * dyadicCutoffN χ ((2 : ℝ) ^ p.2) s *
            w s) p| ≤ C ∧
        |(∑' p, S.indicator (fun p => ∫ s in (0 : ℝ)..t,
            rhoEpsDyadicCutoffConv ρ ε χ ((2 : ℝ) ^ p.1) s *
              (rhoEps ρ ε s * dyadicCutoffN χ ((2 : ℝ) ^ p.2) s) * w s) p) -
          ∑' p, S.indicator (fun p => ∫ s in (0 : ℝ)..t,
            dyadicCutoffPrimitive χ ((2 : ℝ) ^ p.1) s * dyadicCutoffN χ ((2 : ℝ) ^ p.2) s *
              w s) p| ≤ C * ε ^ (2 * ν) := by
  classical
  have hm := summable_decayingBandMajorant (ν := ν) hν₁
  set M := ∑' p, decayingBandMajorant ν p with hM_def
  have hM0 : 0 ≤ M := tsum_nonneg (decayingBandMajorant_nonneg ν)
  have hCM : Cw * M ≤ (Cw + 1) * (M + 1) :=
    mul_le_mul (by linarith) (by linarith) hM0 (by linarith)
  refine ⟨544 * (Cw + 1) * (M + 1),
    mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith), ?_⟩
  intro w hwc hw ρ χ hρ hχ ε hε S t ht ht1
  set A : ℕ × ℕ → ℝ := fun p => ∫ s in (0 : ℝ)..t,
    rhoEpsDyadicCutoffConv ρ ε χ ((2 : ℝ) ^ p.1) s *
      (rhoEps ρ ε s * dyadicCutoffN χ ((2 : ℝ) ^ p.2) s) * w s with hA_def
  set B : ℕ × ℕ → ℝ := fun p => ∫ s in (0 : ℝ)..t,
    dyadicCutoffPrimitive χ ((2 : ℝ) ^ p.1) s * dyadicCutoffN χ ((2 : ℝ) ^ p.2) s *
      w s with hB_def
  have hpow : ∀ j : ℕ, (0 : ℝ) < (2 : ℝ) ^ j := fun j => by positivity
  have hg0 : ∀ p, 0 ≤ 256 * Cw * decayingBandMajorant ν p := fun p =>
    mul_nonneg (by positivity) (decayingBandMajorant_nonneg ν p)
  have hgε : ∀ p, 0 ≤ 544 * Cw * ε ^ (2 * ν) * decayingBandMajorant ν p := fun p =>
    mul_nonneg (by positivity) (decayingBandMajorant_nonneg ν p)
  have hAb : ∀ p, |A p| ≤ 256 * Cw * decayingBandMajorant ν p := fun p =>
    (abs_weightedRhoEpsBandPairIntegral_le hρ hχ (ε := ε) (K := (2 : ℝ) ^ p.1) (L := (2 : ℝ) ^ p.2)
      hCw hw (hpow _) (hpow _) ht ht1).trans (weightedBandPair_bound_le_majorant hCw hν0 p)
  have hBb : ∀ p, |B p| ≤ 256 * Cw * decayingBandMajorant ν p := fun p =>
    (abs_weightedPrimitiveBandPairIntegral_le hχ (K := (2 : ℝ) ^ p.1) (L := (2 : ℝ) ^ p.2) hCw hw
      (hpow _) (hpow _) ht ht1).trans (weightedBandPair_bound_le_majorant hCw hν0 p)
  have hDb : ∀ p, |A p - B p| ≤ 544 * Cw * ε ^ (2 * ν) * decayingBandMajorant ν p := fun p =>
    (abs_weightedBandPairIntegral_sub_le hρ hχ (K := (2 : ℝ) ^ p.1) (L := (2 : ℝ) ^ p.2)
      hCw hwc hw hε (hpow _) (hpow _) ht ht1).trans
      (weightedBandPair_sub_bound_le_majorant hCw hν0 hν₁.le hε p)
  have hASb := abs_indicator_le_bandMajorant (S := S) hg0 hAb
  have hBSb := abs_indicator_le_bandMajorant (S := S) hg0 hBb
  have hSA : Summable (S.indicator A) := (hm.mul_left (256 * Cw)).of_norm_bounded fun p => by
    rw [Real.norm_eq_abs]; exact hASb p
  have hSB : Summable (S.indicator B) := (hm.mul_left (256 * Cw)).of_norm_bounded fun p => by
    rw [Real.norm_eq_abs]; exact hBSb p
  refine ⟨hSA, hSB, ?_, ?_⟩
  · calc |∑' p, S.indicator B p| ≤ 256 * Cw * M :=
          abs_tsum_le_of_mul_majorant hm le_rfl (by positivity) hBSb
      _ ≤ 544 * (Cw * M) := by nlinarith [mul_nonneg hCw hM0]
      _ ≤ 544 * ((Cw + 1) * (M + 1)) := mul_le_mul_of_nonneg_left hCM (by norm_num)
      _ = 544 * (Cw + 1) * (M + 1) := by ring
  · rw [← hSA.tsum_sub hSB]
    have hE := Real.rpow_nonneg hε.le (2 * ν)
    calc |∑' p, (S.indicator A p - S.indicator B p)| ≤ 544 * Cw * ε ^ (2 * ν) * M :=
          abs_tsum_le_of_mul_majorant hm le_rfl (by positivity)
            (abs_indicator_sub_le_bandMajorant (S := S) hgε hDb)
      _ ≤ 544 * (Cw + 1) * (M + 1) * ε ^ (2 * ν) := by
          nlinarith [mul_le_mul_of_nonneg_right hCM hE]


end YangMillsGlobal

end
