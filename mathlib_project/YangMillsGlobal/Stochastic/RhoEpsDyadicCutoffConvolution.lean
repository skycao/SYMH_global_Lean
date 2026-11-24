module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicCutoffN
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Frozen.Renorm.RhoEps

import Mathlib.MeasureTheory.Integral.DominatedConvergence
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

private theorem continuous_rhoEps_of_mem {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ε : ℝ) :
    Continuous (rhoEps ρ ε) := by
  show Continuous fun t => ρ (ε ^ (-2 : ℤ) * t)
  exact hρ.1.continuous.comp (continuous_const.mul continuous_id)

private theorem continuous_dyadicCutoffN {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (K : ℝ) :
    Continuous (dyadicCutoffN χ K) := by
  show Continuous fun u => χ (K ^ 2 * u)
  exact hχ.1.continuous.comp (continuous_const.mul continuous_id)

private theorem dyadicCutoffN_mem_Icc {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (K u : ℝ) :
    dyadicCutoffN χ K u ∈ Icc (0 : ℝ) 1 := by
  show χ (K ^ 2 * u) ∈ Icc (0 : ℝ) 1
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
  show χ (K ^ 2 * u) = 0
  exact Function.notMem_support.mp fun h => absurd (hχ.2.2.1 h).1 (not_le.mpr hu)

private theorem dyadicCutoffN_eq_zero_of_gt {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {K u : ℝ} (hK : 0 < K) (hu : 16 * (K ^ 2)⁻¹ < u) : dyadicCutoffN χ K u = 0 := by
  have hK2 : 0 < K ^ 2 := pow_pos hK 2
  have h := mul_lt_mul_of_pos_left hu hK2
  rw [mul_left_comm, mul_inv_cancel₀ hK2.ne', mul_one] at h
  show χ (K ^ 2 * u) = 0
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
  show (∫ r in (0 : ℝ)..t, dyadicCutoffN χ K r) = 0
  simpa using h

theorem rhoEpsDyadicCutoffConv_eq_zero_of_lt {ρ χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {ε K t : ℝ} (hK : 0 < K) (ht : 0 ≤ t) (htK : t < (16 * K ^ 2)⁻¹) :
    rhoEpsDyadicCutoffConv ρ ε χ K t = 0 := by
  have h : (∫ r in (0 : ℝ)..t, rhoEps ρ ε (t - r) * dyadicCutoffN χ K r) =
      ∫ r in (0 : ℝ)..t, (0 : ℝ) :=
    intervalIntegral.integral_congr fun r hr => by
      rw [uIcc_of_le ht] at hr
      simp only [dyadicCutoffN_eq_zero_of_le_of_lt_inv hχ hK htK hr.2, mul_zero]
  show (∫ r in (0 : ℝ)..t, rhoEps ρ ε (t - r) * dyadicCutoffN χ K r) = 0
  simpa using h

/-! ### Sup bounds `≲ K⁻²` -/

theorem abs_dyadicCutoffPrimitive_le {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {K t : ℝ} (hK : 0 < K) (ht : 0 ≤ t) :
    |dyadicCutoffPrimitive χ K t| ≤ 16 * (K ^ 2)⁻¹ := by
  show |∫ r in (0 : ℝ)..t, dyadicCutoffN χ K r| ≤ _
  exact abs_intervalIntegral_le_of_unit_of_vanish_gt (f := dyadicCutoffN χ K)
    (by positivity) ht (continuous_dyadicCutoffN hχ K)
    (fun r _ => abs_dyadicCutoffN_le_one hχ K r)
    (fun r _ hr => dyadicCutoffN_eq_zero_of_gt hχ hK hr)

theorem abs_rhoEpsDyadicCutoffConv_le {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : χ ∈ dyadicCutoffClass) {ε K t : ℝ} (hK : 0 < K) (ht : 0 ≤ t) :
    |rhoEpsDyadicCutoffConv ρ ε χ K t| ≤ 16 * (K ^ 2)⁻¹ := by
  show |∫ r in (0 : ℝ)..t, rhoEps ρ ε (t - r) * dyadicCutoffN χ K r| ≤ _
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
      show |(rhoEps ρ ε (t - r) - 1) * dyadicCutoffN χ K r| ≤ 1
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
replaced by the bounded continuous weight `(max s (16L²)⁻¹)⁻²`. The truncation preserves the product for every real `s`. -/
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
  show |dyadicCutoffPrimitive χ K s * (rhoEps ρ ε s - 1)| ≤ 16 * (K ^ 2)⁻¹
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

end YangMillsGlobal

end
