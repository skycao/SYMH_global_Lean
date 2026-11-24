module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicCutoffN
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Frozen.Renorm.RhoEps

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison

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

/-- A unit-bounded integrand supported before `a` has integral of absolute value at most `a`. -/
private theorem abs_intervalIntegral_le_of_unit_of_vanish_gt {f : ℝ → ℝ} {a t : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hf : Continuous f)
    (h1 : ∀ r ∈ Ioc (0 : ℝ) t, |f r| ≤ 1)
    (hz : ∀ r ∈ Ioc (0 : ℝ) t, a < r → f r = 0) :
    |∫ r in (0 : ℝ)..t, f r| ≤ a := by
  rcases le_or_gt t a with hta | hat
  · exact (abs_intervalIntegral_le_mul (f := f) ht h1).trans (by linarith)
  · have hA := abs_intervalIntegral_le_mul (f := f) (C := 1) ha
      fun r hr => h1 r ⟨hr.1, hr.2.trans hat.le⟩
    have hB := abs_intervalIntegral_le_mul (f := f) (C := 0) hat.le fun r hr => by
      simp only [hz r ⟨ha.trans_lt hr.1, hr.2⟩ hr.1, abs_zero, le_refl]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 a)
      (hf.intervalIntegrable a t)]
    calc _ ≤ |∫ r in (0 : ℝ)..a, f r| + |∫ r in a..t, f r| := abs_add_le _ _
      _ ≤ 1 * (a - 0) + 0 * (t - a) := add_le_add hA hB
      _ = a := by ring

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

end YangMillsGlobal

end
