/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import YangMillsGlobal.Frozen.Renorm.CRho
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Frozen.Renorm.RhoEps

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.Stochastic.CylindricalKernelCovariantRowBounds

/-! # Primitive and derivative integrals of the rescaled time cutoff -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal

/-- A function continuous on `(0, ∞)` and vanishing on `[0, a]` (`a > 0`) is continuous on
`[0, t]`. -/
private theorem continuousOn_Icc_zero_of_vanish {G : ℝ → ℝ} {a t : ℝ} (ha : 0 < a)
    (hG : ContinuousOn G (Ioi 0)) (hz : ∀ r ∈ Icc (0 : ℝ) a, G r = 0) :
    ContinuousOn G (Icc 0 t) := by
  intro r hr
  rcases hr.1.eq_or_lt with h | h
  · subst h
    refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_
      (hz 0 ⟨le_rfl, ha.le⟩)
    rw [eventuallyEq_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds ha] with x hx hxs
    exact hz x ⟨hxs.1, (Set.mem_Iio.1 hx).le⟩
  · exact (hG.continuousAt (Ioi_mem_nhds h)).continuousWithinAt

/-- `rhoEps` is smooth for a mollifier profile. -/
private theorem contDiff_rhoEps_of_mem {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (rhoEps ρ ε) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun t => ρ (ε ^ (-2 : ℤ) * t))
  exact hρ.1.comp (contDiff_const.mul contDiff_id)

/-- Integration by parts for the primitive of the rescaled cutoff against `1 / r`. -/
theorem integral_rhoEps_primitive_mul_rhoEps_inv_sq_sub {ρ : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    let I (u : ℝ) := ∫ v in 0..u, rhoEps ρ ε v
    (∫ r in (0 : ℝ)..t, I r * rhoEps ρ ε r / r ^ 2) -
      (∫ r in (0 : ℝ)..t, rhoEps ρ ε r ^ 2 / r) =
      -(I t * rhoEps ρ ε t / t) +
        ∫ r in (0 : ℝ)..t, I r * deriv (rhoEps ρ ε) r / r := by
  have ha : 0 < ε ^ 2 := pow_pos hε 2
  have hz : ∀ r ∈ Icc (0 : ℝ) (ε ^ 2), rhoEps ρ ε r = 0 :=
    fun r hr => rhoEps_eq_zero_of_mem_Icc_lag hρ hε hr
  have hf := contDiff_rhoEps_of_mem hρ ε
  have hfc : Continuous (rhoEps ρ ε) := hf.continuous
  have hf' : Continuous (deriv (rhoEps ρ ε)) := hf.continuous_deriv (by simp)
  have hfd : Differentiable ℝ (rhoEps ρ ε) := hf.differentiable (by simp)
  generalize hfdef : rhoEps ρ ε = f at hz hfc hf' hfd ⊢
  intro I
  have hI : ∀ r, HasDerivAt I (f r) r := fun r =>
    (hfc.integral_hasStrictDerivAt 0 r).hasDerivAt
  have hIc : Continuous I := continuous_iff_continuousAt.2 fun r => (hI r).continuousAt
  have hI0 : ∀ r ∈ Icc (0 : ℝ) (ε ^ 2), I r = 0 := by
    intro r hr
    have h : ∫ v in (0 : ℝ)..r, f v = ∫ v in (0 : ℝ)..r, (0 : ℝ) :=
      intervalIntegral.integral_congr (fun v hv => by
        rw [uIcc_of_le hr.1] at hv
        exact hz v ⟨hv.1, hv.2.trans hr.2⟩)
    simpa using h
  have hne : ∀ r ∈ Ioi (0 : ℝ), r ≠ 0 := fun r hr => (Set.mem_Ioi.1 hr).ne'
  have hAc : ContinuousOn (fun r => I r * f r / r ^ 2) (Icc 0 t) :=
    continuousOn_Icc_zero_of_vanish ha
      ((hIc.mul hfc).continuousOn.div ((continuous_id.pow 2).continuousOn)
        (fun r hr => pow_ne_zero 2 (hne r hr)))
      (fun r hr => by simp [hI0 r hr])
  have hBc : ContinuousOn (fun r => f r ^ 2 / r) (Icc 0 t) :=
    continuousOn_Icc_zero_of_vanish ha
      ((hfc.pow 2).continuousOn.div continuousOn_id hne)
      (fun r hr => by simp [hz r hr])
  have hCc : ContinuousOn (fun r => I r * deriv f r / r) (Icc 0 t) :=
    continuousOn_Icc_zero_of_vanish ha
      ((hIc.mul hf').continuousOn.div continuousOn_id hne)
      (fun r hr => by simp [hI0 r hr])
  have hHc : ContinuousOn (fun r => I r * f r / r) (Icc 0 t) :=
    continuousOn_Icc_zero_of_vanish ha
      ((hIc.mul hfc).continuousOn.div continuousOn_id hne)
      (fun r hr => by simp [hI0 r hr])
  have hAi := hAc.intervalIntegrable_of_Icc (μ := volume) ht.le
  have hBi := hBc.intervalIntegrable_of_Icc (μ := volume) ht.le
  have hCi := hCc.intervalIntegrable_of_Icc (μ := volume) ht.le
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) t,
      HasDerivAt (fun r => I r * f r / r)
        (f r ^ 2 / r + I r * deriv f r / r - I r * f r / r ^ 2) r := by
    intro r hr
    have hr0 : r ≠ 0 := (Set.mem_Ioo.1 hr).1.ne'
    refine (((hI r).mul (hfd r).hasDerivAt).div (hasDerivAt_id r) hr0).congr_deriv ?_
    simp only [id, Pi.mul_apply]
    field_simp [hr0]
  have hBCi : IntervalIntegrable (fun r => f r ^ 2 / r + I r * deriv f r / r) volume 0 t :=
    hBi.add hCi
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun r => f r ^ 2 / r + I r * deriv f r / r - I r * f r / r ^ 2) ht.le hHc hderiv
    (hBCi.sub hAi)
  rw [intervalIntegral.integral_sub hBCi hAi,
    intervalIntegral.integral_add hBi hCi] at hF
  have h0 : I 0 * f 0 / (0 : ℝ) = 0 := div_zero _
  simp only [h0] at hF
  linarith

/-- The primitive of `rhoEps` lies between `0` and `t`. -/
private theorem intervalIntegral_rhoEps_mem_Icc {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε t : ℝ}
    (ht : 0 ≤ t) :
    (∫ v in (0 : ℝ)..t, rhoEps ρ ε v) ∈ Icc (0 : ℝ) t := by
  have hc : Continuous (rhoEps ρ ε) := (contDiff_rhoEps_of_mem hρ ε).continuous
  refine ⟨intervalIntegral.integral_nonneg ht
    (fun v hv => (rhoEps_mem_Icc_of_nonneg_lag hρ hv.1).1), ?_⟩
  calc (∫ v in (0 : ℝ)..t, rhoEps ρ ε v) ≤ ∫ v in (0 : ℝ)..t, (1 : ℝ) :=
        intervalIntegral.integral_mono_on ht (hc.intervalIntegrable _ _)
          intervalIntegrable_const
          (fun v hv => (rhoEps_mem_Icc_of_nonneg_lag hρ hv.1).2)
    _ = t := by simp

/-- Endpoint bound (p1). -/
theorem abs_integral_rhoEps_mul_rhoEps_div_sub_one_le {ρ : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    |(∫ r in (0 : ℝ)..t, rhoEps ρ ε r) * rhoEps ρ ε t / t - 1| ≤
      min 1 (2 * ε ^ 2 / t) := by
  have hc : Continuous (rhoEps ρ ε) := (contDiff_rhoEps_of_mem hρ ε).continuous
  have hI := intervalIntegral_rhoEps_mem_Icc hρ (ε := ε) ht.le
  have hf := rhoEps_mem_Icc_of_nonneg_lag hρ (ε := ε) ht.le
  have hone : |(∫ r in (0 : ℝ)..t, rhoEps ρ ε r) * rhoEps ρ ε t / t - 1| ≤ 1 := by
    have h0 : 0 ≤ (∫ r in (0 : ℝ)..t, rhoEps ρ ε r) * rhoEps ρ ε t / t :=
      div_nonneg (mul_nonneg hI.1 hf.1) ht.le
    have h1 : (∫ r in (0 : ℝ)..t, rhoEps ρ ε r) * rhoEps ρ ε t / t ≤ 1 := by
      rw [div_le_one₀ ht]
      exact (mul_le_of_le_one_right hI.1 hf.2).trans hI.2
    rw [abs_le]; constructor <;> linarith
  refine le_min hone ?_
  by_cases h : 2 * ε ^ 2 ≤ t
  · have h1 : rhoEps ρ ε t = 1 := rhoEps_eq_one_of_two_sq_le_lag hρ hε h
    have hcongr : Set.EqOn (rhoEps ρ ε) (fun _ => (1 : ℝ)) (Set.uIcc (2 * ε ^ 2) t) :=
      fun v hv => by
        rw [Set.uIcc_of_le h] at hv
        exact rhoEps_eq_one_of_two_sq_le_lag hρ hε hv.1
    have htail : (∫ v in (2 * ε ^ 2)..t, rhoEps ρ ε v) = t - 2 * ε ^ 2 := by
      rw [intervalIntegral.integral_congr hcongr]; simp
    have hsplit : (∫ v in (0 : ℝ)..t, rhoEps ρ ε v) =
        (∫ v in (0 : ℝ)..(2 * ε ^ 2), rhoEps ρ ε v) + (t - 2 * ε ^ 2) := by
      rw [← htail, intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have hA := intervalIntegral_rhoEps_mem_Icc hρ (ε := ε) (t := 2 * ε ^ 2) (by positivity)
    have hlow : t - 2 * ε ^ 2 ≤ ∫ v in (0 : ℝ)..t, rhoEps ρ ε v := by
      rw [hsplit]; linarith [hA.1]
    have hform : (∫ r in (0 : ℝ)..t, rhoEps ρ ε r) * rhoEps ρ ε t / t - 1 =
        ((∫ r in (0 : ℝ)..t, rhoEps ρ ε r) - t) / t := by
      rw [h1]
      field_simp [ht.ne']
    rw [hform, abs_div, abs_of_pos ht]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith [hI.2, hlow], by linarith [hI.2]⟩)
      ht.le
  · exact hone.trans ((one_le_div ht).2 (le_of_not_ge h))

/-- Tail bound (p1): integrability and a uniform bound supported on `t ≤ 2ε²`. -/
theorem integrableOn_and_abs_integral_Ioi_rhoEps_primitive_mul_deriv_div_le
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    IntegrableOn (fun r => (∫ v in (0 : ℝ)..r, rhoEps ρ ε v) *
      deriv (rhoEps ρ ε) r / r) (Ioi t) volume ∧
    |∫ r in Ioi t, (∫ v in (0 : ℝ)..r, rhoEps ρ ε v) *
      deriv (rhoEps ρ ε) r / r| ≤
      (Nat.factorial 1000 : ℝ) * (Iic (2 * ε ^ 2)).indicator (fun _ => (1 : ℝ)) t := by
  set K : ℝ := (Nat.factorial 1000 : ℝ) with hK
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  have hcont : Continuous (rhoEps ρ ε) := (contDiff_rhoEps_of_mem hρ ε).continuous
  have hf' : Continuous (deriv (rhoEps ρ ε)) :=
    (contDiff_rhoEps_of_mem hρ ε).continuous_deriv (by simp)
  let I : ℝ → ℝ := fun r => ∫ v in (0 : ℝ)..r, rhoEps ρ ε v
  have hIc : Continuous I := continuous_iff_continuousAt.2 fun r =>
    (hcont.integral_hasStrictDerivAt 0 r).hasDerivAt.continuousAt
  let g : ℝ → ℝ := fun r => I r * deriv (rhoEps ρ ε) r / r
  have hKnn : 0 ≤ K := by rw [hK]; positivity
  have hder : ∀ r, 0 ≤ r → |deriv (rhoEps ρ ε) r| ≤ K * (ε ^ 2)⁻¹ := by
    intro r hr
    rw [deriv_rhoEps_eq_sq_inv_mul_deriv hρ, mul_comm, abs_mul, abs_of_pos (inv_pos.2 hε2)]
    refine mul_le_mul_of_nonneg_right ?_ (inv_pos.2 hε2).le
    simpa only [Real.norm_eq_abs, iteratedDeriv_one] using
      hρ.2.2.2.2.2 1 (by norm_num) _ (mul_nonneg (inv_pos.2 hε2).le hr)
  have hI0 : ∀ r ∈ Icc (0 : ℝ) (ε ^ 2), I r = 0 := by
    intro r hr
    have h : ∫ v in (0 : ℝ)..r, rhoEps ρ ε v = ∫ v in (0 : ℝ)..r, (0 : ℝ) :=
      intervalIntegral.integral_congr (fun v hv => by
        rw [Set.uIcc_of_le hr.1] at hv
        exact rhoEps_eq_zero_of_mem_Icc_lag hρ hε ⟨hv.1, hv.2.trans hr.2⟩)
    simpa using h
  have hd0 : ∀ r, 2 * ε ^ 2 < r → deriv (rhoEps ρ ε) r = 0 := by
    intro r hr
    have heq : rhoEps ρ ε =ᶠ[𝓝 r] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hr] with v hv
      exact rhoEps_eq_one_of_two_sq_le_lag hρ hε hv.le
    rw [heq.deriv_eq]; simp
  let B : ℝ → ℝ := (Ioc (ε ^ 2) (2 * ε ^ 2)).indicator (fun _ => K * (ε ^ 2)⁻¹)
  have hBnn : ∀ r, 0 ≤ B r := fun r =>
    indicator_nonneg (fun _ _ => mul_nonneg hKnn (inv_pos.2 hε2).le) r
  have hBint : Integrable B volume :=
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
  have hBint_val : (∫ r, B r) = K := by
    simp only [B]
    rw [integral_indicator_const _ measurableSet_Ioc,
      Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
    field_simp [hε2.ne']; ring
  have hgB : ∀ r, 0 < r → ‖g r‖ ≤ B r := by
    intro r hr
    by_cases h1 : r ≤ ε ^ 2
    · have : g r = 0 := by simp [g, hI0 r ⟨hr.le, h1⟩]
      rw [this, norm_zero]; exact hBnn r
    · push Not at h1
      by_cases h2 : r ≤ 2 * ε ^ 2
      · have hmem : r ∈ Ioc (ε ^ 2) (2 * ε ^ 2) := ⟨h1, h2⟩
        simp only [B, indicator_of_mem hmem]
        have hIr := intervalIntegral_rhoEps_mem_Icc hρ (ε := ε) hr.le
        have hd := hder r hr.le
        have hI₀ : 0 ≤ I r := hIr.1
        have habs : ‖g r‖ = I r * |deriv (rhoEps ρ ε) r| / r := by
          simp only [g, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hr,
            abs_of_nonneg hI₀]
        rw [habs]
        calc I r * |deriv (rhoEps ρ ε) r| / r ≤ |deriv (rhoEps ρ ε) r| := by
              rw [div_le_iff₀ hr]
              simpa only [mul_comm r |deriv (rhoEps ρ ε) r|] using
                mul_le_mul_of_nonneg_right hIr.2 (abs_nonneg (deriv (rhoEps ρ ε) r))
          _ ≤ _ := hd
      · push Not at h2
        have : g r = 0 := by simp [g, hd0 r h2]
        rw [this, norm_zero]; exact hBnn r
  have hgmeas : AEStronglyMeasurable g (volume.restrict (Ioi t)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact ((hIc.mul hf').continuousOn).div continuousOn_id
      (fun r hr => (lt_trans ht (Set.mem_Ioi.1 hr)).ne')
  have hint : IntegrableOn g (Ioi t) volume := by
    refine Integrable.mono' (g := B) hBint.integrableOn hgmeas ?_
    exact (ae_restrict_iff' measurableSet_Ioi).2
      (ae_of_all _ fun r hr => hgB r (lt_trans ht hr))
  refine ⟨hint, ?_⟩
  by_cases h : 2 * ε ^ 2 ≤ t
  · have hz : ∫ r in Ioi t, g r = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero (fun r hr => by
        have hr' : 2 * ε ^ 2 < r := lt_of_le_of_lt h hr
        simp [g, hd0 r hr'])
    change |∫ r in Ioi t, g r| ≤ _
    rw [hz, abs_zero]
    exact mul_nonneg hKnn (indicator_nonneg (fun _ _ => zero_le_one) t)
  · push Not at h
    have hind : (Iic (2 * ε ^ 2)).indicator (fun _ => (1 : ℝ)) t = 1 :=
      indicator_of_mem (show t ∈ Iic (2 * ε ^ 2) from h.le) _
    rw [hind, mul_one]
    change |∫ r in Ioi t, g r| ≤ K
    calc |∫ r in Ioi t, g r| = ‖∫ r in Ioi t, g r‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ r in Ioi t, B r := norm_integral_le_of_norm_le hBint.integrableOn
          ((ae_restrict_iff' measurableSet_Ioi).2
            (ae_of_all _ fun r hr => hgB r (lt_trans ht hr)))
      _ ≤ ∫ r, B r := setIntegral_le_integral hBint (ae_of_all _ hBnn)
      _ = K := hBint_val

/-- The time-integrated power of the scalar cutoff envelope on positive times. -/
private theorem integrableOn_and_integral_Ioi_min_one_div_rpow {q a : ℝ} (hq : 1 < q)
    (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => (min 1 (a / t)) ^ q) (Ioi 0) volume ∧
      (∫ t in Ioi (0 : ℝ), (min 1 (a / t)) ^ q) = a * (1 + (q - 1)⁻¹) := by
  have hlt : -q < -1 := by linarith
  have h1 : EqOn (fun t : ℝ => (min 1 (a / t)) ^ q) (fun _ => (1 : ℝ)) (Ioc 0 a) := by
    intro t ht
    have h : 1 ≤ a / t := (one_le_div ht.1).2 ht.2
    simp only [min_eq_left h, Real.one_rpow]
  have h2 : EqOn (fun t : ℝ => (min 1 (a / t)) ^ q) (fun t => a ^ q * t ^ (-q)) (Ioi a) := by
    intro t ht
    have ht0 : 0 < t := ha.trans ht
    have h : a / t ≤ 1 := (div_le_one₀ ht0).2 ht.le
    change (min 1 (a / t)) ^ q = a ^ q * t ^ (-q)
    rw [min_eq_right h, Real.div_rpow ha.le ht0.le, Real.rpow_neg ht0.le, div_eq_mul_inv]
  have hI1 : IntegrableOn (fun t : ℝ => (min 1 (a / t)) ^ q) (Ioc 0 a) volume :=
    (integrableOn_const (by simp [Real.volume_Ioc])).congr_fun h1.symm measurableSet_Ioc
  have hI2' : IntegrableOn (fun t : ℝ => a ^ q * t ^ (-q)) (Ioi a) volume :=
    (integrableOn_Ioi_rpow_of_lt hlt ha).const_mul (a ^ q)
  have hI2 : IntegrableOn (fun t : ℝ => (min 1 (a / t)) ^ q) (Ioi a) volume :=
    hI2'.congr_fun h2.symm measurableSet_Ioi
  have hU : Ioc (0 : ℝ) a ∪ Ioi a = Ioi 0 := Ioc_union_Ioi_eq_Ioi ha.le
  have hdisj : Disjoint (Ioc (0 : ℝ) a) (Ioi a) :=
    Set.disjoint_left.2 fun _ hx hy => (not_le.2 hy) hx.2
  refine ⟨by rw [← hU]; exact hI1.union hI2, ?_⟩
  rw [← hU, setIntegral_union hdisj measurableSet_Ioi hI1 hI2,
    setIntegral_congr_fun measurableSet_Ioc h1, setIntegral_congr_fun measurableSet_Ioi h2,
    integral_const_mul, integral_Ioi_rpow_of_lt hlt ha, setIntegral_const,
    Real.volume_real_Ioc_of_le ha.le, smul_eq_mul, mul_one, sub_zero]
  have hp : a ^ q * a ^ (-q + 1) = a := by
    rw [← Real.rpow_add ha, show q + (-q + 1) = 1 by ring, Real.rpow_one]
  have hterm : -a ^ (-q + 1) / (-q + 1) = a ^ (-q + 1) / (q - 1) := by
    rw [show -q + 1 = -(q - 1) by ring]
    exact neg_div_neg_eq _ _
  rw [hterm, ← mul_div_assoc, hp, div_eq_mul_inv]
  ring

/-- Restricting to a finite slab preserves the positive-time envelope bound. -/
private theorem eLpNorm_min_one_div_restrict_Icc_le {q a T : ℝ} (hq : 1 < q) (ha : 0 < a) :
    eLpNorm (fun t : ℝ => min 1 (a / t)) (ENNReal.ofReal q)
        (volume.restrict (Icc 0 T)) ≤
      ENNReal.ofReal ((a * (1 + (q - 1)⁻¹)) ^ (1 / q)) := by
  let f (t : ℝ) := min 1 (a / t)
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let B := a * (1 + (q - 1)⁻¹)
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hB : 0 ≤ B := by
    have hq1 : 0 < q - 1 := sub_pos.2 hq
    dsimp only [B]
    positivity
  have hM : Measurable f := measurable_const.min (measurable_const.div measurable_id)
  have hRestrict : (volume : Measure ℝ).restrict (Icc 0 T) ≤ ν := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact Measure.restrict_mono (show Ioc (0 : ℝ) T ⊆ Ioi 0 from fun _ ht => ht.1) le_rfl
  have hf0 : 0 ≤ᵐ[ν] f := by
    have hPos : ∀ᵐ t ∂ν, t ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
    filter_upwards [hPos] with t ht
    exact le_min zero_le_one (div_nonneg ha.le ht.le)
  obtain ⟨hInt, hValue⟩ := integrableOn_and_integral_Ioi_min_one_div_rpow hq ha
  have hPower : (∫⁻ t, ‖f t‖ₑ ^ q ∂ν) ≤ ENNReal.ofReal B := by
    calc
      _ = ∫⁻ t, ENNReal.ofReal (f t ^ q) ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [hf0] with t ht
        rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg ht, ENNReal.ofReal_rpow_of_nonneg ht hq0.le]
      _ = ENNReal.ofReal (∫ t, f t ^ q ∂ν) :=
        (ofReal_integral_eq_lintegral_ofReal hInt (hf0.mono fun _ ht => Real.rpow_nonneg ht _)).symm
      _ ≤ _ := le_of_eq (congrArg ENNReal.ofReal hValue)
  change eLpNorm f (ENNReal.ofReal q) _ ≤ ENNReal.ofReal (B ^ (1 / q))
  refine (eLpNorm_mono_measure f hRestrict).trans ?_
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
    ENNReal.ofReal_ne_top hM.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le,
    ← ENNReal.ofReal_rpow_of_nonneg hB (by positivity : 0 ≤ 1 / q)]
  exact ENNReal.rpow_le_rpow hPower (by positivity)

private theorem rhoEps_primitive_eq_zero_of_mem_Icc_lag {ρ : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) {ε r : ℝ} (hε : 0 < ε) (hr : r ∈ Icc 0 (ε ^ 2)) :
    (∫ v in (0 : ℝ)..r, rhoEps ρ ε v) = 0 := by
  have h : ∫ v in (0 : ℝ)..r, rhoEps ρ ε v = ∫ v in (0 : ℝ)..r, (0 : ℝ) :=
    intervalIntegral.integral_congr (fun v hv => by
      rw [uIcc_of_le hr.1] at hv
      exact rhoEps_eq_zero_of_mem_Icc_lag hρ hε ⟨hv.1, hv.2.trans hr.2⟩)
  simpa using h

private noncomputable def rhoEpsPrimitiveError (ρ : ℝ → ℝ) (ε t : ℝ) : ℝ :=
  (∫ r in (0 : ℝ)..t, (∫ v in (0 : ℝ)..r, rhoEps ρ ε v) * rhoEps ρ ε r / r ^ 2) -
    (∫ r in (0 : ℝ)..t, rhoEps ρ ε r ^ 2 / r) -
    8 * Real.pi * (cRho ρ ε - (8 * Real.pi)⁻¹)

private theorem abs_rhoEpsPrimitiveError_le {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε t : ℝ}
    (hε : 0 < ε) (ht : 0 < t) :
    |rhoEpsPrimitiveError ρ ε t| ≤ (1 + (Nat.factorial 1000 : ℝ)) * min 1 (2 * ε ^ 2 / t) := by
  let K : ℝ := Nat.factorial 1000
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let I (r : ℝ) := ∫ v in (0 : ℝ)..r, rhoEps ρ ε v
  let g (r : ℝ) := I r * deriv (rhoEps ρ ε) r / r
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  have hlow : IntegrableOn g (Ioc 0 (ε ^ 2)) volume :=
    integrableOn_zero.congr_fun (fun r hr => by
      simp only [g, I, rhoEps_primitive_eq_zero_of_mem_Icc_lag hρ hε ⟨hr.1.le, hr.2⟩,
        zero_mul, zero_div]) measurableSet_Ioc
  have hI0 : IntegrableOn g (Ioi 0) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi hε2.le]
    exact hlow.union
      (integrableOn_and_abs_integral_Ioi_rhoEps_primitive_mul_deriv_div_le hρ hε hε2).1
  have hsplit : (∫ r in Ioi (0 : ℝ), g r) =
      (∫ r in (0 : ℝ)..t, g r) + ∫ r in Ioi t, g r := by
    rw [intervalIntegral.integral_of_le ht.le]
    conv_lhs => rw [← Ioc_union_Ioi_eq_Ioi ht.le]
    exact setIntegral_union (Set.disjoint_left.2 fun _ hx hy => (not_le.2 hy) hx.2)
      measurableSet_Ioi (hI0.mono_set (fun _ hr => hr.1))
      (hI0.mono_set (Ioi_subset_Ioi ht.le))
  have hc : cRho ρ ε = (∫ r in Ioi (0 : ℝ), g r) / (8 * Real.pi) := by
    rw [← integral_div]
    unfold cRho
    apply integral_congr_ae
    exact Eventually.of_forall fun r => by dsimp [g, I]; ring
  have h8 : 8 * Real.pi * (cRho ρ ε - (8 * Real.pi)⁻¹) = (∫ r in Ioi (0 : ℝ), g r) - 1 := by
    rw [hc]
    field_simp [Real.pi_ne_zero]
  have hend := abs_integral_rhoEps_mul_rhoEps_div_sub_one_le hρ hε ht
  have hIBP := integral_rhoEps_primitive_mul_rhoEps_inv_sq_sub hρ hε ht
  change (∫ r in (0 : ℝ)..t, I r * rhoEps ρ ε r / r ^ 2) -
    (∫ r in (0 : ℝ)..t, rhoEps ρ ε r ^ 2 / r) =
      -(I t * rhoEps ρ ε t / t) + ∫ r in (0 : ℝ)..t, g r at hIBP
  have herror : rhoEpsPrimitiveError ρ ε t =
      -(I t * rhoEps ρ ε t / t - 1) - ∫ r in Ioi t, g r := by
    unfold rhoEpsPrimitiveError
    change (∫ r in (0 : ℝ)..t, I r * rhoEps ρ ε r / r ^ 2) -
      (∫ r in (0 : ℝ)..t, rhoEps ρ ε r ^ 2 / r) -
        8 * Real.pi * (cRho ρ ε - (8 * Real.pi)⁻¹) = _
    rw [hIBP, h8, hsplit]
    ring
  have htail : |∫ r in Ioi t, g r| ≤ K * min 1 (2 * ε ^ 2 / t) := by
    refine (integrableOn_and_abs_integral_Ioi_rhoEps_primitive_mul_deriv_div_le hρ hε ht).2.trans ?_
    apply mul_le_mul_of_nonneg_left _ hK
    by_cases h : t ≤ 2 * ε ^ 2
    · rw [indicator_of_mem (show t ∈ Iic (2 * ε ^ 2) from h)]
      rw [min_eq_left ((one_le_div ht).2 h)]
    · rw [indicator_of_notMem (show t ∉ Iic (2 * ε ^ 2) from h)]
      exact le_min zero_le_one (by positivity)
  rw [herror, sub_eq_add_neg]
  calc
    _ ≤ |I t * rhoEps ρ ε t / t - 1| + |∫ r in Ioi t, g r| := by
      simpa only [abs_neg] using abs_add_le (-(I t * rhoEps ρ ε t / t - 1)) (-(∫ r in Ioi t, g r))
    _ ≤ min 1 (2 * ε ^ 2 / t) + K * min 1 (2 * ε ^ 2 / t) := add_le_add hend htail
    _ = _ := by change _ = (1 + K) * _; ring

private theorem continuousOn_rhoEpsPrimitiveError {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) : ContinuousOn (rhoEpsPrimitiveError ρ ε) (Icc 0 T) := by
  let I (r : ℝ) := ∫ v in (0 : ℝ)..r, rhoEps ρ ε v
  have hc : Continuous (rhoEps ρ ε) := (contDiff_rhoEps_of_mem hρ ε).continuous
  have hI : Continuous I := continuous_iff_continuousAt.2 fun r =>
    (hc.integral_hasStrictDerivAt 0 r).hasDerivAt.continuousAt
  have hne : ∀ r ∈ Ioi (0 : ℝ), r ≠ 0 := fun _ hr => (Set.mem_Ioi.1 hr).ne'
  have hA : ContinuousOn (fun r => I r * rhoEps ρ ε r / r ^ 2) (Icc 0 T) :=
    continuousOn_Icc_zero_of_vanish (pow_pos hε 2)
      ((hI.mul hc).continuousOn.div ((continuous_id.pow 2).continuousOn)
        (fun r hr => pow_ne_zero 2 (hne r hr)))
      (fun r hr => by simp [I, rhoEps_primitive_eq_zero_of_mem_Icc_lag hρ hε hr])
  have hB : ContinuousOn (fun r => rhoEps ρ ε r ^ 2 / r) (Icc 0 T) :=
    continuousOn_Icc_zero_of_vanish (pow_pos hε 2)
      ((hc.pow 2).continuousOn.div continuousOn_id hne)
      (fun r hr => by simp [rhoEps_eq_zero_of_mem_Icc_lag hρ hε hr])
  have hAc := intervalIntegral.continuousOn_primitive_interval'
    (hA.intervalIntegrable_of_Icc (μ := volume) hT) left_mem_uIcc
  have hBc := intervalIntegral.continuousOn_primitive_interval'
    (hB.intervalIntegrable_of_Icc (μ := volume) hT) left_mem_uIcc
  rw [uIcc_of_le hT] at hAc hBc
  exact (hAc.sub hBc).sub continuousOn_const

/-- The deterministic mollifier integral in (p1), with the source choice
`C₁ = -(8π)⁻¹`, has the uniform error rate `ε ^ (2 / q)` (TeX L11852–11886). -/
theorem eLpNorm_rhoEps_primitive_error_le_rpow {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ : ℝ → ℝ}, ρ ∈ mollifierClass → ∀ {ε T : ℝ},
      0 < ε → 0 ≤ T →
      eLpNorm (fun t : ℝ =>
        (∫ r in (0 : ℝ)..t, (∫ v in (0 : ℝ)..r, rhoEps ρ ε v) * rhoEps ρ ε r / r ^ 2) -
          (∫ r in (0 : ℝ)..t, rhoEps ρ ε r ^ 2 / r) -
          8 * Real.pi * (cRho ρ ε - (8 * Real.pi)⁻¹)) (ENNReal.ofReal q)
          (volume.restrict (Icc 0 T)) ≤ ENNReal.ofReal (C * ε ^ (2 / q)) := by
  let K : ℝ := 1 + (Nat.factorial 1000 : ℝ)
  let A : ℝ := 1 + (q - 1)⁻¹
  have hK : 0 < K := by dsimp [K]; positivity
  have hA : 0 < A := add_pos_of_pos_of_nonneg zero_lt_one (inv_nonneg.2 (sub_nonneg.2 hq.le))
  refine ⟨K * (2 * A) ^ (1 / q), mul_pos hK (Real.rpow_pos_of_pos (by positivity) _), ?_⟩
  intro ρ hρ ε T hε hT
  change eLpNorm (rhoEpsPrimitiveError ρ ε) (ENNReal.ofReal q) (volume.restrict (Icc 0 T)) ≤ _
  have hmeasure : volume.restrict (Ioc (0 : ℝ) T) = volume.restrict (Icc 0 T) :=
    restrict_Ioc_eq_restrict_Icc
  have hPos : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)), t ∈ Ioc 0 T := by
    rw [← hmeasure]
    exact ae_restrict_mem measurableSet_Ioc
  have hM := (continuousOn_rhoEpsPrimitiveError hρ hε hT).aestronglyMeasurable
    (μ := volume) measurableSet_Icc
  have hε2 : 0 < 2 * ε ^ 2 := by positivity
  have hbound : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)),
      ‖rhoEpsPrimitiveError ρ ε t‖ ≤ K * min 1 (2 * ε ^ 2 / t) := by
    filter_upwards [hPos] with t ht
    exact abs_rhoEpsPrimitiveError_le hρ hε ht.1
  refine (eLpNorm_mono_ae_real hM hbound).trans ?_
  change eLpNorm (K • fun t : ℝ => min 1 (2 * ε ^ 2 / t)) _ _ ≤ _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_pos hK]
  refine (mul_le_mul_right (eLpNorm_min_one_div_restrict_Icc_le (T := T) hq hε2)
    (ENNReal.ofReal K)).trans ?_
  have hpow : (2 * ε ^ 2 * A) ^ (1 / q) = (2 * A) ^ (1 / q) * ε ^ (2 / q) := by
    rw [show 2 * ε ^ 2 * A = (2 * A) * ε ^ 2 by ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    norm_num [div_eq_mul_inv]
  change ENNReal.ofReal K * ENNReal.ofReal ((2 * ε ^ 2 * A) ^ (1 / q)) ≤ _
  rw [hpow, ← ENNReal.ofReal_mul hK.le, ← mul_assoc]

/-- On `(0, 1]` the logarithmic remainder is the integral of `(ρ_ε² - 1) / r` over `[t, 1]`. -/
private theorem rhoEps_log_tail_error_eq_integral {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    {ε t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    (∫ r in t..1, rhoEps ρ ε r ^ 2 / r) + Real.log t =
      ∫ r in t..1, (rhoEps ρ ε r ^ 2 - 1) / r := by
  have hc : Continuous (rhoEps ρ ε) := (contDiff_rhoEps_of_mem hρ ε).continuous
  have hne : ∀ r ∈ uIcc t 1, r ≠ 0 := fun r hr => by
    rw [uIcc_of_le ht1] at hr
    exact (ht.trans_le hr.1).ne'
  have hhi : IntervalIntegrable (fun r => (rhoEps ρ ε r ^ 2 - 1) / r) volume t 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    exact ((hc.pow 2).sub continuous_const).continuousOn.div continuousOn_id hne
  have hinv : IntervalIntegrable (fun r : ℝ => r⁻¹) volume t 1 :=
    ContinuousOn.intervalIntegrable
      (continuousOn_inv₀.mono fun r hr => Set.mem_compl_singleton_iff.2 (hne r hr))
  have hsplit : (∫ r in t..1, rhoEps ρ ε r ^ 2 / r) =
      ∫ r in t..1, ((rhoEps ρ ε r ^ 2 - 1) / r + r⁻¹) :=
    intervalIntegral.integral_congr fun r _ => by ring
  rw [hsplit, intervalIntegral.integral_add hhi hinv, integral_inv_of_pos ht one_pos, one_div,
    Real.log_inv]
  ring

/-- Past the cutoff transition `2ε²` the logarithmic remainder vanishes. -/
private theorem rhoEps_log_tail_error_eq_zero {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    {ε t : ℝ} (hε : 0 < ε) (ht : 2 * ε ^ 2 < t) (ht1 : t ≤ 1) :
    (∫ r in t..1, rhoEps ρ ε r ^ 2 / r) + Real.log t = 0 := by
  have ht0 : 0 < t := lt_of_le_of_lt (by positivity) ht
  rw [rhoEps_log_tail_error_eq_integral hρ ht0 ht1]
  have h : ∫ r in t..1, (rhoEps ρ ε r ^ 2 - 1) / r = ∫ r in t..1, (0 : ℝ) :=
    intervalIntegral.integral_congr fun r hr => by
      rw [uIcc_of_le ht1] at hr
      simp [rhoEps_eq_one_of_two_sq_le_lag hρ hε (ht.le.trans hr.1)]
  simpa using h

/-- Before the cutoff transition the logarithmic remainder is at most `log (2ε² / t)`. -/
private theorem abs_rhoEps_log_tail_error_le_log {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (hta : t ≤ 2 * ε ^ 2) (ht1 : t ≤ 1) :
    |(∫ r in t..1, rhoEps ρ ε r ^ 2 / r) + Real.log t| ≤ Real.log (2 * ε ^ 2 / t) := by
  have hc : Continuous (rhoEps ρ ε) := (contDiff_rhoEps_of_mem hρ ε).continuous
  have hint : ∀ u v : ℝ, 0 < u → u ≤ v →
      IntervalIntegrable (fun r => (rhoEps ρ ε r ^ 2 - 1) / r) volume u v := by
    intro u v hu huv
    refine ContinuousOn.intervalIntegrable ?_
    refine ((hc.pow 2).sub continuous_const).continuousOn.div continuousOn_id fun r hr => ?_
    rw [uIcc_of_le huv] at hr
    exact (hu.trans_le hr.1).ne'
  have hbound : ∀ s : ℝ, t ≤ s →
      |∫ r in t..s, (rhoEps ρ ε r ^ 2 - 1) / r| ≤ Real.log (s / t) := by
    intro s hts
    have hinv : IntervalIntegrable (fun r : ℝ => r⁻¹) volume t s := by
      refine ContinuousOn.intervalIntegrable (continuousOn_inv₀.mono fun r hr => ?_)
      rw [uIcc_of_le hts] at hr
      exact Set.mem_compl_singleton_iff.2 (ht.trans_le hr.1).ne'
    rw [← Real.norm_eq_abs, ← integral_inv_of_pos ht (ht.trans_le hts)]
    refine intervalIntegral.norm_integral_le_of_norm_le hts
      (Eventually.of_forall fun r hr => ?_) hinv
    show ‖(rhoEps ρ ε r ^ 2 - 1) / r‖ ≤ r⁻¹
    have hr0 : 0 < r := ht.trans hr.1
    have hρr := rhoEps_mem_Icc_of_nonneg_lag hρ (ε := ε) hr0.le
    have hsq : rhoEps ρ ε r ^ 2 ≤ 1 := pow_le_one₀ hρr.1 hρr.2
    have h1 : |rhoEps ρ ε r ^ 2 - 1| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [sq_nonneg (rhoEps ρ ε r)]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hr0, ← one_div]
    exact div_le_div_of_nonneg_right h1 hr0.le
  rw [rhoEps_log_tail_error_eq_integral hρ ht ht1]
  rcases le_total (2 * ε ^ 2) 1 with ha1 | ha1
  · have hzero : ∫ r in (2 * ε ^ 2)..1, (rhoEps ρ ε r ^ 2 - 1) / r = 0 := by
      have hz : ∫ r in (2 * ε ^ 2)..1, (rhoEps ρ ε r ^ 2 - 1) / r =
          ∫ r in (2 * ε ^ 2)..1, (0 : ℝ) :=
        intervalIntegral.integral_congr fun r hr => by
          rw [uIcc_of_le ha1] at hr
          simp [rhoEps_eq_one_of_two_sq_le_lag hρ hε hr.1]
      simpa using hz
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint t (2 * ε ^ 2) ht hta) (hint (2 * ε ^ 2) 1 (ht.trans_le hta) ha1), hzero, add_zero]
    exact hbound _ hta
  · refine (hbound 1 ht1).trans (Real.log_le_log (div_pos one_pos ht) ?_)
    exact div_le_div_of_nonneg_right ha1 ht.le

/-- The deterministic logarithmic remainder (r1) has the uniform `L^q` rate `ε ^ (2 / q)`
on `[0, T] ⊆ [0, 1]` (TeX L11854, L11920). -/
theorem eLpNorm_rhoEps_log_tail_error_le_rpow {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ : ℝ → ℝ}, ρ ∈ mollifierClass → ∀ {ε T : ℝ},
      0 < ε → 0 ≤ T → T ≤ 1 →
      eLpNorm (fun t : ℝ => (∫ r in t..1, rhoEps ρ ε r ^ 2 / r) + Real.log t)
          (ENNReal.ofReal q) (volume.restrict (Icc 0 T)) ≤
        ENNReal.ofReal (C * ε ^ (2 / q)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  set s : ℝ := 1 / (2 * q) with hs_def
  have hs : 0 < s := by rw [hs_def]; positivity
  have hsq : s * q = 1 / 2 := by
    rw [hs_def, div_mul_eq_mul_div, one_mul, div_eq_iff (mul_pos two_pos hq0).ne']
    ring
  have hsq_pos : 0 < s ^ q := Real.rpow_pos_of_pos hs q
  have h4 : (0 : ℝ) < 4 / s ^ q := div_pos (by norm_num) hsq_pos
  refine ⟨(4 / s ^ q) ^ (1 / q), Real.rpow_pos_of_pos h4 _, ?_⟩
  intro ρ hρ ε T hε _hT hT1
  set a : ℝ := 2 * ε ^ 2 with ha_def
  have ha : 0 < a := by rw [ha_def]; positivity
  let E : ℝ → ℝ := fun t => (∫ r in t..1, rhoEps ρ ε r ^ 2 / r) + Real.log t
  -- The logarithm is continuous off the measure-zero left endpoint.
  have hc : Continuous (rhoEps ρ ε) := (contDiff_rhoEps_of_mem hρ ε).continuous
  have hf : ContinuousOn (fun r => rhoEps ρ ε r ^ 2 / r) (Icc 0 1) :=
    continuousOn_Icc_zero_of_vanish (pow_pos hε 2)
      ((hc.pow 2).continuousOn.div continuousOn_id fun r hr => (Set.mem_Ioi.1 hr).ne')
      (fun r hr => by simp [rhoEps_eq_zero_of_mem_Icc_lag hρ hε hr])
  have hP : ContinuousOn (fun t => ∫ r in t..1, rhoEps ρ ε r ^ 2 / r) (Icc 0 1) := by
    have hF : IntegrableOn (fun r => rhoEps ρ ε r ^ 2 / r) (uIcc 0 1) volume := by
      rw [uIcc_of_le zero_le_one]
      exact hf.integrableOn_compact isCompact_Icc
    simpa only [uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval_left hF
  have hmeasure : volume.restrict (Ioc (0 : ℝ) T) = volume.restrict (Icc 0 T) :=
    restrict_Ioc_eq_restrict_Icc
  have hM : AEStronglyMeasurable E (volume.restrict (Icc 0 T)) := by
    rw [← hmeasure]
    have hsub : Ioc (0 : ℝ) T ⊆ Icc 0 1 := fun _ ht => ⟨ht.1.le, ht.2.trans hT1⟩
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    exact (hP.mono hsub).add
      (Real.continuousOn_log.mono fun t ht => Set.mem_compl_singleton_iff.2 ht.1.ne')
  -- Bound the q-th power by an inverse square root up to the cutoff transition.
  set c : ℝ := a ^ (1 / 2 : ℝ) / s ^ q with hc_def
  have hPos : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)), t ∈ Ioc 0 T := by
    rw [← hmeasure]; exact ae_restrict_mem measurableSet_Ioc
  have hpt : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)), ‖E t‖ₑ ^ q ≤
      (Ioc 0 a).indicator (fun t => ENNReal.ofReal (c * t ^ (-(1 / 2 : ℝ)))) t := by
    filter_upwards [hPos] with t ht
    have ht1 : t ≤ 1 := ht.2.trans hT1
    by_cases hta : t ≤ a
    · rw [indicator_of_mem (show t ∈ Ioc 0 a from ⟨ht.1, hta⟩),
        Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hx : 0 ≤ a / t := div_nonneg ha.le ht.1.le
      have hlog : |E t| ≤ (a / t) ^ s / s :=
        (abs_rhoEps_log_tail_error_le_log hρ hε ht.1 hta ht1).trans (Real.log_le_rpow_div hx hs)
      calc |E t| ^ q ≤ ((a / t) ^ s / s) ^ q := Real.rpow_le_rpow (abs_nonneg _) hlog hq0.le
        _ = c * t ^ (-(1 / 2 : ℝ)) := by
          rw [Real.div_rpow (Real.rpow_nonneg hx _) hs.le, ← Real.rpow_mul hx, hsq,
            Real.div_rpow ha.le ht.1.le, Real.rpow_neg ht.1.le, hc_def]
          ring
    · rw [indicator_of_notMem (show t ∉ Ioc 0 a from fun h => hta h.2)]
      have hE : E t = 0 := rhoEps_log_tail_error_eq_zero hρ hε (not_le.mp hta) ht1
      rw [hE, enorm_zero, ENNReal.zero_rpow_of_pos hq0]
  -- Integrating the majorant yields the desired power of ε.
  have hInt : IntegrableOn (fun t : ℝ => c * t ^ (-(1 / 2 : ℝ))) (Ioc 0 a) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).1
      (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num))).const_mul c
  have hval : (∫ t in Ioc 0 a, c * t ^ (-(1 / 2 : ℝ))) = 4 / s ^ q * ε ^ 2 := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le ha.le,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2))),
      show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0),
      sub_zero]
    have ha2 : a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) = a := by
      rw [← Real.rpow_add ha]; norm_num
    calc c * (a ^ (1 / 2 : ℝ) / (1 / 2)) = 2 * (a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ)) / s ^ q := by
          rw [hc_def]; ring
      _ = 4 / s ^ q * ε ^ 2 := by rw [ha2, ha_def]; ring
  have hLint : (∫⁻ t, ‖E t‖ₑ ^ q ∂(volume.restrict (Icc 0 T))) ≤
      ENNReal.ofReal (4 / s ^ q * ε ^ 2) := by
    calc (∫⁻ t, ‖E t‖ₑ ^ q ∂(volume.restrict (Icc 0 T)))
        ≤ ∫⁻ t, (Ioc 0 a).indicator (fun t => ENNReal.ofReal (c * t ^ (-(1 / 2 : ℝ)))) t
            ∂(volume.restrict (Icc 0 T)) := lintegral_mono_ae hpt
      _ ≤ ∫⁻ t, (Ioc 0 a).indicator (fun t => ENNReal.ofReal (c * t ^ (-(1 / 2 : ℝ)))) t :=
          lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ENNReal.ofReal (∫ t in Ioc 0 a, c * t ^ (-(1 / 2 : ℝ))) := by
          rw [lintegral_indicator measurableSet_Ioc]
          exact (ofReal_integral_eq_lintegral_ofReal hInt
            (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
              mul_nonneg (div_nonneg (Real.rpow_nonneg ha.le _) hsq_pos.le)
                (Real.rpow_nonneg ht.1.le _))).symm
      _ = _ := by rw [hval]
  have hpow : (4 / s ^ q * ε ^ 2) ^ (1 / q) = (4 / s ^ q) ^ (1 / q) * ε ^ (2 / q) := by
    rw [Real.mul_rpow h4.le (sq_nonneg ε), ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    norm_num [div_eq_mul_inv]
  change eLpNorm E (ENNReal.ofReal q) (volume.restrict (Icc 0 T)) ≤ _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
      ENNReal.ofReal_ne_top hM, ENNReal.toReal_ofReal hq0.le, ← hpow,
    ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg h4.le (sq_nonneg ε)) (one_div_pos.2 hq0).le]
  exact ENNReal.rpow_le_rpow hLint (one_div_pos.2 hq0).le

end YangMillsGlobal

end
