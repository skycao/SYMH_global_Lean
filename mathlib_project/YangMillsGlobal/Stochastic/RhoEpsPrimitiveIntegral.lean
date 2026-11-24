module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Frozen.Renorm.RhoEps

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.Stochastic.CylindricalKernelCovariantRowBounds

/-! # Primitive and derivative integrals of the rescaled time cutoff -/

public section

open Filter MeasureTheory Set
open scoped Topology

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
  show ContDiff ℝ (⊤ : ℕ∞) (fun t => ρ (ε ^ (-2 : ℤ) * t))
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
    field_simp [hr0] <;> ring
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
      field_simp [ht.ne'] <;> ring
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
    field_simp [hε2.ne'] <;> ring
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

end YangMillsGlobal

end
