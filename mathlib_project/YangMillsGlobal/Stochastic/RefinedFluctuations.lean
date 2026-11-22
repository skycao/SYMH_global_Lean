module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! # The refined fluctuation integral bound

Internal helpers for #107 and `Yang-Mills_Global.tex` L13220–13222. -/

public section

open MeasureTheory Set

namespace YangMillsGlobal

/-! ## `e:boundIntegral` (L13220–13222) → Stochastic/RefinedFluctuations.lean

Window form `[a, σ]` (Q4); the printed case is `a = 0`. -/

private theorem ae_mem_Ico_on_Icc (a σ : ℝ) :
    ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc a σ), x ∈ Ico a σ := by
  rw [← Measure.restrict_congr_set Ico_ae_eq_Icc]
  exact ae_restrict_mem measurableSet_Ico

private theorem ae_sliceIntegral_inv_two_mul_sub_sub_self {a σ : ℝ} (haσ : a ≤ σ) :
    (fun x => ∫ y in Icc a σ, (2 * σ - x - y)⁻¹) =ᵐ[volume.restrict (Icc a σ)]
      (fun x => Real.log (2 * σ - a - x) - Real.log (σ - x)) := by
  filter_upwards [ae_mem_Ico_on_Icc a σ] with x hx
  have hupper : 0 < 2 * σ - x - σ := by linarith [hx.2]
  have hlower : 0 < 2 * σ - x - a := by linarith [hx.2]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le haσ,
    intervalIntegral.integral_comp_sub_left (fun y : ℝ => y⁻¹) (2 * σ - x),
    integral_inv_of_pos hupper hlower, Real.log_div hlower.ne' hupper.ne']
  rw [show 2 * σ - x - a = 2 * σ - a - x by ring,
    show 2 * σ - x - σ = σ - x by ring]

private theorem intervalIntegrable_log_sub_left (a σ c : ℝ) :
    IntervalIntegrable (fun x => Real.log (c - x)) volume a σ := by
  simpa only [sub_sub_cancel] using
    (intervalIntegral.intervalIntegrable_log' (a := c - a) (b := c - σ)).comp_sub_left c

private theorem ae_inv_two_mul_sub_sub_le_self {a σ t : ℝ} (hσt : σ ≤ t) :
    ∀ᵐ p : ℝ × ℝ ∂volume.restrict (Icc a σ ×ˢ Icc a σ),
      0 ≤ (2 * t - p.1 - p.2)⁻¹ ∧ (2 * t - p.1 - p.2)⁻¹ ≤ (2 * σ - p.1 - p.2)⁻¹ := by
  have hs : Ico a σ ×ˢ Icc a σ =ᵐ[(volume : Measure ℝ).prod volume] Icc a σ ×ˢ Icc a σ :=
    Measure.set_prod_ae_eq Ico_ae_eq_Icc Filter.EventuallyEq.rfl
  rw [Measure.volume_eq_prod, ← Measure.restrict_congr_set hs]
  filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Icc)] with p hp
  have hσ : 0 < 2 * σ - p.1 - p.2 := by linarith [hp.1.2, hp.2.2]
  have hst : 2 * σ - p.1 - p.2 ≤ 2 * t - p.1 - p.2 := by linarith
  exact ⟨inv_nonneg.mpr (hσ.le.trans hst), inv_anti₀ hσ hst⟩

/-- Internal (L13220–13222, `e:boundIntegral`). For `a ≤ σ ≤ t` the kernel `(2t − s₁ − s₂)⁻¹` is
integrable on `[a, σ]²`: it is bounded for `t > σ`; at `t = σ` the only singularity is
`((σ − s₁) + (σ − s₂))⁻¹` at the corner, integrable in two dimensions (the junk value `0⁻¹ = 0`
sits on a single point); for `a = σ` the square is a null set. -/
theorem integrableOn_inv_two_mul_sub_sub {a σ t : ℝ} (haσ : a ≤ σ) (hσt : σ ≤ t) :
    IntegrableOn (fun p : ℝ × ℝ => (2 * t - p.1 - p.2)⁻¹) (Icc a σ ×ˢ Icc a σ) := by
  have hmeas (u : ℝ) : Measurable (fun p : ℝ × ℝ => (2 * u - p.1 - p.2)⁻¹) := by
    fun_prop
  have hself : IntegrableOn (fun p : ℝ × ℝ => (2 * σ - p.1 - p.2)⁻¹) (Icc a σ ×ˢ Icc a σ) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    refine (integrable_prod_iff (hmeas σ).aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_mem_Ico_on_Icc a σ] with x hx
      have hcont : Continuous (fun y : ℝ => 2 * σ - x - y) := by fun_prop
      refine (hcont.continuousOn.inv₀ ?_).integrableOn_Icc
      intro y hy
      exact ne_of_gt (by linarith [hx.2, hy.2])
    · have hlog := (intervalIntegrable_log_sub_left a σ (2 * σ - a)).sub
        (intervalIntegrable_log_sub_left a σ σ)
      refine ((intervalIntegrable_iff_integrableOn_Icc_of_le haσ).mp hlog).congr ?_
      refine (ae_sliceIntegral_inv_two_mul_sub_sub_self haσ).symm.trans ?_
      filter_upwards [ae_mem_Ico_on_Icc a σ] with x hx
      apply setIntegral_congr_fun measurableSet_Icc
      intro y hy
      exact (Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hx.2, hy.2]))).symm
  have hle := ae_inv_two_mul_sub_sub_le_self (a := a) hσt
  exact hself.mono_nonneg (hmeas t).aestronglyMeasurable (hle.mono fun _ h => h.1)
    (hle.mono fun _ h => h.2)

private theorem setIntegral_inv_two_mul_sub_sub_eq_intervalIntegral {a σ t : ℝ}
    (haσ : a ≤ σ) (hσt : σ ≤ t) :
    (∫ p in Icc a σ ×ˢ Icc a σ, (2 * t - p.1 - p.2)⁻¹) =
      ∫ x in a..σ, ∫ y in a..σ, (2 * t - x - y)⁻¹ := by
  have h := integrableOn_inv_two_mul_sub_sub haσ hσt
  rw [Measure.volume_eq_prod] at h ⊢
  rw [setIntegral_prod _ h]
  simp_rw [intervalIntegral.integral_of_le haσ, integral_Icc_eq_integral_Ioc]

private theorem intervalIntegral_inv_two_mul_sub_sub_self {a σ : ℝ} (haσ : a ≤ σ) :
    (∫ x in a..σ, ∫ y in a..σ, (2 * σ - x - y)⁻¹) = 2 * (σ - a) * Real.log 2 := by
  calc
    _ = ∫ x in a..σ, Real.log (2 * σ - a - x) - Real.log (σ - x) := by
      simp_rw [intervalIntegral.integral_of_le haσ, ← integral_Icc_eq_integral_Ioc]
      exact integral_congr_ae (ae_sliceIntegral_inv_two_mul_sub_sub_self haσ)
    _ = _ := by
      rw [intervalIntegral.integral_sub (intervalIntegrable_log_sub_left a σ (2 * σ - a))
        (intervalIntegrable_log_sub_left a σ σ),
        intervalIntegral.integral_comp_sub_left Real.log (2 * σ - a),
        intervalIntegral.integral_comp_sub_left Real.log σ,
        show 2 * σ - a - σ = σ - a by ring, show 2 * σ - a - a = 2 * (σ - a) by ring,
        sub_self, integral_log, integral_log]
      by_cases h : σ - a = 0
      · simp [h]
      · rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) h]
        ring

/-- Internal (L13220–13222, `e:boundIntegral`, explicit constant). For `a ≤ σ ≤ t`,
`∫∫_{[a,σ]²} (2t − s₁ − s₂)⁻¹ ≤ 2(σ − a) log 2` (the integrand decreases in `t`). -/
theorem setIntegral_inv_two_mul_sub_sub_le {a σ t : ℝ} (haσ : a ≤ σ) (hσt : σ ≤ t) :
    (∫ p in Icc a σ ×ˢ Icc a σ, (2 * t - p.1 - p.2)⁻¹) ≤ 2 * (σ - a) * Real.log 2 := by
  calc
    _ ≤ ∫ p in Icc a σ ×ˢ Icc a σ, (2 * σ - p.1 - p.2)⁻¹ :=
      setIntegral_mono_ae_restrict (integrableOn_inv_two_mul_sub_sub haσ hσt)
        (integrableOn_inv_two_mul_sub_sub haσ le_rfl)
        ((ae_inv_two_mul_sub_sub_le_self hσt).mono fun _ h => h.2)
    _ = _ := (setIntegral_inv_two_mul_sub_sub_eq_intervalIntegral haσ le_rfl).trans
      (intervalIntegral_inv_two_mul_sub_sub_self haσ)

/-- Internal (L13221, middle integral of `e:boundIntegral`). At `t = σ` the value is exactly
`2(σ − a) log 2`: with `u = σ − s₁`, `v = σ − s₂`, `ℓ = σ − a`,
`∫₀^ℓ (log(ℓ + v) − log v) dv = 2ℓ log 2`. -/
theorem setIntegral_inv_two_mul_sub_sub_self {a σ : ℝ} (haσ : a ≤ σ) :
    (∫ p in Icc a σ ×ˢ Icc a σ, (2 * σ - p.1 - p.2)⁻¹) = 2 * (σ - a) * Real.log 2 := by
  rw [setIntegral_inv_two_mul_sub_sub_eq_intervalIntegral haσ le_rfl,
    intervalIntegral_inv_two_mul_sub_sub_self haσ]

/-- Internal (L13220–13222, iterated form as written in the source). For `a ≤ σ ≤ t`,
`∫_a^σ ∫_a^σ (2t − s₁ − s₂)⁻¹ ds₂ ds₁ ≤ 2(σ − a) log 2`. At `t = σ` the inner integral is the
junk value `0` only on the null slice `s₁ = σ`; elsewhere it is `log((2σ − s₁ − a)/(σ − s₁))`,
and Fubini with `integrableOn_inv_two_mul_sub_sub` reduces to the set-integral bound. -/
theorem intervalIntegral_inv_two_mul_sub_sub_le {a σ t : ℝ} (haσ : a ≤ σ) (hσt : σ ≤ t) :
    (∫ s₁ in a..σ, ∫ s₂ in a..σ, (2 * t - s₁ - s₂)⁻¹) ≤ 2 * (σ - a) * Real.log 2 := by
  rw [← setIntegral_inv_two_mul_sub_sub_eq_intervalIntegral haσ hσt]
  exact setIntegral_inv_two_mul_sub_sub_le haσ hσt

end YangMillsGlobal
