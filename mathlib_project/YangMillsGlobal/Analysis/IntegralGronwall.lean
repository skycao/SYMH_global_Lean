/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Integral-form Gronwall inequality in `ℝ≥0∞`

If `F ≤ M < ∞` on `[0, t₀]` and `F s ≤ β + ∫⁻_{[0,s]} a F` for all `s ∈ [0, t₀]`, where
`∫⁻_{[0,t₀]} a < ∞`, then `F t₀ ≤ β · exp (∫⁻_{[0,t₀]} a)`.

The proof passes to the monotone majorant `H s = β + ∫⁻_{[0,s]} a F`, converts to real-valued
interval integrals, and uses the fundamental theorem of calculus for absolutely continuous
functions to show that `s ↦ (β + ∫₀ˢ a H) · exp (-∫₀ˢ a)` is nonincreasing. -/

public section

namespace YangMillsGlobal

open MeasureTheory Set
open scoped ENNReal

/-- Real-valued integral Gronwall inequality: if `α ≥ 0` and
`g s ≤ b + ∫₀ˢ α g` on `[0, t₀]`, then `b + ∫₀^{t₀} α g ≤ b · exp (∫₀^{t₀} α)`. -/
theorem add_intervalIntegral_le_mul_exp_of_le_add_intervalIntegral {t₀ b : ℝ} {α g : ℝ → ℝ}
    (ht₀ : 0 ≤ t₀) (hα0 : ∀ x, 0 ≤ α x) (hα : IntervalIntegrable α volume 0 t₀)
    (hαg : IntervalIntegrable (fun r => α r * g r) volume 0 t₀)
    (h : ∀ s ∈ Icc 0 t₀, g s ≤ b + ∫ r in 0..s, α r * g r) :
    b + ∫ r in 0..t₀, α r * g r ≤ b * Real.exp (∫ r in 0..t₀, α r) := by
  set ψ : ℝ → ℝ := fun s => b + ∫ r in 0..s, α r * g r with hψ
  set J : ℝ → ℝ := fun s => ∫ r in 0..s, α r with hJ
  set P : ℝ → ℝ := fun s => ψ s * Real.exp (-J s) with hP
  have h0 : (0 : ℝ) ∈ uIcc 0 t₀ := left_mem_uIcc
  have hψAC : AbsolutelyContinuousOnInterval ψ 0 t₀ :=
    (LipschitzWith.const (α := ℝ) b).lipschitzOnWith.absolutelyContinuousOnInterval.add
      (hαg.absolutelyContinuousOnInterval_intervalIntegral h0)
  have hJAC : AbsolutelyContinuousOnInterval J 0 t₀ :=
    hα.absolutelyContinuousOnInterval_intervalIntegral h0
  obtain ⟨C, hC⟩ := hJAC.exists_bound
  obtain ⟨K, hK⟩ := (Real.contDiff_exp.contDiffOn (s := Icc (-C) C)).exists_lipschitzOnWith
    one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hmaps : MapsTo (fun s => -J s) (uIcc 0 t₀) (Icc (-C) C) := by
    intro x hx
    have := hC x hx
    rw [Real.norm_eq_abs, abs_le] at this
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  have hEAC : AbsolutelyContinuousOnInterval (fun s => Real.exp (-J s)) 0 t₀ :=
    hK.comp_absolutelyContinuousOnInterval hmaps hJAC.neg
  have hPAC : AbsolutelyContinuousOnInterval P 0 t₀ := hψAC.fun_mul hEAC
  have hFTC := hPAC.integral_deriv_eq_sub
  have hderiv : ∀ᵐ x ∂(volume.restrict (Icc 0 t₀)), deriv P x ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hαg.ae_hasDerivAt_integral, hα.ae_hasDerivAt_integral] with x h1 h2 hx
    have hx' : x ∈ uIcc 0 t₀ := by rwa [uIcc_of_le ht₀]
    have dψ : HasDerivAt ψ (α x * g x) x := (h1 hx' 0 h0).const_add b
    have dE : HasDerivAt (fun s => Real.exp (-J s)) (Real.exp (-J x) * -α x) x :=
      (h2 hx' 0 h0).neg.exp
    have dP : HasDerivAt P (α x * g x * Real.exp (-J x) + ψ x * (Real.exp (-J x) * -α x)) x :=
      dψ.mul dE
    rw [dP.deriv]
    have hle : g x - ψ x ≤ 0 := sub_nonpos.2 (h x hx)
    have hpos : 0 ≤ α x * Real.exp (-J x) := mul_nonneg (hα0 x) (Real.exp_pos _).le
    have := mul_nonpos_of_nonneg_of_nonpos hpos hle
    linarith [this]
  have hint : ∫ x in 0..t₀, deriv P x ≤ 0 := by
    have := intervalIntegral.integral_nonneg_of_ae_restrict (f := fun x => -deriv P x) ht₀
      (hderiv.mono fun x hx => by simpa using hx)
    rw [intervalIntegral.integral_neg] at this
    linarith
  have hP0 : P 0 = b := by simp [hP, hψ, hJ]
  have hPt : P t₀ ≤ b := by linarith
  have hpos := Real.exp_pos (J t₀)
  calc ψ t₀ = P t₀ * Real.exp (J t₀) := by
        simp only [hP, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ b * Real.exp (J t₀) := mul_le_mul_of_nonneg_right hPt hpos.le

/-- The real interval integral over `0..s` of `toReal ∘ f` is the `toReal` of the lower Lebesgue
integral over `[0, s]`, for `f` a.e.-finite and a.e.-measurable on `[0, s]`. -/
theorem intervalIntegral_toReal_eq_toReal_setLIntegral_Icc {f : ℝ → ℝ≥0∞} {s : ℝ} (hs : 0 ≤ s)
    (hf : AEMeasurable f (volume.restrict (Icc 0 s)))
    (hfin : ∀ᵐ r ∂(volume.restrict (Icc 0 s)), f r < ∞) :
    ∫ r in 0..s, (f r).toReal = (∫⁻ r in Icc 0 s, f r).toReal := by
  rw [intervalIntegral.integral_of_le hs, ← integral_Icc_eq_integral_Ioc,
    integral_toReal hf hfin]

/-- Integral-form Gronwall inequality in `ℝ≥0∞`: if `F ≤ M < ∞` on `[0, t₀]`, `a` has finite
integral on `[0, t₀]`, and `F s ≤ β + ∫⁻_{[0,s]} a F` for all `s ∈ [0, t₀]`, then
`F t₀ ≤ β · exp (∫⁻_{[0,t₀]} a)`. No measurability of `F` is required. -/
theorem le_mul_exp_lintegral_of_le_add_lintegral {a F : ℝ → ℝ≥0∞} {β M : ℝ≥0∞} {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (ha : AEMeasurable a (volume.restrict (Icc 0 t₀)))
    (ha_fin : ∫⁻ r in Icc 0 t₀, a r ≠ ∞)
    (hM : M ≠ ∞) (hFM : ∀ s ∈ Icc 0 t₀, F s ≤ M)
    (h : ∀ s ∈ Icc 0 t₀, F s ≤ β + ∫⁻ r in Icc 0 s, a r * F r) :
    F t₀ ≤ β * EReal.exp (∫⁻ r in Icc 0 t₀, a r) := by
  set A := ∫⁻ r in Icc 0 t₀, a r with hA
  rcases eq_or_ne β ∞ with rfl | hβ
  · have hne : EReal.exp (A : EReal) ≠ 0 := by
      rw [Ne, EReal.exp_eq_zero_iff]
      exact EReal.coe_ennreal_ne_bot A
    rw [ENNReal.top_mul hne]
    exact le_top
  -- The monotone majorant `H`.
  set H : ℝ → ℝ≥0∞ := fun s => β + ∫⁻ r in Icc 0 s, a r * F r with hH
  have hHmono : Monotone H := fun s s' hss' =>
    add_le_add_right (lintegral_mono_set (Icc_subset_Icc_right hss')) _
  have hHmeas : Measurable H := hHmono.measurable
  have hHt : H t₀ ≠ ∞ := by
    have hle : H t₀ ≤ β + A * M := by
      refine add_le_add_right ?_ _
      calc ∫⁻ r in Icc 0 t₀, a r * F r ≤ ∫⁻ r in Icc 0 t₀, a r * M :=
            setLIntegral_mono' measurableSet_Icc fun r hr => mul_le_mul_right (hFM r hr) _
        _ = A * M := lintegral_mul_const' _ _ hM
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hβ, ENNReal.mul_ne_top ha_fin hM⟩) hle
  have hHfin : ∀ s ∈ Icc 0 t₀, H s ≠ ∞ := fun s hs => ne_top_of_le_ne_top hHt (hHmono hs.2)
  have haH_fin : ∀ s ∈ Icc 0 t₀, ∫⁻ r in Icc 0 s, a r * H r ≠ ∞ := by
    intro s hs
    have hle : ∫⁻ r in Icc 0 s, a r * H r ≤ A * H t₀ := calc
      _ ≤ ∫⁻ r in Icc 0 t₀, a r * H r := lintegral_mono_set (Icc_subset_Icc_right hs.2)
      _ ≤ ∫⁻ r in Icc 0 t₀, a r * H t₀ :=
          setLIntegral_mono' measurableSet_Icc fun r hr => mul_le_mul_right (hHmono hr.2) _
      _ = A * H t₀ := lintegral_mul_const' _ _ hHt
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ha_fin hHt) hle
  have hH_le : ∀ s ∈ Icc 0 t₀, H s ≤ β + ∫⁻ r in Icc 0 s, a r * H r := fun s hs =>
    add_le_add_right (setLIntegral_mono' measurableSet_Icc fun r hr =>
      mul_le_mul_right (h r ⟨hr.1, hr.2.trans hs.2⟩) _) _
  -- Finiteness and measurability on subintervals.
  have ha_lt : ∀ᵐ r ∂(volume.restrict (Icc 0 t₀)), a r < ∞ := ae_lt_top' ha ha_fin
  have hsub : ∀ s ∈ Icc 0 t₀, Icc 0 s ⊆ Icc 0 t₀ := fun s hs => Icc_subset_Icc_right hs.2
  have haH_meas : ∀ s ∈ Icc 0 t₀, AEMeasurable (fun r => a r * H r) (volume.restrict (Icc 0 s)) :=
    fun s hs => (ha.mono_measure (Measure.restrict_mono (hsub s hs) le_rfl)).mul
      hHmeas.aemeasurable
  have haH_lt : ∀ s ∈ Icc 0 t₀, ∀ᵐ r ∂(volume.restrict (Icc 0 s)), a r * H r < ∞ := by
    intro s hs
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub s hs) ha_lt,
      ae_restrict_mem measurableSet_Icc] with r hr hrs
    exact ENNReal.mul_lt_top hr (hHfin r ⟨hrs.1, hrs.2.trans hs.2⟩).lt_top
  have ht₀mem : t₀ ∈ Icc 0 t₀ := ⟨ht₀, le_rfl⟩
  -- Real-valued data.
  have hmul : (fun r => (a r).toReal * (H r).toReal) = fun r => (a r * H r).toReal :=
    funext fun r => ENNReal.toReal_mul.symm
  have hα : IntervalIntegrable (fun r => (a r).toReal) volume 0 t₀ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀).2
      (IntegrableOn.mono_set (integrable_toReal_of_lintegral_ne_top ha ha_fin)
        Ioc_subset_Icc_self)
  have hαg : IntervalIntegrable (fun r => (a r).toReal * (H r).toReal) volume 0 t₀ := by
    rw [hmul]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀).2
      (IntegrableOn.mono_set (integrable_toReal_of_lintegral_ne_top (haH_meas t₀ ht₀mem)
        (haH_fin t₀ ht₀mem)) Ioc_subset_Icc_self)
  have hreal : ∀ s ∈ Icc 0 t₀,
      (H s).toReal ≤ β.toReal + ∫ r in 0..s, (a r).toReal * (H r).toReal := by
    intro s hs
    rw [hmul, intervalIntegral_toReal_eq_toReal_setLIntegral_Icc hs.1 (haH_meas s hs)
      (haH_lt s hs), ← ENNReal.toReal_add hβ (haH_fin s hs)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hβ, haH_fin s hs⟩) (hH_le s hs)
  have key := add_intervalIntegral_le_mul_exp_of_le_add_intervalIntegral ht₀
    (fun x => ENNReal.toReal_nonneg) hα hαg hreal
  have hAint : ∫ r in 0..t₀, (a r).toReal = A.toReal :=
    intervalIntegral_toReal_eq_toReal_setLIntegral_Icc ht₀ ha ha_lt
  rw [hAint] at key
  have hHt_real : (H t₀).toReal ≤ β.toReal * Real.exp A.toReal := (hreal t₀ ht₀mem).trans key
  calc F t₀ ≤ H t₀ := h t₀ ht₀mem
    _ = ENNReal.ofReal (H t₀).toReal := (ENNReal.ofReal_toReal hHt).symm
    _ ≤ ENNReal.ofReal (β.toReal * Real.exp A.toReal) := ENNReal.ofReal_le_ofReal hHt_real
    _ = β * EReal.exp (A : EReal) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hβ,
          ← EReal.coe_ennreal_toReal ha_fin, EReal.exp_coe]

end YangMillsGlobal

end
