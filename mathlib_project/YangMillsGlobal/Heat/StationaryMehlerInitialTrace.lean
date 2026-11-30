/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryComparison
public import Mathlib.MeasureTheory.Integral.Pi

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-!
# Initial trace of the stationary curvature Mehler kernel 𝔰_X^F (real spectral form)

Source: `Yang-Mills_Global.tex` (L5363–5365) 𝔪_λ(0) = δ₀ and Def `s_B_eq` (L5405–5408)
𝔰_X^F(0) = δ₀ Id_{E²}, base point (0, 0) (L5343). Weak form against compactly supported
continuous E²-valued test functions on ℝ². The mass of 𝔪_λ(t) is 1/cosh(λt), and the weak limit
at t ↓ 0 is δ₀.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace YangMillsGlobal

/-! ## Plane Gaussians -/

theorem continuous_planeSq : Continuous planeSq := by
  unfold planeSq; fun_prop

theorem planeSq_smul (c : ℝ) (x : Fin 2 → ℝ) : planeSq (c • x) = c ^ 2 * planeSq x := by
  simp only [planeSq, Pi.smul_apply, smul_eq_mul]; ring

theorem exp_neg_mul_planeSq_eq_prod (b : ℝ) (x : Fin 2 → ℝ) :
    Real.exp (-(b * planeSq x)) = ∏ i, Real.exp (-b * x i ^ 2) := by
  rw [Fin.prod_univ_two, ← Real.exp_add, planeSq]; congr 1; ring

theorem integrable_exp_neg_mul_planeSq {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Fin 2 → ℝ => Real.exp (-(b * planeSq x))) :=
  (Integrable.fintype_prod (f := fun (_ : Fin 2) (y : ℝ) => Real.exp (-b * y ^ 2))
    (fun _ => integrable_exp_neg_mul_sq hb)).congr
      (ae_of_all _ fun x => (exp_neg_mul_planeSq_eq_prod b x).symm)

theorem integral_exp_neg_mul_planeSq {b : ℝ} (hb : 0 < b) :
    ∫ x : Fin 2 → ℝ, Real.exp (-(b * planeSq x)) = Real.pi / b := by
  calc ∫ x : Fin 2 → ℝ, Real.exp (-(b * planeSq x))
      = ∫ x : Fin 2 → ℝ, ∏ i, (fun (_ : Fin 2) (y : ℝ) => Real.exp (-b * y ^ 2)) i (x i) := by
        simp only [exp_neg_mul_planeSq_eq_prod b]
    _ = ∏ _i : Fin 2, ∫ y : ℝ, Real.exp (-b * y ^ 2) :=
      integral_fintype_prod_eq_prod (μ := fun _ : Fin 2 => (volume : Measure ℝ))
        (fun _ y => Real.exp (-b * y ^ 2))
    _ = Real.pi / b := by
        rw [Fin.prod_univ_two, integral_gaussian, Real.mul_self_sqrt (div_pos Real.pi_pos hb).le]

/-- Gaussian rescaling x = b^{-1/2} y. -/
theorem integral_gauss_smul_eq_rescaled {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : ℝ) {b : ℝ} (hb : 0 < b) (g : (Fin 2 → ℝ) → F) :
    ∫ x, (a * Real.exp (-(b * planeSq x))) • g x =
      (a / b) • ∫ y, Real.exp (-planeSq y) • g ((Real.sqrt b)⁻¹ • y) := by
  have hR : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  set f : (Fin 2 → ℝ) → F := fun y => Real.exp (-planeSq y) • g ((Real.sqrt b)⁻¹ • y) with hf
  have hcomp : ∀ x, f (Real.sqrt b • x) = Real.exp (-(b * planeSq x)) • g x := fun x => by
    simp only [hf, planeSq_smul, Real.sq_sqrt hb.le, inv_smul_smul₀ hR.ne']
  have hscale := Measure.integral_comp_smul volume f (Real.sqrt b)
  simp only [hcomp, Module.finrank_fin_fun, Real.sq_sqrt hb.le, abs_inv, abs_of_pos hb]
    at hscale
  simp only [mul_smul]
  rw [integral_smul, hscale, smul_smul, div_eq_mul_inv]

/-! ## Mehler normalisation, all real λ -/

/-- a/b = 1/(π cosh λt); the mass of 𝔪_λ(t) is π a/b = 1/cosh(λt) (λ = 0: mass 1). -/
theorem mehlerAmp_div_mehlerRate (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    mehlerAmp lam t / mehlerRate lam t = 1 / (Real.pi * Real.cosh (lam * t)) := by
  by_cases hlam : lam = 0
  · subst hlam
    rw [mehlerAmp_zero, mehlerRate_zero, zero_mul, Real.cosh_zero]
    field_simp
  · have hs : Real.sinh (lam * t) ≠ 0 := fun h =>
      mul_ne_zero hlam ht.ne' (Real.sinh_injective (h.trans Real.sinh_zero.symm))
    have hc : Real.cosh (lam * t) ≠ 0 := (Real.cosh_pos _).ne'
    rw [mehlerAmp_of_ne hlam, mehlerRate_of_ne hlam]
    field_simp

theorem mehlerRate_pos (lam : ℝ) {t : ℝ} (ht : 0 < t) : 0 < mehlerRate lam t :=
  (by rw [mehlerRate_zero]; positivity : 0 < mehlerRate 0 t).trans_le (mehlerRate_ge_heat lam ht)

theorem tendsto_mehlerAmp_div_mehlerRate (lam : ℝ) :
    Tendsto (fun t => mehlerAmp lam t / mehlerRate lam t) (𝓝[>] 0) (𝓝 (1 / Real.pi)) := by
  have hc : Continuous fun t : ℝ => 1 / (Real.pi * Real.cosh (lam * t)) :=
    continuous_const.div
      (continuous_const.mul (Real.continuous_cosh.comp (continuous_const.mul continuous_id)))
      fun t => mul_ne_zero Real.pi_ne_zero (Real.cosh_pos _).ne'
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simp only [mul_zero, Real.cosh_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact (mehlerAmp_div_mehlerRate lam ht).symm

/-- b^{-1/2} ≤ 2√t → 0, from b ≥ 1/(4t). -/
theorem tendsto_inv_sqrt_mehlerRate (lam : ℝ) :
    Tendsto (fun t => (Real.sqrt (mehlerRate lam t))⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have hg : Tendsto (fun t : ℝ => Real.sqrt (4 * t)) (𝓝[>] 0) (𝓝 0) := by
    have h₄ : Continuous (fun t : ℝ => 4 * t) := continuous_const.mul continuous_id
    have h := ((Real.continuous_sqrt.comp h₄).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [Function.comp_def, mul_zero, Real.sqrt_zero] using h
  refine squeeze_zero' (Eventually.of_forall fun t => inv_nonneg.2 (Real.sqrt_nonneg _)) ?_ hg
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have h4 : 0 < 1 / (4 * t) := by positivity
  have hb : 1 / (4 * t) ≤ mehlerRate lam t :=
    (mehlerRate_zero t).symm.trans_le (mehlerRate_ge_heat lam ht)
  rw [← Real.sqrt_inv]
  refine Real.sqrt_le_sqrt ?_
  have h := inv_anti₀ h4 hb
  rwa [one_div, inv_inv] at h

/-! ## Scalar initial trace -/

theorem tendsto_integral_gauss_smul_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {g : (Fin 2 → ℝ) → F} (hg : Continuous g) {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M)
    {l : Filter ℝ} [l.IsCountablyGenerated] {c : ℝ → ℝ} (hc : Tendsto c l (𝓝 0)) :
    Tendsto (fun s => ∫ y, Real.exp (-planeSq y) • g (c s • y)) l (𝓝 (Real.pi • g 0)) := by
  have hint : Integrable (fun y : Fin 2 → ℝ => Real.exp (-planeSq y)) := by
    simpa using integrable_exp_neg_mul_planeSq one_pos
  have hlim : (∫ y : Fin 2 → ℝ, Real.exp (-planeSq y) • g 0) = Real.pi • g 0 := by
    rw [integral_smul_const]
    congr 1
    simpa using integral_exp_neg_mul_planeSq one_pos
  rw [← hlim]
  refine tendsto_integral_filter_of_dominated_convergence (fun y => Real.exp (-planeSq y) * M)
    (Eventually.of_forall fun s => ?_) (Eventually.of_forall fun s => ae_of_all _ fun y => ?_)
    (hint.mul_const M) (ae_of_all _ fun y => ?_)
  · have hscale : Continuous (fun y : Fin 2 → ℝ => c s • y) :=
      continuous_id.const_smul (c s)
    exact ((Real.continuous_exp.comp continuous_planeSq.neg).smul
      (hg.comp hscale)).aestronglyMeasurable
  · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hM _) (Real.exp_pos _).le
  · have hy : Tendsto (fun s => c s • y) l (𝓝 0) := by simpa using hc.smul_const y
    exact ((hg.tendsto 0).comp hy).const_smul (Real.exp (-planeSq y))

theorem integrable_mehlerKernel_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (lam : ℝ) {t : ℝ} (ht : 0 < t) {g : (Fin 2 → ℝ) → F} (hg : Continuous g) {M : ℝ}
    (hM : ∀ x, ‖g x‖ ≤ M) : Integrable (fun x => mehlerKernel lam t x • g x) := by
  refine Integrable.mono' (((integrable_exp_neg_mul_planeSq (mehlerRate_pos lam ht)).const_mul
    (mehlerAmp lam t)).mul_const M) ?_ (ae_of_all _ fun x => ?_)
  · exact ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_planeSq).neg)).smul hg).aestronglyMeasurable
  · rw [norm_smul, Real.norm_of_nonneg (mehlerKernel_pos lam ht x).le]
    exact mul_le_mul_of_nonneg_left (hM x) (mehlerKernel_pos lam ht x).le

/-- (L5363–5365) 𝔪_λ(t) → δ₀ as t ↓ 0, every real λ (λ = 0: heat kernel), against bounded
continuous vector-valued functions. -/
theorem tendsto_integral_mehlerKernel_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (lam : ℝ) {g : (Fin 2 → ℝ) → F} (hg : Continuous g)
    {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) :
    Tendsto (fun t => ∫ x, mehlerKernel lam t x • g x) (𝓝[>] 0) (𝓝 (g 0)) := by
  have h := (tendsto_mehlerAmp_div_mehlerRate lam).smul
    (tendsto_integral_gauss_smul_comp hg hM (tendsto_inv_sqrt_mehlerRate lam))
  rw [smul_smul, one_div, inv_mul_cancel₀ Real.pi_ne_zero, one_smul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact (integral_gauss_smul_eq_rescaled _ (mehlerRate_pos lam ht) g).symm

/-! ## Initial trace of 𝔰_X^F -/

section StationaryTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {T : E →ₗ[ℝ] E} (hT : ∀ u v : E, inner ℝ (T u) v = -inner ℝ u (T v))

/-- Internal bounded-test form of the initial trace of 𝔰_X^F. -/
theorem tendsto_integral_stationaryMehlerF_of_bounded {φ : (Fin 2 → ℝ) → OneFormVal E}
    (hφ : Continuous φ) {C : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C) :
    Tendsto (fun t => ∫ x, stationaryMehlerF T hT t x (φ x)) (𝓝[>] 0) (𝓝 (φ 0)) := by
  have hg (i : Fin (Module.finrank ℝ (OneFormVal E))) :
      Continuous fun x => inner ℝ (rotEigBasis T hT i) (φ x) • rotEigBasis T hT i := by
    have hb : Continuous (fun _ : Fin 2 → ℝ => rotEigBasis T hT i) := continuous_const
    have hi : Continuous (fun x => inner ℝ (rotEigBasis T hT i) (φ x)) := hb.inner hφ
    exact hi.smul hb
  have hgM (i : Fin (Module.finrank ℝ (OneFormVal E))) (x : Fin 2 → ℝ) :
      ‖inner ℝ (rotEigBasis T hT i) (φ x) • rotEigBasis T hT i‖ ≤ C := by
    have hb1 : ‖rotEigBasis T hT i‖ = 1 := (rotEigBasis T hT).orthonormal.1 i
    rw [norm_smul, hb1, mul_one, Real.norm_eq_abs]
    calc |inner ℝ (rotEigBasis T hT i) (φ x)| ≤ ‖rotEigBasis T hT i‖ * ‖φ x‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ C := by rw [hb1, one_mul]; exact hC x
  have hexp (i : Fin (Module.finrank ℝ (OneFormVal E))) :
      Tendsto (fun t => Real.exp (2 * rotEigVal T hT i * t)) (𝓝[>] 0) (𝓝 1) := by
    have hi : Continuous (fun t : ℝ => 2 * rotEigVal T hT i * t) :=
      continuous_const.mul continuous_id
    have h := ((Real.continuous_exp.comp hi).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [Function.comp_def, mul_zero, Real.exp_zero] using h
  have hsum := tendsto_finsetSum Finset.univ fun i _ =>
    (hexp i).smul (tendsto_integral_mehlerKernel_smul (rotEigVal T hT i) (hg i) (hgM i))
  have hlim : (∑ i, (1 : ℝ) • (inner ℝ (rotEigBasis T hT i) (φ 0) • rotEigBasis T hT i))
      = φ 0 := by
    simpa only [one_smul] using (rotEigBasis T hT).sum_repr' (φ 0)
  rw [hlim] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [stationaryMehlerF_apply, mul_smul]
  rw [integral_finsetSum Finset.univ
    (f := fun i x => Real.exp (2 * rotEigVal T hT i * t) •
      (mehlerKernel (rotEigVal T hT i) t x •
        (inner ℝ (rotEigBasis T hT i) (φ x) • rotEigBasis T hT i)))
    (fun i _ => (integrable_mehlerKernel_smul (rotEigVal T hT i) ht (hg i) (hgM i)).smul
      (Real.exp (2 * rotEigVal T hT i * t)))]
  simp only [integral_smul]

/-- 𝔰_X^F(0) = δ₀ Id_{E²} (L5405–5408, base point (0, 0)), weak form: for every compactly
supported continuous φ : ℝ² → E², ∫ 𝔰_X^F(t, x) φ(x) dx → φ(0) as t ↓ 0. -/
theorem tendsto_integral_stationaryMehlerF {φ : (Fin 2 → ℝ) → OneFormVal E}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Tendsto (fun t => ∫ x, stationaryMehlerF T hT t x (φ x)) (𝓝[>] 0) (𝓝 (φ 0)) := by
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
  exact tendsto_integral_stationaryMehlerF_of_bounded hT hφ hC

end StationaryTrace

end YangMillsGlobal

end
