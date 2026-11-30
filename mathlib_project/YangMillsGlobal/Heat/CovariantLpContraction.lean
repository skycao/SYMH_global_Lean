/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # `L^p` contraction of the scalar covariant heat operator (internal; L6038, L6605–6675) -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal.Proofs

/-- Jensen for a positive mass-one weight, in Hölder form. -/
private theorem integral_mul_rpow_le_of_integral_eq_one {K f : Torus2 → ℝ}
    (hK : Continuous K) (hK₀ : ∀ y, 0 < K y) (hK₁ : ∫ y, K y = 1)
    (hf : Continuous f) (hf₀ : ∀ y, 0 ≤ f y) {r : ℝ} (hr : 1 ≤ r) :
    (∫ y, K y * f y) ^ r ≤ ∫ y, K y * f y ^ r := by
  rcases hr.eq_or_lt with rfl | hr₁
  · simp only [Real.rpow_one, le_refl]
  let q := Real.conjExponent r
  have hpq : r.HolderConjugate q := Real.HolderConjugate.conjExponent hr₁
  have hr₀ : 0 < r := zero_lt_one.trans hr₁
  have hsum : q⁻¹ + r⁻¹ = 1 := by have := hpq.one_sub_inv; linarith
  have hmem {h : Torus2 → ℝ} (hh : Continuous h) (s : ℝ) : MemLp h (ENNReal.ofReal s) volume :=
    (hh.memLp_top_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) volume).mono_exponent
      le_top
  have ha : Continuous (fun y => K y ^ q⁻¹) :=
    hK.rpow_const fun _ => Or.inr (inv_nonneg.mpr hpq.symm.nonneg)
  have hb : Continuous (fun y => K y ^ r⁻¹ * f y) :=
    (hK.rpow_const fun _ => Or.inr (inv_nonneg.mpr hr₀.le)).mul hf
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hpq.symm
    (Eventually.of_forall fun y => Real.rpow_nonneg (hK₀ y).le _)
    (Eventually.of_forall fun y => mul_nonneg (Real.rpow_nonneg (hK₀ y).le _) (hf₀ y))
    (hmem ha q) (hmem hb r)
  have hab : (fun y => K y ^ q⁻¹ * (K y ^ r⁻¹ * f y)) = fun y => K y * f y := by
    funext y
    rw [← mul_assoc, ← Real.rpow_add (hK₀ y), hsum, Real.rpow_one]
  have haq : (fun y => (K y ^ q⁻¹) ^ q) = fun y => K y := by
    funext y
    rw [← Real.rpow_mul (hK₀ y).le, inv_mul_cancel₀ hpq.symm.ne_zero, Real.rpow_one]
  have hbr : (fun y => (K y ^ r⁻¹ * f y) ^ r) = fun y => K y * f y ^ r := by
    funext y
    rw [Real.mul_rpow (Real.rpow_nonneg (hK₀ y).le _) (hf₀ y), ← Real.rpow_mul (hK₀ y).le,
      inv_mul_cancel₀ hr₀.ne', Real.rpow_one]
  rw [hab, haq, hbr, hK₁, Real.one_rpow, one_mul] at hH
  have hI₀ : 0 ≤ ∫ y, K y * f y := integral_nonneg fun y => mul_nonneg (hK₀ y).le (hf₀ y)
  have hJ₀ : 0 ≤ ∫ y, K y * f y ^ r :=
    integral_nonneg fun y => mul_nonneg (hK₀ y).le (Real.rpow_nonneg (hf₀ y) _)
  calc
    (∫ y, K y * f y) ^ r ≤ ((∫ y, K y * f y ^ r) ^ (1 / r)) ^ r :=
      Real.rpow_le_rpow hI₀ hH hr₀.le
    _ = ∫ y, K y * f y ^ r := by
      rw [← Real.rpow_mul hJ₀, one_div_mul_cancel hr₀.ne', Real.rpow_one]

/-- Internal conditional helper: a jointly continuous operator kernel dominated by the
mass-one torus heat kernel is an `L^p` contraction on continuous data, `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_integral_le_of_norm_le_torusHeatKernel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {r : ℝ} (hr : 0 < r) {k : Torus2 → Torus2 → E →L[ℝ] E}
    (hk : Continuous (fun z : Torus2 × Torus2 => k z.1 z.2))
    (hkle : ∀ y x, ‖k y x‖ ≤ torusHeatKernel r (x - y))
    (g : C(Torus2, E)) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eLpNorm (fun x => ∫ y, k y x (g y)) q volume ≤ eLpNorm g q volume := by
  have hKc : Continuous (fun z : Torus2 × Torus2 => torusHeatKernel r (z.1 - z.2)) :=
    (continuous_torusHeatKernel hr).comp (continuous_fst.sub continuous_snd)
  have hKrow (x : Torus2) : Continuous (fun y => torusHeatKernel r (x - y)) :=
    (continuous_torusHeatKernel hr).comp (continuous_const.sub continuous_id)
  have hrow (x : Torus2) : ∫ y, torusHeatKernel r (x - y) = 1 := by
    rw [integral_sub_left_eq_self (torusHeatKernel r) volume x, integral_torusHeatKernel hr]
  have hcol (y : Torus2) : ∫ x, torusHeatKernel r (x - y) = 1 := by
    rw [integral_sub_right_eq_self (torusHeatKernel r) y, integral_torusHeatKernel hr]
  have hu : Continuous (fun x => ∫ y, k y x (g y)) := by
    have hcont : Continuous (fun z : Torus2 × Torus2 => k z.2 z.1 (g z.2)) :=
      (hk.comp continuous_swap).clm_apply (g.continuous.comp continuous_snd)
    simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
      (μ := (volume : Measure Torus2)) (s := univ) hcont isCompact_univ
  have hpt (x : Torus2) :
      ‖∫ y, k y x (g y)‖ ≤ ∫ y, torusHeatKernel r (x - y) * ‖g y‖ :=
    norm_integral_le_of_norm_le
      (((hKrow x).mul g.continuous.norm).integrable_of_hasCompactSupport (.of_compactSpace _))
      (Eventually.of_forall fun y => ((k y x).le_opNorm (g y)).trans
        (mul_le_mul_of_nonneg_right (hkle y x) (norm_nonneg _)))
  by_cases hqtop : q = ⊤
  · subst hqtop
    rw [eLpNorm_exponent_top hu.aestronglyMeasurable,
      eLpNorm_exponent_top g.continuous.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_enorm_bound (Eventually.of_forall fun x => ?_)
    set M := eLpNormEssSup g volume
    rcases eq_top_or_lt_top M with hM | hM
    · rw [hM]; exact le_top
    have hgM : ∀ᵐ y ∂(volume : Measure Torus2), ‖g y‖ ≤ M.toReal := by
      filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := volume)] with y hy
      rw [← ofReal_norm] at hy
      exact (ENNReal.ofReal_le_iff_le_toReal hM.ne).mp hy
    have hux : ‖∫ y, k y x (g y)‖ ≤ M.toReal :=
      calc
        _ ≤ ∫ y, torusHeatKernel r (x - y) * ‖g y‖ := hpt x
        _ ≤ ∫ y, torusHeatKernel r (x - y) * M.toReal := by
          refine integral_mono_ae
            (((hKrow x).mul g.continuous.norm).integrable_of_hasCompactSupport
              (.of_compactSpace _))
            (((hKrow x).mul continuous_const).integrable_of_hasCompactSupport
              (.of_compactSpace _)) ?_
          filter_upwards [hgM] with y hy
          exact mul_le_mul_of_nonneg_left hy (torusHeatKernel_pos hr _).le
        _ = M.toReal := by rw [integral_mul_const, hrow x, one_mul]
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal hux).trans ENNReal.ofReal_toReal_le
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hρ : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqtop hq
  have hρ0 : 0 ≤ q.toReal := zero_le_one.trans hρ
  have hlin {f : Torus2 → E} (hf : Continuous f) :
      ∫⁻ x, ‖f x‖ₑ ^ q.toReal = ENNReal.ofReal (∫ x, ‖f x‖ ^ q.toReal) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      ((hf.norm.rpow_const fun _ => Or.inr hρ0).integrable_of_hasCompactSupport
        (.of_compactSpace _))
      (ae_of_all _ fun x => Real.rpow_nonneg (norm_nonneg _) _)]
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hρ0]
  have hreal : (∫ x, ‖∫ y, k y x (g y)‖ ^ q.toReal) ≤ ∫ y, ‖g y‖ ^ q.toReal := by
    let G (x y : Torus2) := torusHeatKernel r (x - y) * ‖g y‖ ^ q.toReal
    have hG : Continuous (Function.uncurry G) :=
      hKc.mul ((g.continuous.comp continuous_snd).norm.rpow_const fun _ => Or.inr hρ0)
    have hI : Integrable (Function.uncurry G) (volume.prod volume) :=
      hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      _ ≤ ∫ x, ∫ y, G x y := by
        refine integral_mono_of_nonneg
          (ae_of_all _ fun x => Real.rpow_nonneg (norm_nonneg _) _)
          hI.integral_prod_left (ae_of_all _ fun x => ?_)
        calc
          ‖∫ y, k y x (g y)‖ ^ q.toReal
              ≤ (∫ y, torusHeatKernel r (x - y) * ‖g y‖) ^ q.toReal :=
            Real.rpow_le_rpow (norm_nonneg _) (hpt x) hρ0
          _ ≤ ∫ y, G x y :=
            integral_mul_rpow_le_of_integral_eq_one (hKrow x)
              (fun y => torusHeatKernel_pos hr _) (hrow x) g.continuous.norm
              (fun y => norm_nonneg _) hρ
      _ = ∫ y, ∫ x, G x y := integral_integral_swap hI
      _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [G]
        rw [integral_mul_const, hcol y, one_mul]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqtop hu.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqtop g.continuous.aestronglyMeasurable,
    hlin hu, hlin g.continuous]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hreal) (one_div_nonneg.mpr hρ0)

/-- At fixed positive times a fundamental solution is jointly continuous in both spatial
variables. -/
theorem continuous_fundamentalSol_spatial_pair_lp
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {L : ℝ → (Torus2 → W) → Torus2 → W} {T s t : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → W →L[ℝ] W}
    (hp : IsFundamentalSolOn L T p) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
    Continuous (fun z : Torus2 × Torus2 => p s z.1 t z.2) := by
  apply (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
  let Q (v : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := (s, v.1, t, v.2)
  have hQ : Continuous Q :=
    continuous_const.prodMk (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  exact continuousOn_univ.mp (hp.1.continuousOn.comp hQ.continuousOn
    (fun _ _ => ⟨hs, hst, ht⟩))

variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (L6038, L6605–6675): on every strictly positive lag the actual scalar covariant
heat operator is an `L^p` contraction on continuous data, for every `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_integral_covHeatKernel_apply_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act T B p) (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    (g : C(Torus2, E)) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eLpNorm (fun x => ∫ y, p s y t x (g y)) q volume ≤ eLpNorm g q volume := by
  have hB₁ : ∀ r ∈ Ioo s t, ContDiff ℝ 1 (B r ∘ torusProj) := fun r hr =>
    contDiff_torusLift_slice (hB.1.of_le (by simp)) ⟨hs.trans hr.1, hr.2.le.trans ht⟩
  exact eLpNorm_integral_le_of_norm_le_torusHeatKernel (sub_pos.mpr hst)
    (continuous_fundamentalSol_spatial_pair_lp (show IsFundamentalSolOn _ _ _ from hp) hs hst ht)
    (fun y x => norm_isCovHeatKernel_le_torusHeatKernel_of_skew act hskew hp hs hst ht hB₁ y x)
    g hq

end YangMillsGlobal.Proofs

end
