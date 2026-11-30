/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.CovariantLpContraction
public import YangMillsGlobal.Heat.BackwardRegularity
public import YangMillsGlobal.YMFlow.RoughBackgroundCovariantSmoothing

import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.ParametricIntegral
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

/-! # `L^q` bound for the first source derivative of the scalar heat kernel (internal) -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal: `L^q` bound, `1 ≤ q ≤ ∞`, for the first source derivative of the actual
scalar covariant heat kernel, moved onto the kernel by covariant integration by parts. -/
theorem exists_eLpNorm_sourceDerivative_integral_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (j : Fin 2) {u : Torus2 → E},
      ContDiff ℝ 1 (u ∘ torusProj) → ∀ {q : ℝ≥0∞}, 1 ≤ q →
      eLpNorm (fun x => ∫ y, p s y t x (covD act (B s) j u y)) q volume ≤
        ENNReal.ofReal (C * Real.sqrt (1 + sourceCovariantGradientControlSq S act B s t) /
          Real.sqrt (min s (t - s))) * eLpNorm u q volume := by
  obtain ⟨C₀, hC₀, hGrad⟩ :=
    exists_norm_covariantGradient_adjoint_le_gaussian_sourceControl
      (𝔨 := 𝔤) (E := E) (V := V) (n := n)
  refine ⟨32 * Real.pi * C₀, by positivity, ?_⟩
  intro S act hact hskew s t T B hB p hp hs hst ht hone j u hu q hq
  have hF : IsFundamentalSolOn (fun r => covLap act (B r)) T p := hp
  have hd : 0 < t - s := sub_pos.mpr hst
  have h8 : 0 < 8 * (t - s) := by positivity
  have hm : 0 < min s (t - s) := lt_min hs hd
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 32 * Real.pi * C₀ *
      Real.sqrt (1 + sourceCovariantGradientControlSq S act B s t) /
        Real.sqrt (min s (t - s)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  rw [← hKdef]
  -- regularity
  have hA : ContDiff ℝ 1 (B s ∘ torusProj) :=
    contDiff_torusLift_slice (hB.1.of_le (by simp)) ⟨hs, hst.le.trans ht⟩
  have hBc := continuous_of_continuous_comp_torusProj hA.continuous
  have huc := continuous_of_continuous_comp_torusProj hu.continuous
  have hcov : Continuous (covD act (B s) j u) := by
    have hAj := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).continuous.comp hBc
    have hEq : covD act (B s) j u = fun x => torusPartial j u x +
        act.toContinuousBilinearMap (B s x j) (u x) := by
      funext x; rw [covD, LinearMap.toContinuousBilinearMap_apply]
    rw [hEq]
    exact (continuous_torusPartial hu j).add
      ((act.toContinuousBilinearMap.continuous.comp hAj).clm_apply huc)
  have hpair := continuous_fundamentalSol_spatial_pair_lp hF hs hst ht
  have hIntegral : Continuous (fun x => ∫ y, p s y t x (covD act (B s) j u y)) := by
    have hcont : Continuous
        (fun z : Torus2 × Torus2 => p s z.2 t z.1 (covD act (B s) j u z.2)) :=
      (hpair.comp continuous_swap).clm_apply (hcov.comp continuous_snd)
    simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
      (μ := (volume : Measure Torus2)) (s := univ) hcont isCompact_univ
  have hHx (x : Torus2) :
      Continuous (fun y => torusHeatKernel (8 * (t - s)) (x - y)) :=
    (continuous_torusHeatKernel h8).comp (continuous_const.sub continuous_id)
  -- pointwise bound
  have hpw (x : Torus2) : ‖∫ y, p s y t x (covD act (B s) j u y)‖ ≤
      K * ∫ y, torusHeatKernel (8 * (t - s)) (x - y) * ‖u y‖ := by
    have hI : Continuous (fun y => p s y t x (covD act (B s) j u y)) :=
      (hpair.comp (continuous_id.prodMk continuous_const)).clm_apply hcov
    have hHu : Continuous (fun y => torusHeatKernel (8 * (t - s)) (x - y) * ‖u y‖) :=
      (hHx x).mul huc.norm
    set a := ∫ y, p s y t x (covD act (B s) j u y) with ha
    by_cases ha0 : a = 0
    · rw [ha0, norm_zero]
      exact mul_nonneg hK0 (integral_nonneg fun y =>
        mul_nonneg (torusHeatKernel_pos h8 _).le (norm_nonneg _))
    have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    have hibp := integral_inner_isCovHeatKernel_covD_eq_neg_source S act hskew hB hp hs hst
      ht hu j x a
    have hlhs : ∫ y, inner ℝ a (p s y t x (covD act (B s) j u y)) = ‖a‖ ^ 2 := by
      change (∫ y, (innerSL ℝ a) (p s y t x (covD act (B s) j u y))) = ‖a‖ ^ 2
      rw [(innerSL ℝ a).integral_comp_comm
        (hI.integrable_of_hasCompactSupport (.of_compactSpace _)), ← ha]
      exact real_inner_self_eq_norm_sq a
    have hbound (y : Torus2) :
        ‖inner ℝ (covD act (B s) j (fun z => (p s z t x).adjoint a) y) (u y)‖ ≤
          K * ‖a‖ * (torusHeatKernel (8 * (t - s)) (x - y) * ‖u y‖) := by
      refine (norm_inner_le_norm _ _).trans ?_
      have h1 : ‖covD act (B s) j (fun z => (p s z t x).adjoint a) y‖ ≤
          ‖covariantGradient act (B s) (fun z => (p s z t x).adjoint a) y‖ :=
        PiLp.norm_apply_le (covariantGradient act (B s) (fun z => (p s z t x).adjoint a) y) j
      have h2 := hGrad S act hact hskew hB hp hs hst ht hone y x a
      have h3 := exp_neg_norm_sq_le_torusHeatKernel hd (x - y)
      rw [← dist_eq_norm] at h3
      have h4 : ‖covariantGradient act (B s) (fun z => (p s z t x).adjoint a) y‖ ≤
          K * ‖a‖ * torusHeatKernel (8 * (t - s)) (x - y) := by
        calc _ ≤ _ := h2
          _ ≤ C₀ * Real.sqrt (1 + sourceCovariantGradientControlSq S act B s t) * ‖a‖ *
                (32 * Real.pi * (t - s) * torusHeatKernel (8 * (t - s)) (x - y)) /
                  (Real.sqrt (min s (t - s)) * (t - s)) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)
          _ = _ := by
            rw [hKdef]
            field_simp [hd.ne', (Real.sqrt_pos.2 hm).ne']
      calc _ ≤ K * ‖a‖ * torusHeatKernel (8 * (t - s)) (x - y) * ‖u y‖ :=
            mul_le_mul_of_nonneg_right (h1.trans h4) (norm_nonneg _)
        _ = _ := by ring
    have hint : ‖a‖ ^ 2 ≤ K * ‖a‖ * ∫ y, torusHeatKernel (8 * (t - s)) (x - y) * ‖u y‖ := by
      have hneg : ‖a‖ ^ 2 = -∫ y, inner ℝ (covD act (B s) j
          (fun z => (p s z t x).adjoint a) y) (u y) := hlhs.symm.trans hibp
      calc ‖a‖ ^ 2 = ‖(‖a‖ ^ 2 : ℝ)‖ := (Real.norm_of_nonneg (by positivity)).symm
        _ = ‖∫ y, inner ℝ (covD act (B s) j (fun z => (p s z t x).adjoint a) y) (u y)‖ := by
            rw [hneg, norm_neg]
        _ ≤ ∫ y, K * ‖a‖ * (torusHeatKernel (8 * (t - s)) (x - y) * ‖u y‖) :=
            norm_integral_le_of_norm_le
              ((hHu.const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _))
              (Eventually.of_forall hbound)
        _ = _ := integral_const_mul _ _
    refine le_of_mul_le_mul_left ?_ hapos
    calc ‖a‖ * ‖a‖ = ‖a‖ ^ 2 := (sq _).symm
      _ ≤ _ := hint
      _ = _ := by ring
  -- reuse #373 with `E := ℝ`, `g := ‖u‖`
  let g : C(Torus2, ℝ) := ⟨fun y => ‖u y‖, huc.norm⟩
  have hkc : Continuous (fun z : Torus2 × Torus2 =>
      torusHeatKernel (8 * (t - s)) (z.2 - z.1) • ContinuousLinearMap.id ℝ ℝ) :=
    ((continuous_torusHeatKernel h8).comp (continuous_snd.sub continuous_fst)).smul
      continuous_const
  have hkle (y x : Torus2) :
      ‖torusHeatKernel (8 * (t - s)) (x - y) • ContinuousLinearMap.id ℝ ℝ‖ ≤
        torusHeatKernel (8 * (t - s)) (x - y) := by
    rw [norm_smul, Real.norm_of_nonneg (torusHeatKernel_pos h8 _).le]
    exact mul_le_of_le_one_right (torusHeatKernel_pos h8 _).le ContinuousLinearMap.norm_id_le
  have hconv := eLpNorm_integral_le_of_norm_le_torusHeatKernel (E := ℝ) h8
    (k := fun y x => torusHeatKernel (8 * (t - s)) (x - y) • ContinuousLinearMap.id ℝ ℝ)
    hkc hkle g hq
  have hfun : (fun x => ∫ y, (torusHeatKernel (8 * (t - s)) (x - y) •
      ContinuousLinearMap.id ℝ ℝ) (g y)) =
        fun x => ∫ y, torusHeatKernel (8 * (t - s)) (x - y) * ‖u y‖ := by
    funext x; simp [g]
  rw [hfun] at hconv
  have hg : eLpNorm g q volume = eLpNorm u q volume :=
    eLpNorm_norm u huc.aestronglyMeasurable
  rw [hg] at hconv
  calc eLpNorm (fun x => ∫ y, p s y t x (covD act (B s) j u y)) q volume
      ≤ eLpNorm (fun x => K * ∫ y, torusHeatKernel (8 * (t - s)) (x - y) * ‖u y‖) q volume :=
        eLpNorm_mono_real hIntegral.aestronglyMeasurable hpw
    _ = ENNReal.ofReal K * eLpNorm (fun x => ∫ y, torusHeatKernel (8 * (t - s)) (x - y) *
          ‖u y‖) q volume := by
        rw [← Real.enorm_of_nonneg hK0]
        let convolution (x : Torus2) :=
          ∫ y, torusHeatKernel (8 * (t - s)) (x - y) * ‖u y‖
        have hsmul : (fun x => K * convolution x) = K • convolution := by
          funext x
          rw [Pi.smul_apply, smul_eq_mul]
        change eLpNorm (fun x => K * convolution x) q volume =
          ‖K‖ₑ * eLpNorm convolution q volume
        rw [hsmul, eLpNorm_const_smul]
    _ ≤ _ := by gcongr

/-- The `p = 4` case. -/
theorem exists_eLpNorm_four_sourceDerivative_integral_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (j : Fin 2) {u : Torus2 → E},
      ContDiff ℝ 1 (u ∘ torusProj) →
      eLpNorm (fun x => ∫ y, p s y t x (covD act (B s) j u y)) 4 volume ≤
        ENNReal.ofReal (C * Real.sqrt (1 + sourceCovariantGradientControlSq S act B s t) /
          Real.sqrt (min s (t - s))) * eLpNorm u 4 volume := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_sourceDerivative_integral_le (n := n) (𝔤 := 𝔤)
    (E := E) (V := V)
  exact ⟨C, hC, fun S act hact hskew _ _ _ _ hB _ hp hs hst ht hone j _ hu =>
    h S act hact hskew hB hp hs hst ht hone j hu (by norm_num)⟩

end YangMillsGlobal.Proofs

end
