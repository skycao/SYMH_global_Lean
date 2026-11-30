/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalKernelDyadicSmoothing

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Heat.KernelRowBounds
import YangMillsGlobal.Heat.PositiveTimeParametrix
import YangMillsGlobal.Heat.RoughStartScalarLp
import YangMillsGlobal.YMFlow.FlatHeat.KernelFisher

/-!
# Spatial increments of flat heat tests

The spatial translation of a flat heat test is controlled by the integrated first derivatives
of the torus heat kernel. The squared increment uses the heat row's Fisher estimate and its
small-time pointwise Gaussian bound.
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal

private noncomputable def spatialHeatGradient (r : ℝ) (x : Torus2) :
    (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ∑ j : Fin 2, torusPartial j (torusHeatKernel r) x • ContinuousLinearMap.proj j

private theorem spatialHeatGradient_apply (r : ℝ) (x : Torus2) (v : Fin 2 → ℝ) :
    spatialHeatGradient r x v =
      ∑ j : Fin 2, v j * torusPartial j (torusHeatKernel r) x := by
  change (∑ j : Fin 2,
      (torusPartial j (torusHeatKernel r) x • ContinuousLinearMap.proj j) v) = _
  simp [smul_eq_mul, mul_comm]

private theorem contDiff_torusHeatKernel_comp_torusProj {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ (⊤ : ℕ∞) (torusHeatKernel r ∘ torusProj) := by
  have hcurve : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 2 → ℝ => (r, x)) :=
    contDiff_const.prodMk contDiff_id
  exact contDiffOn_univ.mp
    (contDiffOn_torusHeatKernel_lift.comp hcurve.contDiffOn
      (fun _ _ => ⟨hr, mem_univ _⟩))

private theorem hasFDerivAt_torusHeatKernel_comp_torusProj {r : ℝ} (hr : 0 < r)
    (x : Fin 2 → ℝ) :
    HasFDerivAt (torusHeatKernel r ∘ torusProj) (spatialHeatGradient r (torusProj x)) x := by
  have hcd := (contDiff_torusHeatKernel_comp_torusProj hr).differentiable (by simp) x
  apply hcd.hasFDerivAt.congr_fderiv
  ext v
  simp only [spatialHeatGradient_apply, torusPartial_torusProj hcd,
    ← smul_eq_mul, ← map_smul, ← map_sum]
  congr 1
  ext j
  simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]

private theorem hasDerivAt_torusHeatKernel_spatialPath {r : ℝ} (hr : 0 < r)
    (ξ δ : Fin 2 → ℝ) (s : ℝ) :
    HasDerivAt (fun t => torusHeatKernel r (torusProj (ξ + t • δ)))
      (∑ j : Fin 2, δ j * torusPartial j (torusHeatKernel r)
        (torusProj (ξ + s • δ))) s := by
  have hcurve : HasDerivAt (fun t : ℝ => ξ + t • δ) δ s := by
    simpa only [id, one_smul] using ((hasDerivAt_id s).smul_const δ).const_add ξ
  have h := (hasFDerivAt_torusHeatKernel_comp_torusProj hr (ξ + s • δ)).comp_hasDerivAt s hcurve
  change HasDerivAt (fun t => torusHeatKernel r (torusProj (ξ + t • δ)))
    (spatialHeatGradient r (torusProj (ξ + s • δ)) δ) s at h
  rw [spatialHeatGradient_apply] at h
  exact h

private noncomputable def torusHeatKernelSpatialDerivative (r : ℝ) (x : Torus2)
    (δ : Fin 2 → ℝ) (s : ℝ) (y : Torus2) : ℝ :=
  ∑ j : Fin 2, δ j * torusPartial j (torusHeatKernel r)
    (x - y + torusProj (s • δ))

private theorem continuous_torusHeatKernelSpatialDerivative {r : ℝ} (hr : 0 < r)
    (x : Torus2) (δ : Fin 2 → ℝ) :
    Continuous (fun q : ℝ × Torus2 =>
      torusHeatKernelSpatialDerivative r x δ q.1 q.2) := by
  have hshift : Continuous (fun q : ℝ × Torus2 =>
      x - q.2 + torusProj (q.1 • δ)) := by
    exact (continuous_const.sub continuous_snd).add
      (torusProj_isOpenQuotientMap.continuous.comp (continuous_fst.smul continuous_const))
  have hsmooth := contDiff_torusHeatKernel_comp_torusProj hr
  have hpartial (j : Fin 2) : Continuous (torusPartial j (torusHeatKernel r)) :=
    continuous_torusPartial (hsmooth.of_le (by simp)) j
  unfold torusHeatKernelSpatialDerivative
  apply continuous_finsetSum
  intro j _
  exact continuous_const.mul ((hpartial j).comp hshift)

private theorem continuous_torusHeatKernelSpatialDerivative_slice {r : ℝ} (hr : 0 < r)
    (x : Torus2) (δ : Fin 2 → ℝ) (y : Torus2) :
    Continuous (fun s : ℝ => torusHeatKernelSpatialDerivative r x δ s y) := by
  have hshift : Continuous (fun s : ℝ => x - y + torusProj (s • δ)) := by
    exact continuous_const.add
      (torusProj_isOpenQuotientMap.continuous.comp (continuous_id.smul continuous_const))
  have hsmooth := contDiff_torusHeatKernel_comp_torusProj hr
  have hpartial (j : Fin 2) : Continuous (torusPartial j (torusHeatKernel r)) :=
    continuous_torusPartial (hsmooth.of_le (by simp)) j
  unfold torusHeatKernelSpatialDerivative
  apply continuous_finsetSum
  intro j hj
  exact continuous_const.mul ((hpartial j).comp hshift)

private theorem torusHeatKernel_spatialIncrement_eq_intervalIntegral {r : ℝ}
    (hr : 0 < r) (x : Torus2) (δ : Fin 2 → ℝ) (y : Torus2) :
    torusHeatKernel r (x + torusProj δ - y) - torusHeatKernel r (x - y) =
      ∫ s in (0 : ℝ)..1, torusHeatKernelSpatialDerivative r x δ s y := by
  obtain ⟨ξ, hξ⟩ := torusProj_surjective (x - y)
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => torusHeatKernel r (torusProj (ξ + s • δ)))
        (torusHeatKernelSpatialDerivative r x δ s y) s := by
    intro s hs
    have h := hasDerivAt_torusHeatKernel_spatialPath hr ξ δ s
    have hproj (z : Fin 2 → ℝ) : torusProj (ξ + z) = torusProj ξ + torusProj z := by
      ext j
      simp [torusProj]
    have hcenter : torusProj (ξ + s • δ) = x - y + torusProj (s • δ) := by
      rw [hproj, hξ]
    rw [hcenter] at h
    simpa only [torusHeatKernelSpatialDerivative] using h
  have hcont : Continuous (fun s : ℝ => torusHeatKernelSpatialDerivative r x δ s y) :=
    continuous_torusHeatKernelSpatialDerivative_slice hr x δ y
  have hint : IntervalIntegrable
      (fun s : ℝ => torusHeatKernelSpatialDerivative r x δ s y) volume 0 1 :=
    hcont.continuousOn.intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hzero : torusProj (ξ + (0 : ℝ) • δ) = x - y := by simp [hξ]
  have hone : torusProj (ξ + (1 : ℝ) • δ) = x + torusProj δ - y := by
    have hproj (z : Fin 2 → ℝ) : torusProj (ξ + z) = torusProj ξ + torusProj z := by
      ext j
      simp [torusProj]
    rw [one_smul, hproj, hξ]
    abel
  rw [hone, hzero] at hFTC
  exact hFTC.symm

private theorem integrable_of_continuous_torus2 {f : Torus2 → ℝ} (hf : Continuous f) :
    Integrable f volume :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem continuous_torusIntegral_parametric {F : ℝ × Torus2 → ℝ}
    (hF : Continuous F) : Continuous (fun s => ∫ y, F (s, y)) := by
  simpa only [setIntegral_univ] using
    (continuous_parametric_integral_of_continuous (μ := (volume : Measure Torus2))
      (s := (univ : Set Torus2)) (f := fun s y => F (s, y))
      (by simpa only [Function.uncurry_def] using hF) isCompact_univ)

private theorem continuous_intervalIntegral_parametric {F : ℝ × Torus2 → ℝ}
    (hF : Continuous F) :
    Continuous (fun y => ∫ s in (0 : ℝ)..1, F (s, y)) := by
  have hset : Continuous (fun y => ∫ s in Icc (0 : ℝ) 1, F (s, y)) := by
    have hswap : Continuous (fun q : Torus2 × ℝ => F (q.2, q.1)) :=
      hF.comp (continuous_snd.prodMk continuous_fst)
    exact continuous_parametric_integral_of_continuous
      (μ := (volume : Measure ℝ)) (s := Icc (0 : ℝ) 1)
      (f := fun y s => F (s, y))
      (by simpa only [Function.uncurry_def] using hswap) isCompact_Icc
  apply hset.congr
  intro y
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc]

private theorem integrable_interval_torus_product {F : ℝ → Torus2 → ℝ}
    (hF : Continuous (Function.uncurry F)) :
    Integrable (Function.uncurry F)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume : Measure Torus2)) := by
  have heq : (volume.restrict (Ioc (0 : ℝ) 1)).prod (volume : Measure Torus2) =
      ((volume : Measure (ℝ × Torus2)).restrict (Ioc (0 : ℝ) 1 ×ˢ univ)) :=
    Measure.restrict_prod_eq_prod_univ (Ioc (0 : ℝ) 1)
  rw [heq]
  exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
    (prod_mono Ioc_subset_Icc_self Subset.rfl)

private theorem torusPartial_heatRow_sub {f : Torus2 → ℝ} (x y : Torus2) (j : Fin 2) :
    torusPartial j (fun z => f (x - z)) y = -torusPartial j f (x - y) := by
  let g (s : ℝ) := f (x - y + Pi.single j (s : AddCircle (2 * Real.pi)))
  have h : (fun s : ℝ => f (x - (y + Pi.single j (s : AddCircle (2 * Real.pi))))) =
      (fun s : ℝ => g (-s)) := by
    funext s
    dsimp only [g]
    rw [sub_add_eq_sub_sub, sub_eq_add_neg (x - y), AddCircle.coe_neg, Pi.single_neg]
  unfold torusPartial
  rw [h, deriv_comp_neg, neg_zero]

private theorem exists_integral_sq_torusPartial_torusHeatKernel_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ}, 0 < r → r ≤ 1 → ∀ (x : Torus2) (j : Fin 2),
      (∫ y, torusPartial j (torusHeatKernel r) (x - y) ^ 2) ≤ C / r ^ 2 := by
  obtain ⟨C₀, hC₀, hHeatSup⟩ := exists_torusHeatKernel_le_div_of_le_one
  refine ⟨C₀ / 2, by positivity, ?_⟩
  intro r hr hr₁ x j
  let K (y : Torus2) := torusHeatKernel r (x - y)
  have hKpos (y : Torus2) : 0 < K y := torusHeatKernel_pos hr _
  have hKcont : Continuous K := (continuous_torusHeatKernel hr).comp
    (continuous_const.sub continuous_id)
  have hpartial : Continuous (torusPartial j (torusHeatKernel r)) :=
    continuous_torusPartial (contDiff_torusHeatKernel_comp_torusProj hr |>.of_le (by simp)) j
  have hrow (y : Torus2) : torusPartial j K y = -torusPartial j (torusHeatKernel r) (x - y) :=
    torusPartial_heatRow_sub x y j
  have hrowCont : Continuous (fun y => torusPartial j K y) := by
    rw [show (fun y => torusPartial j K y) =
        fun y => -torusPartial j (torusHeatKernel r) (x - y) from funext hrow]
    exact continuous_neg.comp (hpartial.comp (continuous_const.sub continuous_id))
  have hratioCont : Continuous (fun y => torusPartial j K y ^ 2 / K y) :=
    (hrowCont.pow 2).div hKcont (fun y => (hKpos y).ne')
  have hleft : Integrable (fun y => torusPartial j K y ^ 2) volume :=
    integrable_of_continuous_torus2 (hrowCont.pow 2)
  have hright : Integrable (fun y => (C₀ / r) * (torusPartial j K y ^ 2 / K y)) volume :=
    integrable_of_continuous_torus2 (continuous_const.mul hratioCont)
  have hpoint (y : Torus2) : torusPartial j K y ^ 2 ≤
      (C₀ / r) * (torusPartial j K y ^ 2 / K y) := by
    have hbound : K y ≤ C₀ / r := by
      dsimp [K]
      exact hHeatSup hr hr₁ (x - y)
    have hquot : 0 ≤ torusPartial j K y ^ 2 / K y :=
      div_nonneg (sq_nonneg _) (hKpos y).le
    calc
      torusPartial j K y ^ 2 = K y * (torusPartial j K y ^ 2 / K y) := by
        field_simp [ne_of_gt (hKpos y)]
      _ ≤ (C₀ / r) * (torusPartial j K y ^ 2 / K y) :=
        mul_le_mul_of_nonneg_right hbound hquot
  have hFisher : (∫ y, torusPartial j K y ^ 2 / K y) ≤ 1 / (2 * r) := by
    simpa only [K] using integral_sq_torusPartial_torusHeatKernel_row_div_le hr x j
  calc
    (∫ y, torusPartial j (torusHeatKernel r) (x - y) ^ 2) =
        ∫ y, torusPartial j K y ^ 2 := by
          apply integral_congr_ae
          filter_upwards [] with y
          rw [hrow y]
          ring
    _ ≤ ∫ y, (C₀ / r) * (torusPartial j K y ^ 2 / K y) := integral_mono hleft hright hpoint
    _ = (C₀ / r) * ∫ y, torusPartial j K y ^ 2 / K y := integral_const_mul _ _
    _ ≤ (C₀ / r) * (1 / (2 * r)) :=
      mul_le_mul_of_nonneg_left hFisher
        (div_nonneg (le_trans (by norm_num) hC₀) hr.le)
    _ = (C₀ / 2) / r ^ 2 := by field_simp

private theorem integral_abs_torusHeatKernelSpatialDerivative_le {r : ℝ} (hr : 0 < r)
    (x : Torus2) (δ : Fin 2 → ℝ) (s : ℝ)
    {C : Fin 2 → ℝ} (hC : ∀ j, 0 ≤ C j)
    (hbound : ∀ j t, 0 < t →
      (∫ y : Torus2, ‖torusPartial j (torusHeatKernel t) y‖) ≤
        C j * t ^ (-(1 / 2 : ℝ))) :
    (∫ y, |torusHeatKernelSpatialDerivative r x δ s y|) ≤
      (∑ j : Fin 2, |δ j|) *
        (∑ j : Fin 2, C j) *
          r ^ (-(1 / 2 : ℝ)) := by
  classical
  have hCsum : 0 ≤ ∑ j : Fin 2, C j := Finset.sum_nonneg fun j _ => hC j
  have hpoint (y : Torus2) : |torusHeatKernelSpatialDerivative r x δ s y| ≤
      ∑ j : Fin 2, |δ j| *
        ‖torusPartial j (torusHeatKernel r) (x - y + torusProj (s • δ))‖ := by
    unfold torusHeatKernelSpatialDerivative
    calc
      |∑ j : Fin 2, δ j * torusPartial j (torusHeatKernel r)
          (x - y + torusProj (s • δ))| ≤
            ∑ j : Fin 2, |δ j * torusPartial j (torusHeatKernel r)
              (x - y + torusProj (s • δ))| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin 2, |δ j| *
          ‖torusPartial j (torusHeatKernel r) (x - y + torusProj (s • δ))‖ := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [abs_mul, Real.norm_eq_abs]
  have hleftCont : Continuous (fun y : Torus2 =>
      |torusHeatKernelSpatialDerivative r x δ s y|) := by
    have hshift : Continuous (fun y : Torus2 => x - y + torusProj (s • δ)) := by
      exact (continuous_const.sub continuous_id).add continuous_const
    have hsmooth := contDiff_torusHeatKernel_comp_torusProj hr
    have hpartial (j : Fin 2) : Continuous (torusPartial j (torusHeatKernel r)) :=
      continuous_torusPartial (hsmooth.of_le (by simp)) j
    have hderiv : Continuous
        (fun y : Torus2 => torusHeatKernelSpatialDerivative r x δ s y) := by
      unfold torusHeatKernelSpatialDerivative
      apply continuous_finsetSum
      intro j hj
      exact continuous_const.mul ((hpartial j).comp hshift)
    exact continuous_abs.comp hderiv
  have hrightCont : Continuous (fun y : Torus2 =>
      ∑ j : Fin 2, |δ j| *
        ‖torusPartial j (torusHeatKernel r) (x - y + torusProj (s • δ))‖) := by
    have hsmooth := contDiff_torusHeatKernel_comp_torusProj hr
    have hp (j : Fin 2) : Continuous (torusPartial j (torusHeatKernel r)) :=
      continuous_torusPartial (hsmooth.of_le (by simp)) j
    have hshift : Continuous (fun y : Torus2 => x - y + torusProj (s • δ)) :=
      continuous_const.sub continuous_id |>.add continuous_const
    apply continuous_finsetSum
    intro j hj
    exact continuous_const.mul ((hp j).norm.comp hshift)
  have hintL : ∀ j : Fin 2,
      Integrable (fun y : Torus2 => |δ j| *
        ‖torusPartial j (torusHeatKernel r) (x - y + torusProj (s • δ))‖) volume := by
    intro j
    exact integrable_of_continuous_torus2 (by
      have hsmooth := contDiff_torusHeatKernel_comp_torusProj hr
      have hp := continuous_torusPartial (hsmooth.of_le (by simp)) j
      exact continuous_const.mul (hp.norm.comp
        (continuous_const.sub continuous_id |>.add continuous_const)))
  calc
    _ ≤ ∫ y, ∑ j : Fin 2, |δ j| *
          ‖torusPartial j (torusHeatKernel r) (x - y + torusProj (s • δ))‖ :=
      integral_mono (integrable_of_continuous_torus2 hleftCont)
        (integrable_finsetSum _ fun j _ => hintL j) hpoint
    _ = ∑ j : Fin 2, |δ j| *
          ∫ y, ‖torusPartial j (torusHeatKernel r)
            (x - y + torusProj (s • δ))‖ := by
      rw [integral_finsetSum _ (fun j _ => hintL j)]
      apply Finset.sum_congr rfl
      intro j hj
      rw [integral_const_mul]
    _ ≤ ∑ j : Fin 2, |δ j| * (C j * r ^ (-(1 / 2 : ℝ))) := by
      apply Finset.sum_le_sum
      intro j hj
      have htranslate :
          (∫ y, ‖torusPartial j (torusHeatKernel r)
            (x - y + torusProj (s • δ))‖) =
            ∫ y, ‖torusPartial j (torusHeatKernel r) y‖ := by
        let a := x + torusProj (s • δ)
        have harg (y : Torus2) : x - y + torusProj (s • δ) = a - y := by
          dsimp [a]
          abel
        have hfun : (fun y => ‖torusPartial j (torusHeatKernel r)
            (x - y + torusProj (s • δ))‖) =
              fun y => ‖torusPartial j (torusHeatKernel r) (a - y)‖ := by
          funext y
          rw [harg]
        rw [hfun]
        exact integral_sub_left_eq_self
          (fun z => ‖torusPartial j (torusHeatKernel r) z‖) volume a
      rw [htranslate]
      exact mul_le_mul_of_nonneg_left (hbound j r hr) (abs_nonneg _)
    _ ≤ (∑ j : Fin 2, |δ j|) *
        (∑ j : Fin 2, C j) * r ^ (-(1 / 2 : ℝ)) := by
      calc
        _ ≤ ∑ j : Fin 2, |δ j| * ((∑ j : Fin 2, C j) * r ^ (-(1 / 2 : ℝ))) := by
          apply Finset.sum_le_sum
          intro j hj
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i hi => hC i) hj)
              (Real.rpow_nonneg (le_of_lt hr) _)) (abs_nonneg _)
        _ = _ := by rw [← Finset.sum_mul]; ring

private theorem sq_intervalIntegral_le_integral_sq {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ s in (0 : ℝ)..1, f s) ^ 2 ≤ ∫ s in (0 : ℝ)..1, f s ^ 2 := by
  let m := ∫ s in (0 : ℝ)..1, f s
  have hfi : IntervalIntegrable f volume 0 1 := hf.intervalIntegrable _ _
  have hf2 : IntervalIntegrable (fun s => f s ^ 2) volume 0 1 := (hf.pow 2).intervalIntegrable _ _
  have hflin : IntervalIntegrable (fun s => (-2 * m) * f s) volume 0 1 :=
    (continuous_const.mul hf).intervalIntegrable _ _
  have hfc : IntervalIntegrable (fun _ : ℝ => m ^ 2) volume 0 1 := intervalIntegrable_const
  have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..1, (f s - m) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
  have hidentity : (∫ s in (0 : ℝ)..1, (f s - m) ^ 2) =
      (∫ s in (0 : ℝ)..1, f s ^ 2) - m ^ 2 := by
    calc
      _ = ∫ s in (0 : ℝ)..1, ((f s ^ 2 + (-2 * m) * f s) + m ^ 2) := by
        apply intervalIntegral.integral_congr
        intro s hs
        ring
      _ = (∫ s in (0 : ℝ)..1, f s ^ 2) +
          (∫ s in (0 : ℝ)..1, (-2 * m) * f s) +
          (∫ s in (0 : ℝ)..1, m ^ 2) := by
        rw [intervalIntegral.integral_add (hf2.add hflin) hfc,
          intervalIntegral.integral_add hf2 hflin]
      _ = (∫ s in (0 : ℝ)..1, f s ^ 2) - m ^ 2 := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        dsimp [m]
        simp only [sub_zero]
        ring
  dsimp only [m] at hnonneg hidentity
  nlinarith

private theorem exists_integral_abs_torusHeatKernel_spatialIncrement_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ}, 0 < r → r ≤ 1 → ∀ (x : Torus2) (δ : Fin 2 → ℝ),
      (∫ y, |torusHeatKernel r (x + torusProj δ - y) -
        torusHeatKernel r (x - y)|) ≤
        C * (∑ j : Fin 2, |δ j|) * r ^ (-(1 / 2 : ℝ)) := by
  classical
  choose C hC hbound using exists_integral_norm_torusPartial_torusHeatKernel_le
  let Csum : ℝ := ∑ j : Fin 2, C j
  have hCsum : 0 ≤ Csum := by
    dsimp [Csum]
    exact Finset.sum_nonneg fun j _ => hC j
  refine ⟨Csum + 1, by linarith, ?_⟩
  intro r hr hr₁ x δ
  let D := fun q : ℝ × Torus2 => torusHeatKernelSpatialDerivative r x δ q.1 q.2
  have hDcont : Continuous D := continuous_torusHeatKernelSpatialDerivative hr x δ
  have hDabsCont : Continuous (fun q : ℝ × Torus2 => |D (q.1, q.2)|) := by
    convert continuous_abs.comp hDcont using 1
    funext q
    cases q
    rfl
  have hDabsInt : Integrable (Function.uncurry (fun s y => |D (s, y)|))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) :=
    integrable_interval_torus_product (F := fun s y => |D (s, y)|)
      hDabsCont
  have hDabsInnerCont : Continuous (fun y : Torus2 =>
      ∫ s in (0 : ℝ)..1, |D (s, y)|) := by
    exact continuous_intervalIntegral_parametric hDabsCont
  have hleftCont : Continuous (fun y : Torus2 =>
      |torusHeatKernel r (x + torusProj δ - y) - torusHeatKernel r (x - y)|) := by
    have hfirst : Continuous (fun y : Torus2 => x + torusProj δ - y) :=
      (continuous_const.add continuous_const).sub continuous_id
    have hsecond : Continuous (fun y : Torus2 => x - y) := continuous_const.sub continuous_id
    exact continuous_abs.comp
      (((continuous_torusHeatKernel hr).comp hfirst).sub
        ((continuous_torusHeatKernel hr).comp hsecond))
  have hpoint (y : Torus2) :
      |torusHeatKernel r (x + torusProj δ - y) - torusHeatKernel r (x - y)| ≤
        ∫ s in (0 : ℝ)..1, |D (s, y)| := by
    rw [torusHeatKernel_spatialIncrement_eq_intervalIntegral hr x δ y]
    exact intervalIntegral.abs_integral_le_integral_abs (by norm_num)
  have hDintCont : Continuous (fun s : ℝ => ∫ y, |D (s, y)|) := by
    exact continuous_torusIntegral_parametric hDabsCont
  have hIntTime : IntervalIntegrable (fun s : ℝ => ∫ y, |D (s, y)|) volume 0 1 :=
    hDintCont.intervalIntegrable _ _
  have hConstTime : IntervalIntegrable
      (fun _ : ℝ => (∑ j : Fin 2, |δ j|) * Csum * r ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegrable_const
  have hDpoint (s : ℝ) :
      (∫ y, |D (s, y)|) ≤ (∑ j : Fin 2, |δ j|) * Csum * r ^ (-(1 / 2 : ℝ)) := by
    simpa only [D, Csum] using
      integral_abs_torusHeatKernelSpatialDerivative_le hr x δ s hC hbound
  calc
    _ ≤ ∫ y, ∫ s in (0 : ℝ)..1, |D (s, y)| :=
      integral_mono (integrable_of_continuous_torus2 hleftCont)
        (integrable_of_continuous_torus2 hDabsInnerCont) hpoint
    _ = ∫ s in (0 : ℝ)..1, ∫ y, |D (s, y)| :=
      (intervalIntegral_integral_swap (by
        simpa only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hDabsInt)).symm
    _ ≤ ∫ s in (0 : ℝ)..1,
          (∑ j : Fin 2, |δ j|) * Csum * r ^ (-(1 / 2 : ℝ)) :=
      intervalIntegral.integral_mono_on (by norm_num) hIntTime hConstTime
        (fun s _ => hDpoint s)
    _ = (∑ j : Fin 2, |δ j|) * Csum * r ^ (-(1 / 2 : ℝ)) := by
      simp [intervalIntegral.integral_const]
    _ ≤ (Csum + 1) * (∑ j : Fin 2, |δ j|) * r ^ (-(1 / 2 : ℝ)) := by
      have hq : 0 ≤ ∑ j : Fin 2, |δ j| := Finset.sum_nonneg fun j _ => abs_nonneg _
      have hrp : 0 ≤ r ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hr.le _
      have hsum : Csum ≤ Csum + 1 := le_add_of_nonneg_right (by norm_num)
      calc
        (∑ j : Fin 2, |δ j|) * Csum * r ^ (-(1 / 2 : ℝ)) ≤
            (Csum + 1) * (∑ j : Fin 2, |δ j|) * r ^ (-(1 / 2 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right
          · rw [mul_comm (∑ j : Fin 2, |δ j|)]
            exact mul_le_mul_of_nonneg_right hsum hq
          · exact hrp

private theorem exists_integral_sq_torusHeatKernel_spatialIncrement_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ}, 0 < r → r ≤ 1 → ∀ (x : Torus2) (δ : Fin 2 → ℝ),
      (∫ y, |torusHeatKernel r (x + torusProj δ - y) -
        torusHeatKernel r (x - y)| ^ 2) ≤
        C * (∑ j : Fin 2, |δ j|) ^ 2 / r ^ 2 := by
  obtain ⟨Cgrad, hCgrad, hgrad⟩ := exists_integral_sq_torusPartial_torusHeatKernel_sub_le
  refine ⟨2 * Cgrad, by positivity, ?_⟩
  intro r hr hr₁ x δ
  let D := fun q : ℝ × Torus2 => torusHeatKernelSpatialDerivative r x δ q.1 q.2
  have hDcont : Continuous D := continuous_torusHeatKernelSpatialDerivative hr x δ
  have hDsqCont : Continuous (fun q : ℝ × Torus2 => D (q.1, q.2) ^ 2) := by
    convert hDcont.pow 2 using 1
  have hDsqInt : Integrable (Function.uncurry (fun s y => D (s, y) ^ 2))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) :=
    integrable_interval_torus_product (F := fun s y => D (s, y) ^ 2)
      hDsqCont
  have hDsqInnerCont : Continuous (fun y : Torus2 => ∫ s in (0 : ℝ)..1, D (s, y) ^ 2) :=
    continuous_intervalIntegral_parametric hDsqCont
  have hleftCont : Continuous (fun y : Torus2 =>
      |torusHeatKernel r (x + torusProj δ - y) - torusHeatKernel r (x - y)| ^ 2) := by
    have hfirst : Continuous (fun y : Torus2 => x + torusProj δ - y) :=
      (continuous_const.add continuous_const).sub continuous_id
    have hsecond : Continuous (fun y : Torus2 => x - y) := continuous_const.sub continuous_id
    exact (continuous_abs.comp
      (((continuous_torusHeatKernel hr).comp hfirst).sub
        ((continuous_torusHeatKernel hr).comp hsecond))).pow 2
  have hpoint (y : Torus2) :
      |torusHeatKernel r (x + torusProj δ - y) - torusHeatKernel r (x - y)| ^ 2 ≤
        ∫ s in (0 : ℝ)..1, D (s, y) ^ 2 := by
    rw [torusHeatKernel_spatialIncrement_eq_intervalIntegral hr x δ y]
    rw [sq_abs]
    exact sq_intervalIntegral_le_integral_sq
      (continuous_torusHeatKernelSpatialDerivative_slice hr x δ y)
  have hDintCont : Continuous (fun s : ℝ => ∫ y, D (s, y) ^ 2) :=
    continuous_torusIntegral_parametric hDsqCont
  have hIntTime : IntervalIntegrable (fun s : ℝ => ∫ y, D (s, y) ^ 2) volume 0 1 :=
    hDintCont.intervalIntegrable _ _
  let q : ℝ := ∑ j : Fin 2, |δ j|
  have hq : 0 ≤ q := by dsimp [q]; exact Finset.sum_nonneg fun j _ => abs_nonneg _
  have hDenergy (s : ℝ) :
      (∫ y, D (s, y) ^ 2) ≤ q ^ 2 *
        (∑ j : Fin 2, ∫ y, torusPartial j (torusHeatKernel r)
          (x - y + torusProj (s • δ)) ^ 2) := by
    have hleft : Integrable (fun y : Torus2 => D (s, y) ^ 2) volume :=
      integrable_of_continuous_torus2 ((hDcont.comp (continuous_const.prodMk continuous_id)).pow 2)
    have hright : Integrable (fun y : Torus2 => q ^ 2 *
        ∑ j : Fin 2, torusPartial j (torusHeatKernel r)
          (x - y + torusProj (s • δ)) ^ 2) volume := by
      apply integrable_of_continuous_torus2
      have hsmooth := contDiff_torusHeatKernel_comp_torusProj hr
      have hshift : Continuous (fun y : Torus2 => x - y + torusProj (s • δ)) :=
        continuous_const.sub continuous_id |>.add continuous_const
      have hp (j : Fin 2) : Continuous (fun y : Torus2 =>
          torusPartial j (torusHeatKernel r) (x - y + torusProj (s • δ)) ^ 2) :=
        ((continuous_torusPartial (hsmooth.of_le (by simp)) j).comp hshift).pow 2
      exact continuous_const.mul (continuous_finsetSum _ fun j _ => hp j)
    calc
      (∫ y, D (s, y) ^ 2) ≤
          ∫ y, q ^ 2 * ∑ j : Fin 2,
            torusPartial j (torusHeatKernel r)
              (x - y + torusProj (s • δ)) ^ 2 := by
        apply integral_mono hleft hright
        intro y
        have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ δ
          (fun j => torusPartial j (torusHeatKernel r)
            (x - y + torusProj (s • δ)))
        have hδsq : (∑ j : Fin 2, δ j ^ 2) ≤ q ^ 2 := by
          dsimp [q]
          simpa only [sq_abs] using
            (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
              (f := fun j : Fin 2 => |δ j|) (fun j _ => abs_nonneg _))
        have hpartials : 0 ≤ ∑ j : Fin 2,
            torusPartial j (torusHeatKernel r) (x - y + torusProj (s • δ)) ^ 2 :=
          Finset.sum_nonneg fun j _ => sq_nonneg _
        have hcs' : D (s, y) ^ 2 ≤ q ^ 2 *
            ∑ j : Fin 2, torusPartial j (torusHeatKernel r)
              (x - y + torusProj (s • δ)) ^ 2 := by
          dsimp [D, torusHeatKernelSpatialDerivative]
          exact (hcauchy.trans (mul_le_mul_of_nonneg_right hδsq hpartials))
        simpa only [D] using hcs'
      _ = q ^ 2 *
          (∑ j : Fin 2, ∫ y, torusPartial j (torusHeatKernel r)
            (x - y + torusProj (s • δ)) ^ 2) := by
        rw [integral_const_mul, integral_finsetSum _ (fun j _ => by
          have hsmooth := contDiff_torusHeatKernel_comp_torusProj hr
          exact integrable_of_continuous_torus2
            (((continuous_torusPartial (hsmooth.of_le (by simp)) j).comp
              (continuous_const.sub continuous_id |>.add continuous_const)).pow 2))]
  have hDenergyBound (s : ℝ) : (∫ y, D (s, y) ^ 2) ≤ q ^ 2 * (2 * Cgrad / r ^ 2) := by
    calc
      _ ≤ q ^ 2 * (∑ j : Fin 2, Cgrad / r ^ 2) := by
        apply le_trans (hDenergy s)
        gcongr with j
        have hshift :
            (∫ y, torusPartial j (torusHeatKernel r)
              (x - y + torusProj (s • δ)) ^ 2) =
              ∫ y, torusPartial j (torusHeatKernel r) (x - y) ^ 2 := by
          let a := torusProj (s • δ)
          have harg (y : Torus2) : x - y + a = (x + a) - y := by dsimp [a]; abel
          rw [show (fun y => torusPartial j (torusHeatKernel r)
              (x - y + torusProj (s • δ)) ^ 2) =
                fun y => torusPartial j (torusHeatKernel r) ((x + a) - y) ^ 2 from
              funext fun y => by rw [harg]]
          exact (integral_sub_left_eq_self
            (fun z => torusPartial j (torusHeatKernel r) z ^ 2) volume (x + a)).trans
            (integral_sub_left_eq_self
              (fun z => torusPartial j (torusHeatKernel r) z ^ 2) volume x).symm
        rw [hshift]
        exact hgrad hr hr₁ x j
      _ = q ^ 2 * (2 * Cgrad / r ^ 2) := by
        rw [Fin.sum_univ_two]
        ring
  have hDenergyInt : IntervalIntegrable
      (fun s : ℝ => ∫ y, D (s, y) ^ 2) volume 0 1 := hDintCont.intervalIntegrable _ _
  have hConstInt : IntervalIntegrable (fun _ : ℝ => q ^ 2 * (2 * Cgrad / r ^ 2)) volume 0 1 :=
    intervalIntegrable_const
  calc
    _ ≤ ∫ y, ∫ s in (0 : ℝ)..1, D (s, y) ^ 2 :=
      integral_mono (integrable_of_continuous_torus2 hleftCont)
        (integrable_of_continuous_torus2 hDsqInnerCont) hpoint
    _ = ∫ s in (0 : ℝ)..1, ∫ y, D (s, y) ^ 2 :=
      (intervalIntegral_integral_swap (by
        simpa only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hDsqInt)).symm
    _ ≤ ∫ s in (0 : ℝ)..1, q ^ 2 * (2 * Cgrad / r ^ 2) :=
      intervalIntegral.integral_mono_on (by norm_num) hDenergyInt hConstInt
        (fun s _ => hDenergyBound s)
    _ = q ^ 2 * (2 * Cgrad / r ^ 2) := by simp [intervalIntegral.integral_const]
    _ = (2 * Cgrad) * q ^ 2 / r ^ 2 := by ring

section TestBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The translated flat heat test has an `L¹` spatial increment of order
`|δ|₁ / √r`, retaining the norm of its vector coefficient. -/
theorem exists_integral_norm_torusHeatSmoothingTest_spatialIncrement_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ} (hr : 0 < r), r ≤ 1 →
      ∀ (x : Torus2) (δ : Fin 2 → ℝ) (v : E),
      (∫ y, ‖torusHeatSmoothingTest hr (x + torusProj δ) v y -
        torusHeatSmoothingTest hr x v y‖) ≤
        C * (∑ j : Fin 2, |δ j|) * r ^ (-(1 / 2 : ℝ)) * ‖v‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_integral_abs_torusHeatKernel_spatialIncrement_le
  refine ⟨C, hC, ?_⟩
  intro r hr hr₁ x δ v
  have h := hbound hr hr₁ x δ
  have hEq : (∫ y, ‖torusHeatSmoothingTest hr (x + torusProj δ) v y -
      torusHeatSmoothingTest hr x v y‖) =
      ‖v‖ * (∫ y, |torusHeatKernel r (x + torusProj δ - y) -
        torusHeatKernel r (x - y)|) := by
    simp only [torusHeatSmoothingTest_apply, ← sub_smul, norm_smul, Real.norm_eq_abs]
    rw [show (fun y => |torusHeatKernel r (x + torusProj δ - y) -
        torusHeatKernel r (x - y)| * ‖v‖) =
        fun y => ‖v‖ * |torusHeatKernel r (x + torusProj δ - y) -
          torusHeatKernel r (x - y)| from funext fun y => mul_comm _ _,
      integral_const_mul]
  calc
    _ = ‖v‖ * (∫ y, |torusHeatKernel r (x + torusProj δ - y) -
        torusHeatKernel r (x - y)|) := hEq
    _ ≤ ‖v‖ * (C * (∑ j : Fin 2, |δ j|) * r ^ (-(1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left h (norm_nonneg v)
    _ = C * (∑ j : Fin 2, |δ j|) * r ^ (-(1 / 2 : ℝ)) * ‖v‖ := by ring

/-- The squared `L²` spatial increment of a translated flat heat test is of order
`|δ|₁² / r²`, retaining the squared norm of its vector coefficient. -/
theorem exists_integral_norm_sq_torusHeatSmoothingTest_spatialIncrement_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ} (hr : 0 < r), r ≤ 1 →
      ∀ (x : Torus2) (δ : Fin 2 → ℝ) (v : E),
      (∫ y, ‖torusHeatSmoothingTest hr (x + torusProj δ) v y -
        torusHeatSmoothingTest hr x v y‖ ^ 2) ≤
        C * (∑ j : Fin 2, |δ j|) ^ 2 / r ^ 2 * ‖v‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_integral_sq_torusHeatKernel_spatialIncrement_le
  refine ⟨C, hC, ?_⟩
  intro r hr hr₁ x δ v
  have h := hbound hr hr₁ x δ
  have hEq : (∫ y, ‖torusHeatSmoothingTest hr (x + torusProj δ) v y -
      torusHeatSmoothingTest hr x v y‖ ^ 2) =
      ‖v‖ ^ 2 * (∫ y, |torusHeatKernel r (x + torusProj δ - y) -
        torusHeatKernel r (x - y)| ^ 2) := by
    simp only [torusHeatSmoothingTest_apply, ← sub_smul, norm_smul, Real.norm_eq_abs,
      mul_pow]
    rw [show (fun y => |torusHeatKernel r (x + torusProj δ - y) -
        torusHeatKernel r (x - y)| ^ 2 * ‖v‖ ^ 2) =
        fun y => ‖v‖ ^ 2 * |torusHeatKernel r (x + torusProj δ - y) -
          torusHeatKernel r (x - y)| ^ 2 from funext fun y => mul_comm _ _,
      integral_const_mul]
  calc
    _ = ‖v‖ ^ 2 * (∫ y, |torusHeatKernel r (x + torusProj δ - y) -
        torusHeatKernel r (x - y)| ^ 2) := hEq
    _ ≤ ‖v‖ ^ 2 * (C * (∑ j : Fin 2, |δ j|) ^ 2 / r ^ 2) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg ‖v‖)
    _ = C * (∑ j : Fin 2, |δ j|) ^ 2 / r ^ 2 * ‖v‖ ^ 2 := by ring

end TestBounds

end YangMillsGlobal

end
