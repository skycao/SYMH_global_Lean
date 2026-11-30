/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Setting.CovDivCurvature
public import YangMillsGlobal.Heat.CurvatureGradientLocalization
public import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureBounds
public import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureGradientBound
public import YangMillsGlobal.YMFlow.RoughComparison
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import YangMillsGlobal.Heat.BackwardRegularity
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.InvNorm.GaugeInvariance
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.CovariantIntegral
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison
import YangMillsGlobal.YMFlow.TorusCalculus
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Curvature energy of the prescribed rough perturbation -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Matrix.Norms.Elementwise Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Pairing the covariant curl against the independent curvature component
moves the derivative onto the smooth background. -/
theorem integral_inner_curvature_covariantCurl_eq (S : YMHSetting n 𝔤 V)
    {B u : Torus2 → OneFormVal 𝔤} (hB : ContDiff ℝ 2 (B ∘ torusProj))
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) :
    (∫ x, inner ℝ (curvature S B x 0 1) (covariantCurl S B u x)) =
      ∫ x, inner ℝ (covDivCurvature S B x) (u x) := by
  let F (x : Torus2) := curvature S B x 0 1
  let U (i : Fin 2) (x : Torus2) := u x i
  let D (i : Fin 2) := covD S.bracket B i F
  have hB₁ : ContDiff ℝ 1 (B ∘ torusProj) := hB.of_le (by simp)
  have hF : ContDiff ℝ 1 (F ∘ torusProj) := contDiff_curvature S (m := 1) hB 0 1
  have hU (i : Fin 2) : ContDiff ℝ 1 (U i ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp hu
  have hFc := continuous_of_continuous_comp_torusProj hF.continuous
  have hUc (i : Fin 2) := continuous_of_continuous_comp_torusProj (hU i).continuous
  have hLeft (i j : Fin 2) : Integrable (fun x => inner ℝ (F x)
      (covD S.bracket B i (U j) x)) :=
    (hFc.inner (continuous_covD_bracket S hB₁ (hU j) i)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hRight (i j : Fin 2) : Integrable (fun x => inner ℝ (D i x) (U j x)) :=
    ((continuous_covD_bracket S hB₁ hF i).inner (hUc j)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hIbp (i j : Fin 2) :
      (∫ x, inner ℝ (F x) (covD S.bracket B i (U j) x)) =
        -∫ x, inner ℝ (D i x) (U j x) := by
    have h := integral_inner_covD_eq_neg S hB₁ hF (hU j) i
    change (∫ x, inner ℝ (D i x) (U j x)) = _ at h
    linarith only [h]
  calc
    _ = ∫ x, (inner ℝ (F x) (covD S.bracket B 0 (U 1) x) -
        inner ℝ (F x) (covD S.bracket B 1 (U 0) x)) := by
      exact integral_congr_ae (.of_forall fun x => inner_sub_right _ _ _)
    _ = (∫ x, inner ℝ (F x) (covD S.bracket B 0 (U 1) x)) -
        (∫ x, inner ℝ (F x) (covD S.bracket B 1 (U 0) x)) :=
      integral_sub (hLeft 0 1) (hLeft 1 0)
    _ = (∫ x, inner ℝ (D 1 x) (U 0 x)) - (∫ x, inner ℝ (D 0 x) (U 1 x)) := by
      rw [hIbp 0 1, hIbp 1 0, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
    _ = _ := by
      rw [← integral_sub (hRight 1 0) (hRight 0 1)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      change inner ℝ (D 1 x) (U 0 x) - inner ℝ (D 0 x) (U 1 x) =
        inner ℝ (covDivCurvature S B x) (u x)
      simp only [PiLp.inner_apply, Fin.sum_univ_two, covDivCurvature_apply_zero,
        covDivCurvature_apply_one, inner_neg_left, sub_eq_add_neg, D, U, F]

/-- Expand the curvature in the background, its linear perturbation, and
terms containing the actual nonlinear remainder. -/
theorem curvature_zero_one_eq_background_add_linear_add_remainder (S : YMHSetting n 𝔤 V)
    {B u v : Torus2 → OneFormVal 𝔤} (hB : ContDiff ℝ 1 (B ∘ torusProj))
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (hv : ContDiff ℝ 1 (v ∘ torusProj))
    (x : Torus2) :
    let r := u - v
    curvature S (B + u) x 0 1 =
      curvature S B x 0 1 + covariantCurl S B v x + S.bracket (v x 0) (v x 1) +
        (covariantCurl S B r x + (S.bracket (r x 0) (u x 1) + S.bracket (v x 0) (r x 1))) := by
  intro r
  have hComp {f : Torus2 → OneFormVal 𝔤} (hf : ContDiff ℝ 1 (f ∘ torusProj)) (i : Fin 2) :
      ContDiff ℝ 1 ((fun y => f y i) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp hf
  have hCurl : covariantCurl S B r x = covariantCurl S B u x - covariantCurl S B v x := by
    unfold covariantCurl
    change covD S.bracket B 0 ((fun y => u y 1) - (fun y => v y 1)) x -
      covD S.bracket B 1 ((fun y => u y 0) - (fun y => v y 0)) x = _
    rw [covD_sub_of_contDiff S.bracket B (hComp hu 1) (hComp hv 1),
      covD_sub_of_contDiff S.bracket B (hComp hu 0) (hComp hv 0)]
    simp only [Pi.sub_apply]
    abel
  rw [curvature_zero_one_add_covariantCurl S (fun i => (hComp hB i).differentiable (by simp))
    (fun i => (hComp hu i).differentiable (by simp)), hCurl]
  simp only [r, Pi.sub_apply, PiLp.sub_apply, map_sub, LinearMap.sub_apply]
  abel

/-- The pointwise squared curvature expansion separates the two leading
energies and retains the terms needed for the integrated remainder bound. -/
theorem norm_sq_curvature_zero_one_expand (S : YMHSetting n 𝔤 V)
    {B u v : Torus2 → OneFormVal 𝔤} (hB : ContDiff ℝ 1 (B ∘ torusProj))
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (hv : ContDiff ℝ 1 (v ∘ torusProj)) (x : Torus2) :
    let F := curvature S B x 0 1
    let L := covariantCurl S B v x
    let Q := S.bracket (v x 0) (v x 1)
    let r := u - v
    let R := covariantCurl S B r x + (S.bracket (r x 0) (u x 1) + S.bracket (v x 0) (r x 1))
    ‖curvature S (B + u) x 0 1‖ ^ 2 =
      ‖F‖ ^ 2 + ‖L‖ ^ 2 + 2 * inner ℝ F (L + Q) +
        (2 * inner ℝ L Q + ‖Q‖ ^ 2 + 2 * inner ℝ F R +
          2 * inner ℝ (L + Q) R + ‖R‖ ^ 2) := by
  intro F L Q r R
  have hF : curvature S (B + u) x 0 1 = F + L + Q + R :=
    curvature_zero_one_eq_background_add_linear_add_remainder S hB hu hv x
  rw [hF, norm_add_sq_real (F + L + Q) R, norm_add_sq_real (F + L) Q, norm_add_sq_real F L]
  simp only [inner_add_left, inner_add_right]
  ring

private theorem integral_norm_le_sqrt_volume_mul_sqrt_integral_sq
    {F : Type*} [NormedAddCommGroup F] {f : Torus2 → F} (hf : Continuous f) :
    (∫ y, ‖f y‖) ≤
      Real.sqrt (volume (univ : Set Torus2)).toReal * Real.sqrt (∫ y, ‖f y‖ ^ 2) := by
  have hmem (g : Torus2 → ℝ) (hg : Continuous g) : MemLp g 2 volume :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2
      ((hg.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun _ : Torus2 => zero_le_one)
    (Eventually.of_forall fun y : Torus2 => norm_nonneg (f y))
    (by simpa using hmem (fun _ => 1) continuous_const) (by simpa using hmem _ hf.norm)
  simpa only [one_mul, Real.rpow_two, one_pow, integral_const, measureReal_def, smul_eq_mul,
    mul_one, Real.sqrt_eq_rpow] using h

/-- The delicate curvature-energy cross term is bounded using the
remainder's value and the accumulated gradient energy of the background. -/
theorem abs_integral_inner_curvature_covariantCurl_le_smooth_gradient
    (S : YMHSetting n 𝔤 V) {t : ℝ} (ht : 0 < t)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 t) B)
    {u : Torus2 → OneFormVal 𝔤} (hu : ContDiff ℝ 1 (u ∘ torusProj))
    {a : ℝ} (ha : 0 ≤ a) (hSize : ∀ y, ‖u y‖ ≤ a) :
    let U (r : ℝ) := covariantGradient S.bracket (B r) (fun y => curvature S (B r) y 0 1)
    let E (r : ℝ) := ∫ y, ‖U r y‖ ^ 2
    |∫ y, inner ℝ (curvature S (B t) y 0 1) (covariantCurl S (B t) u y)| ≤
      (a * Real.sqrt (volume (univ : Set Torus2)).toReal) *
        ((1 + 2 * ‖S.bracket.toContinuousBilinearMap‖ *
          (curvNorm S B (fun r => curvature S (B r)) 0 t 0).toReal) *
          Real.sqrt (∫ r in 0..t, E r) / Real.sqrt t) := by
  intro U E
  have hBs : ContDiff ℝ 2 (B t ∘ torusProj) :=
    (contDiff_torusLift_slice hB.1 (right_mem_Icc.mpr ht.le)).of_le (by simp)
  rw [integral_inner_curvature_covariantCurl_eq S hBs hu]
  let D := covDivCurvature S (B t)
  have hB₁ : ContDiff ℝ 1 (B t ∘ torusProj) := hBs.of_le (by simp)
  have hD : Continuous D := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => 𝔤)).comp
    refine continuous_pi fun i => ?_
    exact (continuous_finsetSum _ fun j _ =>
      continuous_covD_bracket S hB₁ (contDiff_curvature S (m := 1) hBs j i) j).neg
  have hUc := continuous_of_continuous_comp_torusProj hu.continuous
  have hInner : Continuous (fun y => inner ℝ (D y) (u y)) := hD.inner hUc
  have hSpatial : |∫ y, inner ℝ (D y) (u y)| ≤
      (a * Real.sqrt (volume (univ : Set Torus2)).toReal) * Real.sqrt (E t) := calc
    _ ≤ ∫ y, |inner ℝ (D y) (u y)| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun y => inner ℝ (D y) (u y))
    _ ≤ ∫ y, a * ‖D y‖ := by
      apply integral_mono
      · exact hInner.abs.integrable_of_hasCompactSupport (.of_compactSpace _)
      · exact (hD.norm.const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)
      · intro y
        exact (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left (hSize y) (norm_nonneg _)).trans_eq (mul_comm _ _))
    _ = a * (∫ y, ‖D y‖) := integral_const_mul _ _
    _ ≤ a * (Real.sqrt (volume (univ : Set Torus2)).toReal * Real.sqrt (∫ y, ‖D y‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (integral_norm_le_sqrt_volume_mul_sqrt_integral_sq hD) ha
    _ = _ := by
      rw [mul_assoc]
      simp only [D, E, U, Proofs.norm_covDivCurvature_eq_norm_covariantGradient_curvature01]
  have hGrad := sqrt_time_mul_curvatureGradient_energy_le_curvNorm S ht hB
  change Real.sqrt (t * E t) ≤ _ at hGrad
  rw [Real.sqrt_mul ht.le] at hGrad
  refine hSpatial.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg ha (Real.sqrt_nonneg _)))
  exact (le_div_iff₀ (Real.sqrt_pos.2 ht)).2 (by rwa [mul_comm])

private theorem norm_bracket_le_of_le (S : YMHSetting n 𝔤 V)
    {X Y : 𝔤} {a b : ℝ} (hX : ‖X‖ ≤ a) (hY : ‖Y‖ ≤ b) :
    ‖S.bracket X Y‖ ≤ ‖S.bracket.toContinuousBilinearMap‖ * a * b := by
  let C := S.bracket.toContinuousBilinearMap
  change ‖C X Y‖ ≤ ‖C‖ * a * b
  exact ((C X).le_opNorm Y).trans (mul_le_mul
    ((C.le_opNorm X).trans (mul_le_mul_of_nonneg_left hX (norm_nonneg _))) hY
    (norm_nonneg _) (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans hX)))

omit [FiniteDimensional ℝ 𝔤] in
private theorem abs_two_mul_inner_le_of_le {X Y : 𝔤} {a b : ℝ}
    (hX : ‖X‖ ≤ a) (hY : ‖Y‖ ≤ b) :
    |2 * inner ℝ X Y| ≤ 2 * a * b := by
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm X Y).trans
    (mul_le_mul hX hY (norm_nonneg _) ((norm_nonneg _).trans hX))) (by norm_num)

/-- Once the background-curl cross term is separated, all remaining
squared-curvature errors are bounded by the slice's value and gradient bounds. -/
theorem abs_curvature_energy_error_sub_curl_le (S : YMHSetting n 𝔤 V)
    {B u v : Torus2 → OneFormVal 𝔤} (hB : ContDiff ℝ 1 (B ∘ torusProj))
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (hv : ContDiff ℝ 1 (v ∘ torusProj))
    {x : Torus2} {a b p q : ℝ} (hq : 0 ≤ q)
    (hab : a ^ 2 ≤ b) (hap : a * p ≤ q) (hqb : q ≤ b)
    (hV : ∀ i, ‖v x i‖ ≤ a) (hU : ∀ i, ‖u x i‖ ≤ 2 * a)
    (hR : ∀ i, ‖(u - v) x i‖ ≤ p)
    (hDV : ∀ i j, ‖covD S.bracket B i (fun y => v y j) x‖ ≤ b)
    (hDR : ∀ i j, ‖covD S.bracket B i (fun y => (u - v) y j) x‖ ≤ q) :
    let C := ‖S.bracket.toContinuousBilinearMap‖
    let F := curvature S B x 0 1
    let L := covariantCurl S B v x
    let Q := S.bracket (v x 0) (v x 1)
    let T := covariantCurl S B (u - v) x
    |‖curvature S (B + u) x 0 1‖ ^ 2 - ‖F‖ ^ 2 - ‖L‖ ^ 2 -
        2 * inner ℝ F (L + Q) - 2 * inner ℝ F T| ≤
      (4 * C + C ^ 2) * (b * a ^ 2) +
        (2 * (2 + C) * (2 + 3 * C) + (2 + 3 * C) ^ 2) * (b * q) + 6 * C * a * p * ‖F‖ := by
  intro C F L Q T
  let r := u - v
  let H := S.bracket (r x 0) (u x 1) + S.bracket (v x 0) (r x 1)
  let R := T + H
  have hC : 0 ≤ C := norm_nonneg _
  have hL : ‖L‖ ≤ 2 * b :=
    (norm_sub_le _ _).trans (by rw [two_mul]; exact add_le_add (hDV 0 1) (hDV 1 0))
  have hQ : ‖Q‖ ≤ C * a ^ 2 := by
    simpa only [pow_two, ← mul_assoc] using norm_bracket_le_of_le S (hV 0) (hV 1)
  have hT : ‖T‖ ≤ 2 * q :=
    (norm_sub_le _ _).trans (by rw [two_mul]; exact add_le_add (hDR 0 1) (hDR 1 0))
  have hH : ‖H‖ ≤ 3 * C * a * p := calc
    _ ≤ C * p * (2 * a) + C * a * p := (norm_add_le _ _).trans
      (add_le_add (norm_bracket_le_of_le S (hR 0) (hU 1))
        (norm_bracket_le_of_le S (hV 0) (hR 1)))
    _ = _ := by ring
  have hRsum : ‖R‖ ≤ (2 + 3 * C) * q := calc
    _ ≤ 2 * q + (3 * C * a * p) := (norm_add_le _ _).trans (add_le_add hT hH)
    _ = 2 * q + 3 * C * (a * p) := by ring
    _ ≤ 2 * q + 3 * C * q :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hap (mul_nonneg (by norm_num) hC))
    _ = _ := by ring
  have hLQ : ‖L + Q‖ ≤ (2 + C) * b := calc
    _ ≤ 2 * b + C * a ^ 2 := (norm_add_le _ _).trans (add_le_add hL hQ)
    _ ≤ 2 * b + C * b := add_le_add le_rfl (mul_le_mul_of_nonneg_left hab hC)
    _ = _ := by ring
  have h₀ : |2 * inner ℝ L Q| ≤ 4 * C * (b * a ^ 2) :=
    (abs_two_mul_inner_le_of_le hL hQ).trans_eq (by ring)
  have h₁ : ‖Q‖ ^ 2 ≤ C ^ 2 * (b * a ^ 2) := calc
    _ ≤ (C * a ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hQ 2
    _ = C ^ 2 * (a ^ 2 * a ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hab (sq_nonneg _)) (sq_nonneg _)
  have h₂ : |2 * inner ℝ F H| ≤ 6 * C * a * p * ‖F‖ :=
    (abs_two_mul_inner_le_of_le (le_refl ‖F‖) hH).trans_eq (by ring)
  have h₃ : |2 * inner ℝ (L + Q) R| ≤ 2 * (2 + C) * (2 + 3 * C) * (b * q) :=
    (abs_two_mul_inner_le_of_le hLQ hRsum).trans_eq (by ring)
  have h₄ : ‖R‖ ^ 2 ≤ (2 + 3 * C) ^ 2 * (b * q) := calc
    _ ≤ ((2 + 3 * C) * q) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hRsum 2
    _ = (2 + 3 * C) ^ 2 * (q * q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hqb hq) (sq_nonneg _)
  have hExpand :
      ‖curvature S (B + u) x 0 1‖ ^ 2 - ‖F‖ ^ 2 - ‖L‖ ^ 2 -
          2 * inner ℝ F (L + Q) - 2 * inner ℝ F T =
        2 * inner ℝ L Q + ‖Q‖ ^ 2 + 2 * inner ℝ F H + 2 * inner ℝ (L + Q) R + ‖R‖ ^ 2 := by
    have h := norm_sq_curvature_zero_one_expand S hB hu hv x
    change ‖curvature S (B + u) x 0 1‖ ^ 2 = ‖F‖ ^ 2 + ‖L‖ ^ 2 + 2 * inner ℝ F (L + Q) +
      (2 * inner ℝ L Q + ‖Q‖ ^ 2 + 2 * inner ℝ F R + 2 * inner ℝ (L + Q) R + ‖R‖ ^ 2) at h
    rw [h]
    simp only [R, inner_add_right]
    ring
  rw [hExpand]
  have hAbs : |2 * inner ℝ L Q + ‖Q‖ ^ 2 + 2 * inner ℝ F H +
      2 * inner ℝ (L + Q) R + ‖R‖ ^ 2| ≤
      |2 * inner ℝ L Q| + ‖Q‖ ^ 2 + |2 * inner ℝ F H| + |2 * inner ℝ (L + Q) R| + ‖R‖ ^ 2 := by
    have h₀' := abs_add_le (2 * inner ℝ L Q) (‖Q‖ ^ 2)
    have h₁' := abs_add_le (2 * inner ℝ L Q + ‖Q‖ ^ 2) (2 * inner ℝ F H)
    have h₂' := abs_add_le (2 * inner ℝ L Q + ‖Q‖ ^ 2 + 2 * inner ℝ F H)
      (2 * inner ℝ (L + Q) R)
    have h₃' := abs_add_le
      (2 * inner ℝ L Q + ‖Q‖ ^ 2 + 2 * inner ℝ F H + 2 * inner ℝ (L + Q) R) (‖R‖ ^ 2)
    simp only [abs_of_nonneg (sq_nonneg ‖Q‖), abs_of_nonneg (sq_nonneg ‖R‖)] at h₀' h₃'
    linarith only [h₀', h₁', h₂', h₃']
  exact hAbs.trans ((add_le_add (add_le_add (add_le_add (add_le_add h₀ h₁) h₂) h₃) h₄).trans_eq
    (by ring))

private theorem continuous_covariantCurl_of_contDiff (S : YMHSetting n 𝔤 V)
    {B v : Torus2 → OneFormVal 𝔤} (hB : ContDiff ℝ 1 (B ∘ torusProj))
    (hv : ContDiff ℝ 1 (v ∘ torusProj)) : Continuous (covariantCurl S B v) := by
  have h (i : Fin 2) : ContDiff ℝ 1 ((fun x => v x i) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp hv
  exact (continuous_covD_bracket S hB (h 1) 0).sub (continuous_covD_bracket S hB (h 0) 1)

/-- The energy comparison on a fixed slice, expressed through the bounds
on the linear trajectory and the actual nonlinear remainder. -/
theorem abs_integral_curvature_energy_error_le (S : YMHSetting n 𝔤 V)
    {t : ℝ} (ht : 0 < t) {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 t) B)
    {u v : Torus2 → OneFormVal 𝔤} (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (hv : ContDiff ℝ 1 (v ∘ torusProj))
    {a b p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hab : a ^ 2 ≤ b) (hap : a * p ≤ q) (hqb : q ≤ b)
    (hV : ∀ x, ‖v x‖ ≤ a) (hU : ∀ x, ‖u x‖ ≤ 2 * a)
    (hR : ∀ x, ‖(u - v) x‖ ≤ p)
    (hDV : ∀ x i j, ‖covD S.bracket (B t) i (fun y => v y j) x‖ ≤ b)
    (hDR : ∀ x i j, ‖covD S.bracket (B t) i (fun y => (u - v) y j) x‖ ≤ q) :
    let C := ‖S.bracket.toContinuousBilinearMap‖
    let F (x : Torus2) := curvature S (B t) x 0 1
    let L := covariantCurl S (B t) v
    let Q (x : Torus2) := S.bracket (v x 0) (v x 1)
    let U (s : ℝ) := covariantGradient S.bracket (B s) (fun y => curvature S (B s) y 0 1)
    let V := (volume (univ : Set Torus2)).toReal
    |(∫ x, ‖curvature S (B t + u) x 0 1‖ ^ 2) - (∫ x, ‖F x‖ ^ 2) - (∫ x, ‖L x‖ ^ 2) -
        2 * (∫ x, inner ℝ (F x) (L x + Q x))| ≤
      ((4 * C + C ^ 2) * (b * a ^ 2) +
        (2 * (2 + C) * (2 + 3 * C) + (2 + 3 * C) ^ 2) * (b * q)) * V +
      6 * C * a * p * Real.sqrt V * Real.sqrt (∫ x, ‖F x‖ ^ 2) +
      2 * (p * Real.sqrt V) *
        ((1 + 2 * C * (curvNorm S B (fun s => curvature S (B s)) 0 t 0).toReal) *
          Real.sqrt (∫ s in 0..t, ∫ x, ‖U s x‖ ^ 2) / Real.sqrt t) := by
  intro C F L Q U V
  let r := u - v
  let T := covariantCurl S (B t) r
  let Ftot (x : Torus2) := curvature S (B t + u) x 0 1
  let Y (x : Torus2) := ‖Ftot x‖ ^ 2 - ‖F x‖ ^ 2 - ‖L x‖ ^ 2 -
    2 * inner ℝ (F x) (L x + Q x) - 2 * inner ℝ (F x) (T x)
  let A := (4 * C + C ^ 2) * (b * a ^ 2) +
    (2 * (2 + C) * (2 + 3 * C) + (2 + 3 * C) ^ 2) * (b * q)
  let P := 6 * C * a * p
  have hB₂ : ContDiff ℝ 2 (B t ∘ torusProj) :=
    (contDiff_torusLift_slice hB.1 (right_mem_Icc.mpr ht.le)).of_le (by simp)
  have hB₁ : ContDiff ℝ 1 (B t ∘ torusProj) := hB₂.of_le (by simp)
  have hr : ContDiff ℝ 1 (r ∘ torusProj) := hu.sub hv
  have hc (f : Torus2 → ℝ) (hf : Continuous f) : Integrable f :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hF (A : Torus2 → OneFormVal 𝔤) (hA : ContDiff ℝ 1 (A ∘ torusProj)) :
      Continuous (fun x => curvature S A x 0 1) :=
    continuous_of_continuous_comp_torusProj
      (contDiff_curvature S (m := 0) (by simpa only [zero_add] using hA) 0 1).continuous
  have hFc : Continuous F := hF (B t) hB₁
  have hFtot : Continuous Ftot := hF (B t + u) (hB₁.add hu)
  have hLc : Continuous L := continuous_covariantCurl_of_contDiff S hB₁ hv
  have hTc : Continuous T := continuous_covariantCurl_of_contDiff S hB₁ hr
  have hvcont := continuous_of_continuous_comp_torusProj hv.continuous
  have hproj (i : Fin 2) : Continuous (fun x => v x i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).continuous.comp hvcont
  have hQc : Continuous Q :=
    (S.bracket.toContinuousBilinearMap.continuous.comp (hproj 0)).clm_apply (hproj 1)
  have hcL : Continuous (fun x => 2 * inner ℝ (F x) (L x + Q x)) :=
    (hFc.inner (hLc.add hQc)).const_mul 2
  have hcT : Continuous (fun x => 2 * inner ℝ (F x) (T x)) :=
    (hFc.inner hTc).const_mul 2
  have hcDiff := ((hFtot.norm.pow 2).sub (hFc.norm.pow 2)).sub (hLc.norm.pow 2)
  have hcY : Continuous Y := (hcDiff.sub hcL).sub hcT
  have hEq : (∫ x, Y x) + 2 * (∫ x, inner ℝ (F x) (T x)) =
      (∫ x, ‖Ftot x‖ ^ 2) - (∫ x, ‖F x‖ ^ 2) - (∫ x, ‖L x‖ ^ 2) -
        2 * (∫ x, inner ℝ (F x) (L x + Q x)) := by
    let f₁ (x : Torus2) := ‖Ftot x‖ ^ 2
    let f₂ (x : Torus2) := ‖F x‖ ^ 2
    let f₃ (x : Torus2) := ‖L x‖ ^ 2
    let f₄ (x : Torus2) := 2 * inner ℝ (F x) (L x + Q x)
    let f₅ (x : Torus2) := 2 * inner ℝ (F x) (T x)
    have h₁ : Integrable f₁ := hc f₁ (hFtot.norm.pow 2)
    have h₂ : Integrable f₂ := hc f₂ (hFc.norm.pow 2)
    have h₃ : Integrable f₃ := hc f₃ (hLc.norm.pow 2)
    have h₄ : Integrable f₄ := hc f₄ hcL
    have h₅ : Integrable f₅ := hc f₅ hcT
    change (∫ x, (f₁ - f₂ - f₃ - f₄ - f₅) x) + 2 * (∫ x, inner ℝ (F x) (T x)) = _
    rw [integral_sub' (((h₁.sub h₂).sub h₃).sub h₄) h₅, integral_sub' ((h₁.sub h₂).sub h₃) h₄,
      integral_sub' (h₁.sub h₂) h₃, integral_sub' h₁ h₂]
    simp only [f₁, f₂, f₃, f₄, f₅, integral_const_mul, sub_add_cancel]
  have hY (x : Torus2) : |Y x| ≤ A + P * ‖F x‖ :=
    abs_curvature_energy_error_sub_curl_le S hB₁ hu hv hq hab hap hqb
      (fun i => (PiLp.norm_apply_le (v x) i).trans (hV x))
      (fun i => (PiLp.norm_apply_le (u x) i).trans (hU x))
      (fun i => (PiLp.norm_apply_le (r x) i).trans (hR x)) (hDV x) (hDR x)
  have hP : 0 ≤ P := by
    have ha : 0 ≤ a := (norm_nonneg _).trans (hV 0)
    dsimp [P, C]
    positivity
  have hBound : |∫ x, Y x| ≤ A * V + P * Real.sqrt V * Real.sqrt (∫ x, ‖F x‖ ^ 2) := calc
    _ ≤ ∫ x, |Y x| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm Y
    _ ≤ ∫ x, A + P * ‖F x‖ :=
      integral_mono (hc _ hcY.abs) (hc _ (continuous_const.add (hFc.norm.const_mul P))) hY
    _ = A * V + P * ∫ x, ‖F x‖ := by
      rw [integral_add (integrable_const A) (hc _ (hFc.norm.const_mul P)),
        integral_const, integral_const_mul, measureReal_def, smul_eq_mul, mul_comm V A]
    _ ≤ _ := by
      rw [mul_assoc P]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (integral_norm_le_sqrt_volume_mul_sqrt_integral_sq hFc) hP)
  have hCross := abs_integral_inner_curvature_covariantCurl_le_smooth_gradient S ht hB hr hp hR
  change |(∫ x, ‖Ftot x‖ ^ 2) - (∫ x, ‖F x‖ ^ 2) - (∫ x, ‖L x‖ ^ 2) -
    2 * (∫ x, inner ℝ (F x) (L x + Q x))| ≤ _
  rw [← hEq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  refine (add_le_add hBound
    (mul_le_mul_of_nonneg_left hCross (by norm_num : (0 : ℝ) ≤ 2))).trans_eq ?_
  dsimp only [A, P, V, C]
  ring

private theorem le_mul_rpow_neg_of_weighted_le {t e k a : ℝ} (ht : 0 < t)
    (h : t ^ e * a ≤ k) : a ≤ k * t ^ (-e) := by
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos ht e), mul_comm]
  exact h

private theorem norm_covD_le_norm_covariantGradientOneForm (S : YMHSetting n 𝔤 V)
    (B u : Torus2 → OneFormVal 𝔤) (x : Torus2) (i j : Fin 2) :
    ‖covD S.bracket B i (fun y => u y j) x‖ ≤ ‖covariantGradientOneForm S.bracket B u x‖ := by
  let D := covariantGradientOneForm S.bracket B u x
  change ‖D j i‖ ≤ ‖D‖
  exact (PiLp.norm_apply_le (D j) i).trans (PiLp.norm_apply_le D j)

/-- The weighted first-exit bounds imply the three error orders in the
squared-energy comparison, with the full-horizon Grönwall factor of order three. -/
theorem abs_integral_curvature_energy_error_le_of_weighted_jets (S : YMHSetting n 𝔤 V)
    {T t κ C₀ Cstar K : ℝ} (ht : t ∈ Ioc 0 T) (hκ : κ < 1)
    (hC₀ : 0 ≤ C₀) (hCstar : 0 ≤ Cstar) (hK : 0 ≤ K)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {u v : Torus2 → OneFormVal 𝔤} (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (hv : ContDiff ℝ 1 (v ∘ torusProj))
    (hSmall : (Cstar + 1) * (gronwallPertLoss S C₀ T B 2).toReal *
      T ^ ((1 - κ) / 2) * K ≤ 1 / 10000)
    (hV : ∀ x, t ^ (κ / 2) * ‖v x‖ ≤ K)
    (hDV : ∀ x, t ^ ((1 + κ) / 2) * ‖covariantGradientOneForm S.bracket (B t) v x‖ ≤ K)
    (hR : ∀ x, t ^ (κ / 2) * ‖(u - v) x‖ ≤
      12 * (Cstar * (gronwallPertLoss S C₀ T B 2).toReal) * t ^ ((1 - κ) / 2) * K ^ 2)
    (hDR : ∀ x, t ^ ((1 + κ) / 2) * ‖covariantGradientOneForm S.bracket (B t) (u - v) x‖ ≤
      12 * (Cstar * (gronwallPertLoss S C₀ T B 2).toReal) * t ^ ((1 - κ) / 2) * K ^ 2) :
    let C := ‖S.bracket.toContinuousBilinearMap‖
    let F (x : Torus2) := curvature S (B t) x 0 1
    let L := covariantCurl S (B t) v
    let Q (x : Torus2) := S.bracket (v x 0) (v x 1)
    let U (s : ℝ) := covariantGradient S.bracket (B s) (fun y => curvature S (B s) y 0 1)
    let V := (volume (univ : Set Torus2)).toReal
    |(∫ x, ‖curvature S (B t + u) x 0 1‖ ^ 2) - (∫ x, ‖F x‖ ^ 2) - (∫ x, ‖L x‖ ^ 2) -
        2 * (∫ x, inner ℝ (F x) (L x + Q x))| ≤
      (gronwallPertLoss S C₀ T B 3).toReal *
        (((4 * C + C ^ 2) + (2 * (2 + C) * (2 + 3 * C) + (2 + 3 * C) ^ 2) * (12 * Cstar)) *
            V * (K ^ 3 * t ^ (-(1 + 3 * κ) / 2)) +
          (72 * C * Cstar * Real.sqrt V) *
            (K ^ 3 * t ^ ((1 - 3 * κ) / 2) * Real.sqrt (∫ x, ‖F x‖ ^ 2)) +
          (24 * Cstar * (1 + 2 * C) * Real.sqrt V) *
            (K ^ 2 * t ^ (-κ) * Real.sqrt (∫ s in 0..t, ∫ x, ‖U s x‖ ^ 2))) := by
  intro C F L Q U V
  have ht₀ : 0 < t := ht.1
  have hT : 0 < T := ht₀.trans_le ht.2
  let m₂ := (gronwallPertLoss S C₀ T B 2).toReal
  let m₃ := (gronwallPertLoss S C₀ T B 3).toReal
  let w := t ^ ((1 - κ) / 2)
  let ℓ := 12 * Cstar * m₂
  let a := K * t ^ (-(κ / 2))
  let b := K * t ^ (-((1 + κ) / 2))
  let p := ℓ * K ^ 2 * t ^ (1 / 2 - κ)
  let q := ℓ * K ^ 2 * t ^ (-κ)
  have hm₂ : 1 ≤ m₂ := by
    have h := (one_le_gronwallFactor hC₀ (fun s => curvature S (B s)) 0 T).trans
      (gronwallFactor_le_gronwallPertLoss S C₀ T B 2)
    simpa only [m₂, ENNReal.toReal_one] using
      ENNReal.toReal_mono (gronwallPertLoss_ne_top_of_isYMFlowOn S (C₀ := C₀) hT hB) h
  have hm₃fin : gronwallPertLoss S C₀ T B 3 ≠ ⊤ := by
    have hL := twoFormL1LinfNorm_curvature_ne_top S hT hB
    have hG : gronwallFactor C₀ (fun s => curvature S (B s)) 0 T ≠ ⊤ := by
      unfold gronwallFactor ennrealExpMul
      rw [ite_eq_right hL]
      exact ENNReal.ofReal_ne_top
    unfold gronwallPertLoss
    exact ENNReal.mul_ne_top hG (ENNReal.pow_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, curvNorm_ne_top_of_isYMFlowOn S hT hB⟩))
  have hm₂₃ : m₂ ≤ m₃ :=
    ENNReal.toReal_mono hm₃fin (gronwallPertLoss_mono_k S C₀ T B (by decide : 2 ≤ 3))
  have hm₃ : 1 ≤ m₃ := hm₂.trans hm₂₃
  have h₀m₂ : 0 ≤ m₂ := ENNReal.toReal_nonneg
  have h₀ℓ : 0 ≤ ℓ := by positivity
  have h₀w : 0 ≤ w := Real.rpow_nonneg ht₀.le _
  have ha : 0 ≤ a := mul_nonneg hK (Real.rpow_nonneg ht₀.le _)
  have hb : 0 ≤ b := mul_nonneg hK (Real.rpow_nonneg ht₀.le _)
  have hp : 0 ≤ p := mul_nonneg (mul_nonneg h₀ℓ (sq_nonneg _)) (Real.rpow_nonneg ht₀.le _)
  have hq : 0 ≤ q := mul_nonneg (mul_nonneg h₀ℓ (sq_nonneg _)) (Real.rpow_nonneg ht₀.le _)
  have hw : w ≤ T ^ ((1 - κ) / 2) := Real.rpow_le_rpow ht₀.le ht.2 (by linarith)
  have hScaled : (Cstar + 1) * m₂ * (w * K) ≤ 1 / 10000 := calc
    _ ≤ (Cstar + 1) * m₂ * (T ^ ((1 - κ) / 2) * K) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw hK) (by positivity)
    _ ≤ _ := by simpa only [m₂, ← mul_assoc] using hSmall
  have hwK : w * K ≤ 1 := by
    have hOne : 1 ≤ (Cstar + 1) * m₂ :=
      hm₂.trans (le_mul_of_one_le_left h₀m₂ (by linarith))
    have h := (le_mul_of_one_le_left (mul_nonneg h₀w hK) hOne).trans hScaled
    linarith
  have hℓwK : ℓ * (w * K) ≤ 1 := calc
    _ ≤ 12 * ((Cstar + 1) * m₂ * (w * K)) := by
      dsimp only [ℓ]
      have h := mul_nonneg h₀m₂ (mul_nonneg h₀w hK)
      nlinarith only [h]
    _ ≤ 1 := by linarith only [hScaled]
  have hPow (e f : ℝ) : t ^ e * t ^ f = t ^ (e + f) := (Real.rpow_add ht₀ e f).symm
  have hab : a ^ 2 ≤ b := calc
    _ = (w * K) * b := by
      dsimp only [a, b, w]
      rw [mul_pow, pow_two (t ^ (-(κ / 2))), hPow]
      rw [show t ^ ((1 - κ) / 2) * K * (K * t ^ (-((1 + κ) / 2))) =
        K ^ 2 * (t ^ ((1 - κ) / 2) * t ^ (-((1 + κ) / 2))) by ring, hPow]
      congr 2
      ring
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hwK hb
  have hap : a * p ≤ q := calc
    _ = (w * K) * q := by
      dsimp only [a, p, q, w]
      rw [show K * t ^ (-(κ / 2)) * (ℓ * K ^ 2 * t ^ (1 / 2 - κ)) =
        (ℓ * K ^ 3) * (t ^ (-(κ / 2)) * t ^ (1 / 2 - κ)) by ring,
        show t ^ ((1 - κ) / 2) * K * (ℓ * K ^ 2 * t ^ (-κ)) =
          (ℓ * K ^ 3) * (t ^ ((1 - κ) / 2) * t ^ (-κ)) by ring, hPow, hPow]
      congr 2
      ring
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hwK hq
  have hqb : q ≤ b := calc
    _ = ℓ * (w * K) * b := by
      dsimp only [q, b, w]
      rw [show ℓ * (t ^ ((1 - κ) / 2) * K) * (K * t ^ (-((1 + κ) / 2))) =
        ℓ * K ^ 2 * (t ^ ((1 - κ) / 2) * t ^ (-((1 + κ) / 2))) by ring, hPow]
      congr 2
      ring
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hℓwK hb
  have hpa : p ≤ a := calc
    _ = ℓ * (w * K) * a := by
      dsimp only [p, a, w]
      rw [show ℓ * (t ^ ((1 - κ) / 2) * K) * (K * t ^ (-(κ / 2))) =
        ℓ * K ^ 2 * (t ^ ((1 - κ) / 2) * t ^ (-(κ / 2))) by ring, hPow]
      congr 2
      ring
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hℓwK ha
  have hVa (x : Torus2) : ‖v x‖ ≤ a := le_mul_rpow_neg_of_weighted_le ht₀ (hV x)
  have hRp (x : Torus2) : ‖(u - v) x‖ ≤ p := calc
    _ ≤ (12 * (Cstar * m₂) * w * K ^ 2) * t ^ (-(κ / 2)) :=
      le_mul_rpow_neg_of_weighted_le ht₀ (hR x)
    _ = _ := by
      dsimp only [p, w, ℓ]
      rw [show 12 * (Cstar * m₂) * t ^ ((1 - κ) / 2) * K ^ 2 * t ^ (-(κ / 2)) =
        (12 * Cstar * m₂ * K ^ 2) * (t ^ ((1 - κ) / 2) * t ^ (-(κ / 2))) by ring, hPow]
      congr 2
      ring
  have hUa (x : Torus2) : ‖u x‖ ≤ 2 * a := by
    rw [show u x = (u - v) x + v x by simp, two_mul]
    exact (norm_add_le _ _).trans (add_le_add ((hRp x).trans hpa) (hVa x))
  have hDVb (x : Torus2) (i j : Fin 2) :
      ‖covD S.bracket (B t) i (fun y => v y j) x‖ ≤ b :=
    (norm_covD_le_norm_covariantGradientOneForm S (B t) v x i j).trans
      (le_mul_rpow_neg_of_weighted_le ht₀ (hDV x))
  have hDRq (x : Torus2) (i j : Fin 2) :
      ‖covD S.bracket (B t) i (fun y => (u - v) y j) x‖ ≤ q := calc
    _ ≤ ‖covariantGradientOneForm S.bracket (B t) (u - v) x‖ :=
      norm_covD_le_norm_covariantGradientOneForm S (B t) (u - v) x i j
    _ ≤ (12 * (Cstar * m₂) * w * K ^ 2) * t ^ (-((1 + κ) / 2)) :=
      le_mul_rpow_neg_of_weighted_le ht₀ (hDR x)
    _ = _ := by
      dsimp only [q, w, ℓ]
      rw [show 12 * (Cstar * m₂) * t ^ ((1 - κ) / 2) * K ^ 2 * t ^ (-((1 + κ) / 2)) =
        (12 * Cstar * m₂ * K ^ 2) * (t ^ ((1 - κ) / 2) * t ^ (-((1 + κ) / 2))) by ring, hPow]
      congr 2
      ring
  have hBt : IsYMFlowOn S (Icc 0 t) B :=
    ⟨hB.1.mono (prod_mono_left (Icc_subset_Icc_right ht.2)),
      fun r hr => hB.2 r (interior_mono (Icc_subset_Icc_right ht.2) hr)⟩
  refine (abs_integral_curvature_energy_error_le S ht₀ hBt hu hv hp hq hab hap hqb
    hVa hUa hRp hDVb hDRq).trans ?_
  let X := K ^ 3 * t ^ (-(1 + 3 * κ) / 2)
  let Y := K ^ 3 * t ^ ((1 - 3 * κ) / 2)
  let Z := K ^ 2 * t ^ (-κ)
  let KQ := 2 * (2 + C) * (2 + 3 * C) + (2 + 3 * C) ^ 2
  let J := 1 + 2 * C * (curvNorm S B (fun s => curvature S (B s)) 0 t 0).toReal
  let F₂ := Real.sqrt (∫ x, ‖F x‖ ^ 2)
  let U₂ := Real.sqrt (∫ s in 0..t, ∫ x, ‖U s x‖ ^ 2)
  have hX : 0 ≤ X := by positivity
  have hY : 0 ≤ Y := by positivity
  have hZ : 0 ≤ Z := by positivity
  have hKQ : 0 ≤ KQ := by positivity
  have hV₀ : 0 ≤ V := ENNReal.toReal_nonneg
  have hC : 0 ≤ C := norm_nonneg _
  have hba : b * a ^ 2 = X := by
    dsimp only [a, b, X]
    rw [mul_pow, pow_two (t ^ (-(κ / 2))),
      show K * t ^ (-((1 + κ) / 2)) * (K ^ 2 * (t ^ (-(κ / 2)) * t ^ (-(κ / 2)))) =
        K ^ 3 * (t ^ (-((1 + κ) / 2)) * (t ^ (-(κ / 2)) * t ^ (-(κ / 2)))) by ring,
      hPow, hPow]
    congr 2
    ring
  have hbq : b * q = ℓ * X := by
    dsimp only [b, q, X]
    rw [show K * t ^ (-((1 + κ) / 2)) * (ℓ * K ^ 2 * t ^ (-κ)) =
      (ℓ * K ^ 3) * (t ^ (-((1 + κ) / 2)) * t ^ (-κ)) by ring, hPow]
    rw [show -((1 + κ) / 2) + -κ = -(1 + 3 * κ) / 2 by ring]
    ring
  have hap' : a * p = ℓ * Y := by
    dsimp only [a, p, Y]
    rw [show K * t ^ (-(κ / 2)) * (ℓ * K ^ 2 * t ^ (1 / 2 - κ)) =
      (ℓ * K ^ 3) * (t ^ (-(κ / 2)) * t ^ (1 / 2 - κ)) by ring, hPow]
    rw [show -(κ / 2) + (1 / 2 - κ) = (1 - 3 * κ) / 2 by ring]
    ring
  have hp' : p / Real.sqrt t = ℓ * Z := by
    dsimp only [p, Z]
    rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg ht₀.le, mul_assoc, hPow]
    rw [show 1 / 2 - κ + -(1 / 2) = -κ by ring]
    ring
  have hℓ₃ : ℓ ≤ 12 * Cstar * m₃ := mul_le_mul_of_nonneg_left hm₂₃ (by positivity)
  have hJ : ℓ * J ≤ 12 * Cstar * (1 + 2 * C) * m₃ := by
    have h := mul_le_mul_of_nonneg_left
      (gronwallPertLoss_two_mul_curvatureGradient_loss_le S (C₀ := C₀) hT ht.2 hB)
      (show 0 ≤ 12 * Cstar by positivity)
    change 12 * Cstar * (m₂ * J) ≤ 12 * Cstar * ((1 + 2 * C) * m₃) at h
    simpa only [ℓ, mul_assoc] using h
  change ((4 * C + C ^ 2) * (b * a ^ 2) + KQ * (b * q)) * V +
    6 * C * a * p * Real.sqrt V * F₂ + 2 * (p * Real.sqrt V) * (J * U₂ / Real.sqrt t) ≤ _
  rw [hba, hbq, mul_assoc (6 * C) a p, hap']
  have hLast : 2 * (p * Real.sqrt V) * (J * U₂ / Real.sqrt t) =
      (ℓ * J) * (2 * Real.sqrt V * Z * U₂) := calc
    _ = (p / Real.sqrt t) * (J * (2 * Real.sqrt V * U₂)) := by ring
    _ = _ := by rw [hp']; ring
  rw [hLast]
  calc
    _ ≤ ((4 * C + C ^ 2) * (m₃ * X) + KQ * ((12 * Cstar * m₃) * X)) * V +
        6 * C * ((12 * Cstar * m₃) * Y) * Real.sqrt V * F₂ +
        (12 * Cstar * (1 + 2 * C) * m₃) * (2 * Real.sqrt V * Z * U₂) := by
      have hX₃ : X ≤ m₃ * X := le_mul_of_one_le_left hX hm₃
      have hXY := mul_le_mul_of_nonneg_right hℓ₃ hX
      have hYY := mul_le_mul_of_nonneg_right hℓ₃ hY
      have hF₂ : 0 ≤ F₂ := Real.sqrt_nonneg _
      have hU₂ : 0 ≤ U₂ := Real.sqrt_nonneg _
      gcongr
    _ = _ := by ring

/-- The squared-energy error of a gauged perturbation has a uniform
coefficient depending only on the setting and the first-exit constant. -/
theorem exists_constant_abs_integral_curvature_energy_error_gauge_le
    (S : YMHSetting n 𝔤 V) {κ Cstar : ℝ} (hκ : κ < 1) (hCstar : 0 ≤ Cstar) :
    ∃ Cenergy : ℝ, 0 ≤ Cenergy ∧
    ∀ {T t C₀ K : ℝ}, t ∈ Ioc 0 T → 0 ≤ C₀ → 0 ≤ K →
    ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) B →
    ∀ {u v : Torus2 → OneFormVal 𝔤}, ContDiff ℝ 1 (u ∘ torusProj) →
      ContDiff ℝ 1 (v ∘ torusProj) →
    ∀ {g : Torus2 → S.G}, IsSmoothGauge S g →
    (Cstar + 1) * (gronwallPertLoss S C₀ T B 2).toReal * T ^ ((1 - κ) / 2) * K ≤ 1 / 10000 →
    (∀ x, t ^ (κ / 2) * ‖v x‖ ≤ K) →
    (∀ x, t ^ ((1 + κ) / 2) * ‖covariantGradientOneForm S.bracket (B t) v x‖ ≤ K) →
    (∀ x, t ^ (κ / 2) * ‖(u - v) x‖ ≤
      12 * (Cstar * (gronwallPertLoss S C₀ T B 2).toReal) * t ^ ((1 - κ) / 2) * K ^ 2) →
    (∀ x, t ^ ((1 + κ) / 2) * ‖covariantGradientOneForm S.bracket (B t) (u - v) x‖ ≤
      12 * (Cstar * (gronwallPertLoss S C₀ T B 2).toReal) * t ^ ((1 - κ) / 2) * K ^ 2) →
    let F (x : Torus2) := curvature S (B t) x 0 1
    let L := covariantCurl S (B t) v
    let Q (x : Torus2) := S.bracket (v x 0) (v x 1)
    let U (s : ℝ) := covariantGradient S.bracket (B s) (fun y => curvature S (B s) y 0 1)
    |(∫ x, ‖curvature S (S.matrixGaugeActionConn g (B t + u)) x 0 1‖ ^ 2) - (∫ x, ‖F x‖ ^ 2) -
        (∫ x, ‖L x‖ ^ 2) - 2 * (∫ x, inner ℝ (F x) (L x + Q x))| ≤
      Cenergy * (gronwallPertLoss S C₀ T B 3).toReal *
        (K ^ 2 * t ^ (-κ) * Real.sqrt (∫ s in 0..t, ∫ x, ‖U s x‖ ^ 2) +
          K ^ 3 * t ^ (-(1 + 3 * κ) / 2) +
          K ^ 3 * t ^ ((1 - 3 * κ) / 2) * Real.sqrt (∫ x, ‖F x‖ ^ 2)) := by
  let C := ‖S.bracket.toContinuousBilinearMap‖
  let V := (volume (univ : Set Torus2)).toReal
  let c₁ := ((4 * C + C ^ 2) + (2 * (2 + C) * (2 + 3 * C) + (2 + 3 * C) ^ 2) *
    (12 * Cstar)) * V
  let c₂ := 72 * C * Cstar * Real.sqrt V
  let c₃ := 24 * Cstar * (1 + 2 * C) * Real.sqrt V
  let Cenergy := c₁ + c₂ + c₃
  have hC : 0 ≤ C := norm_nonneg _
  have hVolume : 0 ≤ V := ENNReal.toReal_nonneg
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  have hc₃ : 0 ≤ c₃ := by positivity
  refine ⟨Cenergy, by positivity, ?_⟩
  intro T t C₀ K ht hC₀ hK B hB u v hUs hVs g hGs hSmall hV hDV hR hDR F L Q U
  have hBs : ContDiff ℝ 1 (B t ∘ torusProj) :=
    (contDiff_torusLift_slice hB.1 (Ioc_subset_Icc_self ht)).of_le (by simp)
  have hNorm (x : Torus2) :
      ‖curvature S (S.matrixGaugeActionConn g (B t + u)) x 0 1‖ =
        ‖curvature S (B t + u) x 0 1‖ := by
    simpa only [twoFormNorm_curvature_eq_norm] using
      S.twoFormNorm_curvature_matrixGaugeActionConn g hGs (A := B t + u)
        ((hBs.add hUs).differentiable (by simp)) x
  simp only [hNorm]
  have h := abs_integral_curvature_energy_error_le_of_weighted_jets S ht
    hκ hC₀ hCstar hK hB hUs hVs hSmall hV hDV hR hDR
  refine h.trans ?_
  let m := (gronwallPertLoss S C₀ T B 3).toReal
  let E₁ := K ^ 3 * t ^ (-(1 + 3 * κ) / 2)
  let E₂ := K ^ 3 * t ^ ((1 - 3 * κ) / 2) * Real.sqrt (∫ x, ‖F x‖ ^ 2)
  let E₃ := K ^ 2 * t ^ (-κ) * Real.sqrt (∫ s in 0..t, ∫ x, ‖U s x‖ ^ 2)
  have ht₀ : 0 < t := ht.1
  have hE₁ : 0 ≤ E₁ := by positivity
  have hE₂ : 0 ≤ E₂ := by positivity
  have hE₃ : 0 ≤ E₃ := by positivity
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  change m * (c₁ * E₁ + c₂ * E₂ + c₃ * E₃) ≤ Cenergy * m * (E₃ + E₁ + E₂)
  calc
    _ ≤ m * (Cenergy * E₁ + Cenergy * E₂ + Cenergy * E₃) := by
      have hc₁' : c₁ ≤ Cenergy := by dsimp only [Cenergy]; linarith
      have hc₂' : c₂ ≤ Cenergy := by dsimp only [Cenergy]; linarith
      have hc₃' : c₃ ≤ Cenergy := by dsimp only [Cenergy]; linarith
      gcongr
    _ = _ := by ring

/-- The prescribed Yang–Mills flow satisfies the squared-curvature energy
comparison after the same terminal gauge used for its initial trace. -/
theorem YMHSetting.exists_rough_yangMills_with_curvature_energy_on_prescribed_horizon
    (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) :
    ∃ Cstar Cenergy : ℝ, 0 ≤ Cstar ∧ 0 ≤ Cenergy ∧
    ∀ {T : ℝ}, 0 < T → T ≤ 1 →
    ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) B →
    ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
      IsCovHeatKernelCurv S S.bracket T B q →
    ∀ {u₀ : TestDual (OneFormVal 𝔤)}, u₀ ∈ negHolderSpace (-κ) →
    ∀ {v : ℝ → Torus2 → OneFormVal 𝔤},
      IsCovHeatPropagationCurv S S.bracket κ T B u₀ v →
    ∀ {C₀ K : ℝ}, 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ → 0 < K →
    (∀ t ∈ Ioc 0 T, ∀ x, t ^ (κ / 2) * ‖v t x‖ ≤ K) →
    (∀ t ∈ Ioc 0 T, ∀ x, t ^ ((1 + κ) / 2) *
      ‖covariantGradientOneForm S.bracket (B t) (v t) x‖ ≤ K) →
    (∀ t ∈ Ioc 0 T, ∀ x, t ^ (1 + κ / 2) *
      ‖covariantHessianOneForm S.bracket (B t) (v t) x‖ ≤ K) →
    (Cstar + 1) * (gronwallPertLoss S C₀ T B 2).toReal * T ^ ((1 - κ) / 2) * K ≤ 1 / 10000 →
    ∃ u : ℝ → C(Torus2, OneFormVal 𝔤), ∃ g : ℝ → Torus2 → S.G,
    ∃ B₀ : C(Torus2, OneFormVal 𝔤), ∃ Z : ℝ → TestDual (OneFormVal 𝔤),
      let B_g (t : ℝ) := S.matrixGaugeActionConn (g t) (B t + ⇑(u t))
      ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
        (Ioc 0 T ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1) (torusProj z.2))
        (Ioc 0 T ×ˢ univ) ∧
      (∀ x, g T x = 1) ∧ (∀ t ∈ Icc 0 T, IsHolderGauge S (1 - κ) (g t)) ∧
      (∀ t ∈ Icc 0 T, Tendsto
        (fun s => holderNormLtOne (1 - κ) (gaugeMatrix S (g s) - gaugeMatrix S (g t)))
        (𝓝[Icc 0 T] t) (𝓝 0)) ∧
      IsYMFlowOn S (Ioc 0 T) B_g ∧ ⇑B₀ = B 0 ∧ IsContNegHolderOn (-κ) (Icc 0 T) Z ∧
      IsGaugeActionConn S κ (g 0) (torusContinuousTestDual B₀ + u₀) (Z 0) ∧
      (∀ t ∈ Ioc 0 T, IsRepresentedBy (Z t) (B_g t)) ∧
      ∀ t ∈ Ioc 0 T,
        let F (x : Torus2) := curvature S (B t) x 0 1
        let L := covariantCurl S (B t) (v t)
        let Q (x : Torus2) := S.bracket (v t x 0) (v t x 1)
        let U (s : ℝ) := covariantGradient S.bracket (B s) (fun y => curvature S (B s) y 0 1)
        |(∫ x, ‖curvature S (B_g t) x 0 1‖ ^ 2) - (∫ x, ‖F x‖ ^ 2) -
            (∫ x, ‖L x‖ ^ 2) - 2 * (∫ x, inner ℝ (F x) (L x + Q x))| ≤
          Cenergy * (gronwallPertLoss S C₀ T B 3).toReal *
            (K ^ 2 * t ^ (-κ) * Real.sqrt (∫ s in 0..t, ∫ x, ‖U s x‖ ^ 2) +
              K ^ 3 * t ^ (-(1 + 3 * κ) / 2) +
              K ^ 3 * t ^ ((1 - 3 * κ) / 2) * Real.sqrt (∫ x, ‖F x‖ ^ 2)) := by
  obtain ⟨Cstar, hCstar, hSolve⟩ :=
    S.exists_rough_yangMills_with_curvature_bounds_on_prescribed_horizon hκ hκ'
  have hκ₁ : κ < 1 := hκ'.trans (by norm_num)
  obtain ⟨Cenergy, hCe, hEnergy⟩ :=
    exists_constant_abs_integral_curvature_energy_error_gauge_le S hκ₁ hCstar
  refine ⟨Cstar, Cenergy, hCstar, hCe, ?_⟩
  intro T hT hT₁ B hB q hq u₀ hu₀ v hv C₀ K hC₀ hK hv₀ hv₁ hv₂ hSmall
  obtain ⟨u, W, G, g, B₀, Z, hu, hW, hW₀, hG, hInt, hForce, hMild, hRem, hg, hEnd, hODE,
    hHolder, hCont, hYM, hDeriv, hB₀, hZ, hGauge, hRep, hCurv⟩ :=
    hSolve hT hT₁ hB hq hu₀ hv hC₀ hK hv₀ hv₁ hv₂ hSmall
  refine ⟨u, g, B₀, Z, hu, hg, hEnd, hHolder, hCont, hYM, hB₀, hZ, hGauge, hRep, ?_⟩
  intro t ht
  have hUs : ContDiff ℝ 1 (u t ∘ torusProj) := ((hMild t ht).2.1).of_le (by simp)
  have hVs : ContDiff ℝ 1 (v t ∘ torusProj) :=
    (contDiff_torusLift_slice hv.1.1 ht).of_le (by simp)
  have hGs : IsSmoothGauge S (g t) :=
    contDiff_torus_slice (f := fun s => gaugeMatrix S (g s)) hg ht
  have hC₀' : 0 ≤ C₀ := le_trans (by positivity : 0 ≤ 108 * ‖S.bracket.toContinuousBilinearMap‖) hC₀
  exact hEnergy ht hC₀' hK.le hB hUs hVs hGs hSmall
    (hv₀ t ht) (hv₁ t ht) (fun x => (hRem t ht x).1) (fun x => (hRem t ht x).2.1)

end YangMillsGlobal

end
