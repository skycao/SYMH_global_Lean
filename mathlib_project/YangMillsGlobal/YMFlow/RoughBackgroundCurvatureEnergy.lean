module

public import YangMillsGlobal.Frozen.Setting.CovDivCurvature
public import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureGradientBound
public import YangMillsGlobal.YMFlow.RoughComparison
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import YangMillsGlobal.Heat.BackwardRegularity
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.CovariantIntegral
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.TorusCalculus
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Curvature energy of the prescribed rough perturbation -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval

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

end YangMillsGlobal

end
