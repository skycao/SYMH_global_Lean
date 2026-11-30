/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.CurvatureGradientLocalization
public import YangMillsGlobal.Heat.CurvatureKernelBounds
public import YangMillsGlobal.YMFlow.FlatHeat.TorusJet
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.FlatHeat.CircleKernel
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

/-! # Covariant smoothing of the background Duhamel term -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace YangMillsGlobal

open Proofs

private theorem circleHeatKernel_gaussian_lower {d : ℝ} (hd : 0 < d)
    (z : AddCircle (2 * Real.pi)) :
    (Real.sqrt (4 * Real.pi * d))⁻¹ * Real.exp (-‖z‖ ^ 2 / (4 * d)) ≤
      circleHeatKernel d z := by
  induction z using QuotientAddGroup.induction_on with
  | H ξ =>
    let P := 2 * Real.pi
    let k : ℤ := -round (P⁻¹ * ξ)
    let g (j : ℤ) := Real.exp (-((ξ + (j : ℝ) * P) ^ 2) / (4 * d))
    have h : Summable g := by
      by_contra hNot
      have hPos := circleHeatKernel_pos d hd (ξ : AddCircle P)
      rw [circleHeatKernel_coe d ξ hd] at hPos
      change 0 < (Real.sqrt (4 * Real.pi * d))⁻¹ * ∑' j, g j at hPos
      rw [tsum_eq_zero_of_not_summable hNot, mul_zero] at hPos
      exact (lt_irrefl 0) hPos
    have hEq : ‖(ξ : AddCircle P)‖ ^ 2 = (ξ + (k : ℝ) * P) ^ 2 := by
      rw [AddCircle.norm_eq, sq_abs]
      simp only [k, Int.cast_neg, neg_mul, sub_eq_add_neg]
    rw [circleHeatKernel_coe d ξ hd, hEq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact h.le_tsum k (fun j _ => Real.exp_nonneg _)

/-- A Gaussian in the product torus distance is dominated by a multiple
of the mass-one torus heat kernel at eight times the lag. -/
theorem exp_neg_norm_sq_le_torusHeatKernel {d : ℝ} (hd : 0 < d) (z : Torus2) :
    Real.exp (-‖z‖ ^ 2 / (16 * d)) ≤ 32 * Real.pi * d * torusHeatKernel (8 * d) z := by
  let P := ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2
  have hP : P ≤ 2 * ‖z‖ ^ 2 := by
    have h (j : Fin 2) : ‖z j‖ ^ 2 ≤ ‖z‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (norm_nonneg z)).mp le_rfl j) 2
    dsimp only [P]
    linarith only [h 0, h 1]
  have hExp : Real.exp (-‖z‖ ^ 2 / (16 * d)) ≤ Real.exp (-P / (4 * (8 * d))) := by
    apply Real.exp_le_exp.mpr
    rw [show 4 * (8 * d) = 2 * (16 * d) by ring, ← div_div (-P) 2 (16 * d)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [hP]
  let N := (Real.sqrt (4 * Real.pi * (8 * d)))⁻¹
  have hN : N * N = (32 * Real.pi * d)⁻¹ := by
    dsimp only [N]
    rw [← mul_inv, ← pow_two, Real.sq_sqrt (by positivity)]
    congr 1
    ring
  have hK : (32 * Real.pi * d)⁻¹ * Real.exp (-P / (4 * (8 * d))) ≤
      torusHeatKernel (8 * d) z := by
    rw [torusHeatKernel, Fin.prod_univ_two]
    calc
      _ = (N * Real.exp (-‖z 0‖ ^ 2 / (4 * (8 * d)))) *
          (N * Real.exp (-‖z 1‖ ^ 2 / (4 * (8 * d)))) := by
        rw [← hN, show -P / (4 * (8 * d)) =
          -‖z 0‖ ^ 2 / (4 * (8 * d)) + -‖z 1‖ ^ 2 / (4 * (8 * d)) by
            dsimp only [P]; ring, Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul (circleHeatKernel_gaussian_lower (by positivity) _)
        (circleHeatKernel_gaussian_lower (by positivity) _) (by positivity)
        (circleHeatKernel_pos _ (by positivity) _).le
  exact hExp.trans ((inv_mul_le_iff₀ (by positivity : 0 < 32 * Real.pi * d)).mp hK)

/-- The Gaussian bound has spatial integral of order the lag for the
unnormalized product torus volume. -/
theorem integral_exp_neg_dist_sq_le {d : ℝ} (hd : 0 < d) (x : Torus2) :
    (∫ y : Torus2, Real.exp (-dist x y ^ 2 / (16 * d))) ≤ 32 * Real.pi * d := by
  have hExp : Continuous (fun y : Torus2 => Real.exp (-dist x y ^ 2 / (16 * d))) :=
    Real.continuous_exp.comp (((continuous_const.dist continuous_id).pow 2).neg.div_const _)
  have hK := (continuous_torusHeatKernel (show 0 < 8 * d by positivity)).comp
    (continuous_const.sub continuous_id : Continuous (fun y : Torus2 => x - y))
  calc
    _ ≤ ∫ y : Torus2, (32 * Real.pi * d) * torusHeatKernel (8 * d) (x - y) :=
      integral_mono (hExp.integrable_of_hasCompactSupport (.of_compactSpace _))
        ((continuous_const.mul hK).integrable_of_hasCompactSupport (.of_compactSpace _))
        (fun y => by
          rw [dist_eq_norm]
          exact exp_neg_norm_sq_le_torusHeatKernel hd (x - y))
    _ = _ := by
      rw [integral_const_mul, integral_sub_left_eq_self (torusHeatKernel (8 * d)) volume x,
        integral_torusHeatKernel (by positivity : 0 < 8 * d), mul_one]

section CovariantGradient

variable {n : ℕ} {𝔨 E V : Type*}
  [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The spatial integral of the actual first terminal covariant derivative
of a curvature heat kernel applied to a continuous field. -/
@[expose] noncomputable def covariantCurvatureHeatGradientIntegral
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (Bt : Torus2 → OneFormVal 𝔨)
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E)
    (s t : ℝ) (g : C(Torus2, OneFormVal E)) (x : Torus2) : OneFormVal (OneFormVal E) :=
  ∫ y, covariantGradientOneForm act Bt (fun z => q s y t z (g y)) x

/-- The curvature loss in the spatially integrated first-gradient bound. -/
@[expose] noncomputable def curvatureHeatGradientFactor
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔨) (s t : ℝ) : ℝ :=
  Real.exp (2 * ∫ r in s..t, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) *
    (1 + weightedCurvatureGradient01L1 S act B s t)

private theorem curvatureHeatGradientFactor_nonneg
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔨) {s t : ℝ} (hst : s ≤ t) :
    0 ≤ curvatureHeatGradientFactor S act B s t := by
  have h : 0 ≤ weightedCurvatureGradient01L1 S act B s t := by
    apply intervalIntegral.integral_nonneg hst
    intro r _
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by positivity) (Real.iSup_nonneg fun _ => norm_nonneg _))
  unfold curvatureHeatGradientFactor
  exact mul_nonneg (Real.exp_nonneg _) (by linarith only [h])

private theorem continuousOn_torusSupNorm {F : Type*} [NormedAddCommGroup F]
    {t : ℝ} {W : ℝ → Torus2 → F}
    (hW : Continuous (fun p : Icc (0 : ℝ) t × Torus2 => W p.1 p.2)) :
    ContinuousOn (fun s => ⨆ x : Torus2, ‖W s x‖) (Icc 0 t) := by
  let P : C(Icc (0 : ℝ) t × Torus2, F) := ⟨_, hW⟩
  rw [continuousOn_iff_continuous_domRestrict]
  exact P.curry.continuous.norm.congr fun s => (P.curry s).norm_eq_iSup_norm

private theorem continuousOn_curvatureGradientFactor_inputs
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {t : ℝ} (ht : 0 < t)
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2)) (Icc 0 t ×ˢ univ)) :
    ContinuousOn (fun s => ⨆ x : Torus2, ‖curvatureHeatPotential S act (B s) x‖) (Icc 0 t) ∧
    ContinuousOn (fun s => ⨆ x : Torus2, ‖covariantGradient S.bracket (B s)
      (fun z => curvature S (B s) z 0 1) x‖) (Icc 0 t) := by
  let D := Icc (0 : ℝ) t ×ˢ (univ : Set (Fin 2 → ℝ))
  let U (i : Fin 2) (p : ℝ × (Fin 2 → ℝ)) := B p.1 (torusProj p.2) i
  let F (i j : Fin 2) (r : ℝ) (x : Torus2) := curvature S (B r) x i j
  have hU₂ (i : Fin 2) : ContDiffOn ℝ (1 + 1) (U i) D := by
    simpa only [one_add_one_eq_two] using (contDiffOn_piLp 2).1 hB i
  have hU₁ (i : Fin 2) := (hU₂ i).of_le (by simp : (1 : ℕ∞ω) ≤ 1 + 1)
  have hP (i j : Fin 2) := contDiffOn_torusPartial_lift
    (f := fun r x => B r x i) ht (hU₂ i) j
  have hF (i j : Fin 2) :
      ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => F i j p.1 (torusProj p.2)) D := by
    have h := (S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn (hU₁ i)).clm_apply
      (hU₁ j)
    exact ((hP j i).sub (hP i j)).add h
  have hFc (i j : Fin 2) : Continuous (fun p : Icc (0 : ℝ) t × Torus2 => F i j p.1 p.2) :=
    continuous_torusLift_slab (hF i j).continuousOn
  have hPot : Continuous (fun p : Icc (0 : ℝ) t × Torus2 =>
      curvatureHeatPotential S act (B p.1) p.2) :=
    ((curvatureHeatAction act).continuous.comp
      (continuous_pi fun i => continuous_pi (hFc i))).const_smul (2 : ℝ)
  have hGrad (j : Fin 2) : Continuous (fun p : Icc (0 : ℝ) t × Torus2 =>
      covD S.bracket (B p.1) j (F 0 1 p.1) p.2) := by
    apply continuous_torusLift_slab (f := fun s => covD S.bracket (B s) j (F 0 1 s))
    have hPartial := contDiffOn_torusPartial_lift (f := F 0 1) ht (m := 0)
      (by simpa only [zero_add] using hF 0 1) j
    exact hPartial.continuousOn.add
      ((S.bracket.toContinuousBilinearMap.continuous.comp_continuousOn
        (hU₁ j).continuousOn).clm_apply (hF 0 1).continuousOn)
  exact ⟨continuousOn_torusSupNorm hPot, continuousOn_torusSupNorm
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔨)).symm.continuous.comp
      (continuous_pi hGrad))⟩

/-- On an initially smooth slab, every source interval has at most the
curvature loss of the full interval starting at zero. -/
theorem curvatureHeatGradientFactor_le_initial
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2)) (Icc 0 t ×ˢ univ)) :
    curvatureHeatGradientFactor S act B s t ≤ curvatureHeatGradientFactor S act B 0 t ∧
      Real.exp (∫ r in s..t, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) ≤
        curvatureHeatGradientFactor S act B 0 t := by
  let P (r : ℝ) := ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖
  let F (r : ℝ) := 2 * ‖act.toContinuousBilinearMap‖ *
    ⨆ z : Torus2, ‖covariantGradient S.bracket (B r) (fun y => curvature S (B r) y 0 1) z‖
  have ht := hs.trans_lt hst
  obtain ⟨hPc, hF'⟩ := continuousOn_curvatureGradientFactor_inputs S act ht hB
  have hFc : ContinuousOn F (Icc 0 t) := hF'.const_mul _
  have hP₀ (r : ℝ) : 0 ≤ P r := Real.iSup_nonneg fun _ => norm_nonneg _
  have hF₀ (r : ℝ) : 0 ≤ F r :=
    mul_nonneg (by positivity) (Real.iSup_nonneg fun _ => norm_nonneg _)
  have hP : (∫ r in s..t, P r) ≤ ∫ r in 0..t, P r :=
    intervalIntegral.integral_mono_interval hs hst.le le_rfl (Eventually.of_forall hP₀)
      (hPc.intervalIntegrable_of_Icc ht.le)
  have hP' : 0 ≤ ∫ r in 0..t, P r := intervalIntegral.integral_nonneg ht.le fun r _ => hP₀ r
  let w (a r : ℝ) := Real.sqrt (r - a) * F r
  have hW (a : ℝ) : ContinuousOn (w a) (Icc 0 t) :=
    ((Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).continuousOn).mul hFc
  have hW₀ (a r : ℝ) : 0 ≤ w a r := mul_nonneg (Real.sqrt_nonneg _) (hF₀ r)
  have hSub : Icc s t ⊆ Icc 0 t := Icc_subset_Icc_left hs
  have hM : weightedCurvatureGradient01L1 S act B s t ≤
      weightedCurvatureGradient01L1 S act B 0 t := by
    change (∫ r in s..t, w s r) ≤ ∫ r in 0..t, w 0 r
    calc
      _ ≤ ∫ r in s..t, w 0 r := intervalIntegral.integral_mono_on_of_le_Ioo hst.le
        ((hW s).mono hSub |>.intervalIntegrable_of_Icc hst.le)
        ((hW 0).mono hSub |>.intervalIntegrable_of_Icc hst.le) (fun r _ => by
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith only [hs])) (hF₀ r))
      _ ≤ _ := intervalIntegral.integral_mono_interval hs hst.le le_rfl
        (Eventually.of_forall (hW₀ 0)) ((hW 0).intervalIntegrable_of_Icc ht.le)
  have hM₀ : 0 ≤ weightedCurvatureGradient01L1 S act B 0 t :=
    intervalIntegral.integral_nonneg ht.le fun r _ => hW₀ 0 r
  have hMₛ : 0 ≤ weightedCurvatureGradient01L1 S act B s t :=
    intervalIntegral.integral_nonneg hst.le fun r _ => hW₀ s r
  constructor
  · unfold curvatureHeatGradientFactor
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hP (by norm_num)))
      (add_le_add le_rfl hM) (by linarith only [hMₛ]) (Real.exp_nonneg _)
  · unfold curvatureHeatGradientFactor
    exact (Real.exp_le_exp.mpr (hP.trans (by linarith only [hP']))).trans
      (le_mul_of_one_le_right (Real.exp_nonneg _) (by linarith only [hM₀]))

/-- Spatial integration of the actual terminal curvature-kernel gradient
leaves one inverse square root of the elapsed time. -/
theorem exists_norm_covariantCurvatureHeatGradientIntegral_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
        IsCovHeatKernelCurv S act T B q →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (g : C(Torus2, OneFormVal E)) (x : Torus2),
        ‖covariantCurvatureHeatGradientIntegral act (B t) q s t g x‖ ≤
          C * curvatureHeatGradientFactor S act B s t * ‖g‖ / Real.sqrt (t - s) := by
  obtain ⟨C, hC, hGrad⟩ :=
    Proofs.exists_norm_covariantGradientOneForm_isCovHeatKernelCurv_le_gaussian
      (𝔨 := 𝔨) (E := E) (V := V) (n := n)
  refine ⟨32 * Real.pi * C, by positivity, ?_⟩
  intro S act hAct hSkew s t T B hB q hq hs hst ht hLag g x
  let d := t - s
  let M := curvatureHeatGradientFactor S act B s t
  let D := C * M * ‖g‖ / (d * Real.sqrt d)
  have hd : 0 < d := sub_pos.mpr hst
  have hM : 0 ≤ M := curvatureHeatGradientFactor_nonneg S act B hst.le
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let G (y : Torus2) := Real.exp (-dist x y ^ 2 / (16 * d))
  have hG : Continuous G :=
    Real.continuous_exp.comp (((continuous_const.dist continuous_id).pow 2).neg.div_const _)
  have hBound (y : Torus2) :
      ‖covariantGradientOneForm act (B t) (fun z => q s y t z (g y)) x‖ ≤ D * G y := by
    have h := hGrad S act hAct hSkew hB hq hs hst ht hLag y x (g y)
    have hCoeff : Real.exp (2 * ∫ r in s..t, ⨆ z : Torus2,
        ‖curvatureHeatPotential S act (B r) z‖) *
        (C * (1 + weightedCurvatureGradient01L1 S act B s t)) = C * M := by
      dsimp only [M, curvatureHeatGradientFactor]
      ring
    have hPoint := (mul_nonneg hC.le hM).trans_eq hCoeff.symm
    refine h.trans ?_
    dsimp only [D, G, M, curvatureHeatGradientFactor, d]
    rw [← mul_div_assoc, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (mul_nonneg hd.le (Real.sqrt_nonneg _))
    have hNorm := mul_le_mul_of_nonneg_left (g.norm_coe_le_norm y) hPoint
    have hMul := mul_le_mul_of_nonneg_right hNorm (Real.exp_nonneg (-dist x y ^ 2 / (16 * (t - s))))
    convert hMul using 1 <;> ring
  calc
    _ ≤ ∫ y : Torus2, D * G y :=
      norm_integral_le_of_norm_le
        ((hG.const_mul D).integrable_of_hasCompactSupport (.of_compactSpace _))
        (Eventually.of_forall hBound)
    _ = D * ∫ y : Torus2, G y := integral_const_mul _ _
    _ ≤ D * (32 * Real.pi * d) :=
      mul_le_mul_of_nonneg_left (integral_exp_neg_dist_sq_le hd x) hD
    _ = _ := by
      change C * M * ‖g‖ / (d * Real.sqrt d) * (32 * Real.pi * d) =
        (32 * Real.pi * C) * M * ‖g‖ / Real.sqrt d
      field_simp [hd.ne', (Real.sqrt_pos.2 hd).ne']

/-- The zeroth-order bound of the curvature heat operator on continuous
data follows from the exact mass of the scalar majorant. -/
theorem norm_integral_curvatureHeatKernel_apply_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    (g : C(Torus2, OneFormVal E)) (x : Torus2) :
    ‖∫ y, q s y t x (g y)‖ ≤
      Real.exp (∫ r in s..t, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) * ‖g‖ := by
  let P := Real.exp (∫ r in s..t, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖)
  let K (y : Torus2) := torusHeatKernel (t - s) (x - y)
  have hD : 0 < t - s := sub_pos.mpr hst
  have hK : Continuous K :=
    (continuous_torusHeatKernel hD).comp (continuous_const.sub continuous_id)
  have hK₀ (y : Torus2) : 0 ≤ K y := (torusHeatKernel_pos hD _).le
  have hP : 0 ≤ P := Real.exp_nonneg _
  have hI : Integrable (fun y => (P * ‖g‖) * K y) volume :=
    (hK.const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hPoint (y : Torus2) : ‖q s y t x (g y)‖ ≤ (P * ‖g‖) * K y := by
    calc
      _ ≤ ‖q s y t x‖ * ‖g y‖ := (q s y t x).le_opNorm _
      _ ≤ (P * K y) * ‖g‖ := mul_le_mul
        (norm_isCovHeatKernelCurv_le_torusHeatKernel S act hSkew
          (hB.1.of_le (by simp)) hq hs hst ht y x)
        (g.norm_coe_le_norm y) (norm_nonneg _) (mul_nonneg hP (hK₀ y))
      _ = _ := by ring
  calc
    _ ≤ ∫ y, (P * ‖g‖) * K y := norm_integral_le_of_norm_le hI (Eventually.of_forall hPoint)
    _ = _ := by
      rw [integral_const_mul]
      change (P * ‖g‖) * (∫ y, torusHeatKernel (t - s) (x - y)) = P * ‖g‖
      rw [integral_sub_left_eq_self (torusHeatKernel (t - s)) volume x,
        integral_torusHeatKernel hD, mul_one]

end CovariantGradient

section KernelJet

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem continuous_torusFirstJet_family {P : Type*} [TopologicalSpace P]
    {f : P → Torus2 → W} (hf : ∀ p, ContDiff ℝ 1 (f p ∘ torusProj))
    (hV : Continuous (fun z : P × Torus2 => f z.1 z.2))
    (hD : ∀ j, Continuous (fun z : P × Torus2 => torusPartial j (f z.1) z.2)) :
    Continuous (fun p => torusFirstJet (f p) (hf p)) := by
  have hV' : Continuous (fun p => (torusFirstJet (f p) (hf p)).1.1) :=
    ContinuousMap.continuous_of_continuous_uncurry _ hV
  have hD' : Continuous (fun p => (torusFirstJet (f p) (hf p)).1.2) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : P × Torus2 => torusSpatialDerivative (f z.1) z.2)
    apply continuous_finsetSum
    intro j _
    exact ((ContinuousLinearMap.smulRightL ℝ (Fin 2 → ℝ) W) _).continuous.comp (hD j)
  exact Topology.IsEmbedding.subtypeVal.continuous_iff.mpr (hV'.prodMk hD')

private theorem continuous_terminalPartial_kernel_pair
    {K : Torus2 → Torus2 → W}
    (hK : ContDiff ℝ 1
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => K (torusProj p.1) (torusProj p.2)))
    (j : Fin 2) :
    Continuous (fun p : Torus2 × Torus2 => torusPartial j (K p.1) p.2) := by
  apply (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
  let h (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := K (torusProj p.1) (torusProj p.2)
  let d : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (0, Pi.single j 1)
  have hC := (ContinuousLinearMap.apply ℝ W d).continuous.comp (contDiff_one_iff_fderiv.mp hK).2
  apply hC.congr
  intro p
  have hLine := (hK.differentiable (by simp) p).hasFDerivAt.comp p.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
  change HasFDerivAt (K (torusProj p.1) ∘ torusProj) _ p.2 at hLine
  change (fderiv ℝ h p) d = torusPartial j (K (torusProj p.1)) (torusProj p.2)
  rw [torusPartial_torusProj hLine.differentiableAt, hLine.fderiv]
  rfl

private theorem torusPartial_apply_kernel
    {K : Torus2 → W →L[ℝ] W} (hK : ContDiff ℝ 1 (K ∘ torusProj))
    (w : W) (j : Fin 2) (x : Torus2) :
    torusPartial j (fun z => K z w) x = torusPartial j K x w := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have h := (hK.differentiable (by simp) ξ).hasFDerivAt
  have hApply := (ContinuousLinearMap.apply ℝ W w).hasFDerivAt.comp ξ h
  change HasFDerivAt ((fun z => K z w) ∘ torusProj) _ ξ at hApply
  rw [torusPartial_torusProj hApply.differentiableAt, hApply.fderiv,
    torusPartial_torusProj h.differentiableAt]
  rfl

private theorem continuous_torusFirstJet_kernel_apply
    {K : Torus2 → Torus2 → W →L[ℝ] W}
    (hK : ContDiff ℝ 1
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => K (torusProj p.1) (torusProj p.2)))
    (g : C(Torus2, W))
    (h : ∀ y, ContDiff ℝ 1 ((fun x => K y x (g y)) ∘ torusProj)) :
    Continuous (fun y => torusFirstJet (fun x => K y x (g y)) (h y)) := by
  have hC : Continuous (fun p : Torus2 × Torus2 => K p.1 p.2) :=
    (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
      hK.continuous
  apply continuous_torusFirstJet_family h (hC.clm_apply (g.continuous.comp continuous_fst))
  intro j
  apply ((continuous_terminalPartial_kernel_pair hK j).clm_apply
    (g.continuous.comp continuous_fst)).congr
  intro p
  have hSlice (y : Torus2) : ContDiff ℝ 1 (K y ∘ torusProj) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective y
    exact hK.comp (contDiff_const.prodMk contDiff_id)
  exact (torusPartial_apply_kernel (hSlice p.1) (g p.1) j p.2).symm

private noncomputable def torusJetValueCLM : torusC1Submodule W →L[ℝ] C(Torus2, W) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (torusC1Submodule W).subtypeL

private theorem continuous_torusIntegral_family [CompleteSpace W] {P : Type*}
    [TopologicalSpace P] {f : P → Torus2 → W}
    (h : Continuous (fun p : P × Torus2 => f p.1 p.2)) :
    Continuous (fun p => ∫ y, f p y) := by
  let F (p : P) : C(Torus2, W) :=
    ⟨f p, h.comp (continuous_const.prodMk continuous_id)⟩
  let I : C(Torus2, W) →ₗ[ℝ] W :=
    { toFun := fun u => ∫ y, u y
      map_add' := fun u v => integral_add
        (u.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        (v.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      map_smul' := fun r u => integral_smul r (fun y => u y) }
  have hI (u : C(Torus2, W)) : ‖I u‖ ≤ (volume : Measure Torus2).real univ * ‖u‖ := by
    calc
      _ ≤ ‖u‖ * (volume : Measure Torus2).real univ :=
        norm_integral_le_of_norm_le_const (Eventually.of_forall u.norm_coe_le_norm)
      _ = _ := mul_comm _ _
  exact (I.mkContinuous _ hI).continuous.comp
    (ContinuousMap.continuous_of_continuous_uncurry F h)

end KernelJet

section CovariantJet

variable {n : ℕ} {𝔨 E V : Type*}
  [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

noncomputable local instance curvatureDerivativeNormedAddCommGroup :
    NormedAddCommGroup ((Fin 2 → ℝ) →L[ℝ] OneFormVal E) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance curvatureDerivativeNormedSpace :
    NormedSpace ℝ ((Fin 2 → ℝ) →L[ℝ] OneFormVal E) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

noncomputable local instance curvatureDerivativeFieldNormedAddCommGroup :
    NormedAddCommGroup C(Torus2, (Fin 2 → ℝ) →L[ℝ] OneFormVal E) := inferInstance

noncomputable local instance curvatureDerivativeFieldNormedSpace :
    NormedSpace ℝ C(Torus2, (Fin 2 → ℝ) →L[ℝ] OneFormVal E) := inferInstance

noncomputable local instance curvatureJetNormedAddCommGroup :
    NormedAddCommGroup (torusC1Submodule (OneFormVal E)) :=
  AddSubgroupClass.normedAddCommGroup (torusC1Submodule (OneFormVal E))

noncomputable local instance curvatureJetNormedSpace :
    NormedSpace ℝ (torusC1Submodule (OneFormVal E)) :=
  Submodule.normedSpace (torusC1Submodule (OneFormVal E))

private noncomputable def covariantGradientAtJetCLM
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (Bt : Torus2 → OneFormVal 𝔨) (x : Torus2) :
    torusC1Submodule (OneFormVal E) →L[ℝ] OneFormVal (OneFormVal E) :=
  let φ := OneFormVal E
  let U := (ContinuousMap.evalCLM (R := ℝ) (M := φ) x).comp (torusJetValueCLM (W := φ))
  let D := (ContinuousMap.evalCLM (R := ℝ) (M := (Fin 2 → ℝ) →L[ℝ] φ) x).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (torusC1Submodule φ).subtypeL)
  let P (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
  let L (i j : Fin 2) :=
    (P i).comp ((ContinuousLinearMap.apply ℝ φ (Pi.single j 1)).comp D) +
      (act (Bt x j)).toContinuousLinearMap.comp ((P i).comp U)
  let outer := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => φ)).symm.toContinuousLinearMap
  let inner := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => E)).symm.toContinuousLinearMap
  outer.comp (ContinuousLinearMap.pi fun i => inner.comp (ContinuousLinearMap.pi (L i)))

omit [FiniteDimensional ℝ 𝔨] in
private theorem covariantGradientAtJetCLM_apply
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (Bt : Torus2 → OneFormVal 𝔨)
    (J : torusC1Submodule (OneFormVal E)) (x : Torus2) :
    covariantGradientAtJetCLM act Bt x J = covariantGradientOneForm act Bt J.1.1 x := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
  have h := P.hasFDerivAt.comp ξ (J.2 ξ)
  change HasFDerivAt ((fun y => J.1.1 y i) ∘ torusProj) _ ξ at h
  change P (J.1.2 (torusProj ξ) (Pi.single j 1)) +
    act (Bt (torusProj ξ) j) (J.1.1 (torusProj ξ) i) =
    covD act Bt j (fun y => J.1.1 y i) (torusProj ξ)
  rw [covD, torusPartial_torusProj h.differentiableAt, h.fderiv]
  rfl

/-- The curvature heat operator on a continuous field has a genuine first
spatial jet at each positive lag. Its covariant derivative is the
integral of the terminal derivatives of the actual kernel. -/
theorem exists_covariantCurvatureHeatJet
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    (g : C(Torus2, OneFormVal E)) :
    ∃ J : torusC1Submodule (OneFormVal E),
      (∀ x, J.1.1 x = ∫ y, q s y t x (g y)) ∧
      ∀ x, covariantGradientOneForm act (B t) J.1.1 x =
        covariantCurvatureHeatGradientIntegral act (B t) q s t g x := by
  let K (y x : Torus2) := q s y t x
  have hF : IsFundamentalSolOn (fun r => covLapCurv S act (B r)) T q := hq
  have hK : ContDiff ℝ 1
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => K (torusProj p.1) (torusProj p.2)) :=
    (hF.1.comp_contDiff
      (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
      (fun _ => ⟨hs, hst, ht⟩)).of_le (by simp)
  have hSlice (y : Torus2) : ContDiff ℝ 1 (K y ∘ torusProj) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective y
    exact hK.comp (contDiff_const.prodMk contDiff_id)
  have hColumn (y : Torus2) : ContDiff ℝ 1 ((fun x => K y x (g y)) ∘ torusProj) := by
    have h := ((ContinuousLinearMap.apply ℝ (OneFormVal E) (g y)).contDiff (n := 1)).comp (hSlice y)
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using h
  let F (y : Torus2) := torusFirstJet (fun x => K y x (g y)) (hColumn y)
  have hFc : Continuous F := continuous_torusFirstJet_kernel_apply hK g hColumn
  have hI : Integrable F volume := hFc.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨∫ y, F y, ?_, ?_⟩
  · intro x
    let L := (ContinuousMap.evalCLM (R := ℝ) (M := OneFormVal E) x).comp
      (torusJetValueCLM (W := OneFormVal E))
    change L (∫ y, F y) = ∫ y, q s y t x (g y)
    rw [← L.integral_comp_comm hI]
    rfl
  · intro x
    let L := covariantGradientAtJetCLM act (B t) x
    rw [← covariantGradientAtJetCLM_apply]
    change L (∫ y, F y) = _
    rw [← L.integral_comp_comm hI]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => covariantGradientAtJetCLM_apply act (B t) (F y) x

private theorem continuous_curvatureKernel_terminalPartial
    {L : ℝ → (Torus2 → OneFormVal E) → Torus2 → OneFormVal E} {t T : ℝ}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsFundamentalSolOn L T q) (ht : t ≤ T) (j : Fin 2) :
    Continuous (fun p : Ioo (0 : ℝ) t × Torus2 × Torus2 =>
      torusPartial j (q p.1 p.2.1 t) p.2.2) := by
  let C := Fin 2 → ℝ
  let D := Ioo (0 : ℝ) t ×ˢ (univ : Set (C × C))
  let f (p : ℝ × C × C) := q p.1 (torusProj p.2.1) t (torusProj p.2.2)
  let d : ℝ × C × C := (0, 0, Pi.single j 1)
  have hMap : MapsTo (fun p : ℝ × C × C => (p.1, p.2.1, t, p.2.2)) D
      {p : ℝ × C × ℝ × C | 0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 ≤ T} := by
    intro p hp
    have hs : p.1 ∈ Ioo (0 : ℝ) t := hp.1
    exact ⟨hs.1, hs.2, ht⟩
  have hf : ContDiffOn ℝ 1 f D :=
    (hq.1.comp
      (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
        (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd)))).contDiffOn
      hMap).of_le (by simp)
  have hOpen : IsOpen D := isOpen_Ioo.prod isOpen_univ
  have hD := hf.continuousOn_fderiv_of_isOpen hOpen (by simp)
  let r (p : Ioo (0 : ℝ) t × C × C) : ℝ × C × C := (p.1, p.2)
  have hr : Continuous r := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hMem (p : Ioo (0 : ℝ) t × C × C) : r p ∈ D :=
    ⟨p.1.property, mem_univ _⟩
  have hCont := (ContinuousLinearMap.apply ℝ (OneFormVal E →L[ℝ] OneFormVal E) d).continuous.comp
    (hD.comp_continuous hr hMem)
  apply ((IsOpenQuotientMap.id).prodMap
    (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap)).continuous_comp_iff.mp
  apply hCont.congr
  intro p
  have h := ((hf.differentiableOn (by simp) (r p) (hMem p)).differentiableAt
    (hOpen.mem_nhds (hMem p))).hasFDerivAt
  have hline := (hasFDerivAt_const (p.1 : ℝ) p.2.2).prodMk
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.2.1 p.2.2)
  have hSlice := h.comp p.2.2 hline
  change HasFDerivAt (q p.1 (torusProj p.2.1) t ∘ torusProj) _ p.2.2 at hSlice
  change fderiv ℝ f (r p) d = torusPartial j (q p.1 (torusProj p.2.1) t) (torusProj p.2.2)
  rw [torusPartial_torusProj hSlice.differentiableAt, hSlice.fderiv]
  rfl

private theorem continuous_curvatureKernel_on_sourceInterval
    {L : ℝ → (Torus2 → OneFormVal E) → Torus2 → OneFormVal E} {t T : ℝ}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsFundamentalSolOn L T q) (ht : t ≤ T) :
    Continuous (fun p : Ioo (0 : ℝ) t × Torus2 × Torus2 => q p.1 p.2.1 t p.2.2) := by
  apply ((IsOpenQuotientMap.id).prodMap
    (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap)).continuous_comp_iff.mp
  exact hq.1.continuousOn.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_fst.comp continuous_snd).prodMk
        (continuous_const.prodMk (continuous_snd.comp continuous_snd))))
    (fun p => ⟨p.1.property.1, p.1.property.2, ht⟩)

/-- For continuous forcing in the source time, the first jets of the
actual kernel actions form a continuous path on the open time interval
before the terminal slice. -/
theorem exists_continuous_covariantCurvatureHeatJet
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (ht : t ≤ T)
    (g : ℝ → C(Torus2, OneFormVal E)) (hg : ContinuousOn g (Ioo 0 t)) :
    ∃ J : C(Ioo 0 t, torusC1Submodule (OneFormVal E)), ∀ s x,
      (J s).1.1 x = (∫ y, q s y t x (g s y)) ∧
      covariantGradientOneForm act (B t) (J s).1.1 x =
        covariantCurvatureHeatGradientIntegral act (B t) q s t (g s) x := by
  let P := Ioo (0 : ℝ) t
  have hQ : IsFundamentalSolOn (fun r => covLapCurv S act (B r)) T q := hq
  have hJets (s : P) := exists_covariantCurvatureHeatJet S act hq s.property.1 s.property.2 ht (g s)
  choose J hJ hG using hJets
  refine ⟨⟨J, ?_⟩, fun s x => ⟨hJ s x, hG s x⟩⟩
  let A (p : P × Torus2) (x : Torus2) := q p.1 p.2 t x (g p.1 p.2)
  have hSlice (s : P) (y : Torus2) : ContDiff ℝ 1 (q s y t ∘ torusProj) := by
    obtain ⟨η, rfl⟩ := torusProj_surjective y
    exact (hQ.1.comp_contDiff
      (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
      (fun _ => ⟨s.property.1, s.property.2, ht⟩)).of_le (by simp)
  have hA (p : P × Torus2) : ContDiff ℝ 1 (A p ∘ torusProj) := by
    have h := ((ContinuousLinearMap.apply ℝ (OneFormVal E) (g p.1 p.2)).contDiff (n := 1)).comp
      (hSlice p.1 p.2)
    simpa only [A, Function.comp_def, ContinuousLinearMap.apply_apply] using h
  let pmap (p : (P × Torus2) × Torus2) : P × Torus2 × Torus2 := (p.1.1, p.1.2, p.2)
  have hpmap : Continuous pmap :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hg' : Continuous (fun p : (P × Torus2) × Torus2 => g p.1.1 p.1.2) :=
    continuous_eval.comp (((hg.domRestrict.comp continuous_fst).prodMk continuous_snd).comp
      continuous_fst)
  have hV : Continuous (fun p : (P × Torus2) × Torus2 => A p.1 p.2) :=
    ((continuous_curvatureKernel_on_sourceInterval hQ ht).comp hpmap).clm_apply hg'
  have hD (j : Fin 2) :
      Continuous (fun p : (P × Torus2) × Torus2 => torusPartial j (A p.1) p.2) := by
    apply (((continuous_curvatureKernel_terminalPartial hQ ht j).comp hpmap).clm_apply hg').congr
    intro p
    exact (torusPartial_apply_kernel (hSlice p.1.1 p.1.2) (g p.1.1 p.1.2) j p.2).symm
  let F (p : P × Torus2) := torusFirstJet (A p) (hA p)
  have hF : Continuous F := continuous_torusFirstJet_family hA hV hD
  apply (continuous_torusIntegral_family (f := fun s y => F (s, y)) hF).congr
  intro s
  apply torusC1_ext_value
  intro x
  let L := (ContinuousMap.evalCLM (R := ℝ) (M := OneFormVal E) x).comp
    (torusJetValueCLM (W := OneFormVal E))
  have hI : Integrable (fun y => F (s, y)) volume :=
    (hF.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  change L (∫ y, F (s, y)) = (J s).1.1 x
  rw [← L.integral_comp_comm hI, hJ s x]
  rfl

/-- The loss from the first terminal derivative is controlled by the
unweighted force integral and the source's first Volterra term. The
time weight is obtained from `√t ≤ √(t - s) + √s`. -/
theorem intervalIntegrable_force_div_sqrt_lag {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo 0 t)) (hpos : ∀ s ∈ Ioo 0 t, 0 ≤ f s)
    (hI : IntervalIntegrable f volume 0 t)
    (hW : IntervalIntegrable (fun s => Real.sqrt s * f s / Real.sqrt (t - s)) volume 0 t) :
    IntervalIntegrable (fun s => f s / Real.sqrt (t - s)) volume 0 t ∧
    Real.sqrt t * (∫ s in 0..t, f s / Real.sqrt (t - s)) ≤
      (∫ s in 0..t, f s) + ∫ s in 0..t, Real.sqrt s * f s / Real.sqrt (t - s) := by
  let u (s : ℝ) := f s / Real.sqrt (t - s)
  let v (s : ℝ) := Real.sqrt t * u s
  let d (s : ℝ) := f s + Real.sqrt s * f s / Real.sqrt (t - s)
  have huc : ContinuousOn u (Ioo 0 t) := hf.div
    ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn)
    (fun s hs => (Real.sqrt_pos.2 (sub_pos.mpr hs.2)).ne')
  have hvc : ContinuousOn v (Ioo 0 t) := huc.const_mul _
  have hv₀ (s : ℝ) (hs : s ∈ Ioo 0 t) : 0 ≤ v s :=
    mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (hpos s hs) (Real.sqrt_nonneg _))
  have hB (s : ℝ) (hs : s ∈ Ioo 0 t) : v s ≤ d s := by
    have hLag : 0 < Real.sqrt (t - s) := Real.sqrt_pos.2 (sub_pos.mpr hs.2)
    have hS : Real.sqrt t ≤ Real.sqrt (t - s) + Real.sqrt s := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith only [Real.sq_sqrt (sub_nonneg.mpr hs.2.le), Real.sq_sqrt hs.1.le,
        mul_nonneg hLag.le (Real.sqrt_nonneg s)]
    calc
      _ ≤ (Real.sqrt (t - s) + Real.sqrt s) * u s :=
        mul_le_mul_of_nonneg_right hS (div_nonneg (hpos s hs) hLag.le)
      _ = _ := by
        dsimp only [u, d]
        field_simp [hLag.ne']
  have hDI : IntervalIntegrable d volume 0 t := hI.add hW
  have hvI : IntervalIntegrable v volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le] at hDI ⊢
    apply hDI.mono' (hvc.aestronglyMeasurable measurableSet_Ioo)
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    exact Eventually.of_forall fun s hs => by
      rw [Real.norm_of_nonneg (hv₀ s hs)]
      exact hB s hs
  have huI : IntervalIntegrable u volume 0 t := by
    have h := hvI.const_mul (Real.sqrt t)⁻¹
    simp only [v, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 ht).ne', one_mul] at h
    exact h
  refine ⟨huI, ?_⟩
  have h := intervalIntegral.integral_mono_on_of_le_Ioo ht.le hvI hDI hB
  simpa only [v, d, u, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hI hW]
    using h

omit [FiniteDimensional ℝ E] in
private theorem norm_oneForm_le_of_component_bounds (v : OneFormVal E) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ i, ‖v i‖ ≤ M) : ‖v‖ ≤ 2 * M := by
  rw [PiLp.norm_eq_of_L2, Real.sqrt_le_left (mul_nonneg (by norm_num) hM), Fin.sum_univ_two]
  have h0 := pow_le_pow_left₀ (norm_nonneg (v 0)) (h 0) 2
  have h1 := pow_le_pow_left₀ (norm_nonneg (v 1)) (h 1) 2
  nlinarith only [h0, h1, sq_nonneg M]

private theorem norm_covariantJet_le
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (Bt : Torus2 → OneFormVal 𝔨)
    (J : torusC1Submodule (OneFormVal E)) {A U D : ℝ} (hA : 0 ≤ A)
    (hU : 0 ≤ U) (hD : 0 ≤ D)
    (hBt : ∀ x, ‖Bt x‖ ≤ A)
    (hVal : ∀ x, ‖J.1.1 x‖ ≤ U)
    (hGrad : ∀ x, ‖covariantGradientOneForm act Bt J.1.1 x‖ ≤ D) :
    ‖J‖ ≤ 2 * (U + 2 * (D + ‖act.toContinuousBilinearMap‖ * A * U)) := by
  let L := ‖act.toContinuousBilinearMap‖ * A
  have hL : 0 ≤ L := mul_nonneg (norm_nonneg _) hA
  have hC : ContDiff ℝ 1 (J.1.1 ∘ torusProj) := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun ξ => (J.2 ξ).differentiableAt, ?_⟩
    rw [show fderiv ℝ (J.1.1 ∘ torusProj) = J.1.2 ∘ torusProj from
      funext fun ξ => (J.2 ξ).fderiv]
    exact J.1.2.continuous.comp torusProj_isOpenQuotientMap.continuous
  have hη (x : Torus2) (j : Fin 2) : ‖torusPartial j J.1.1 x‖ ≤ 2 * (D + L * U) := by
    apply norm_oneForm_le_of_component_bounds _ (add_nonneg hD (mul_nonneg hL hU))
    intro i
    have hCoord : torusPartial j (fun y => J.1.1 y i) x = (torusPartial j J.1.1 x) i := by
      obtain ⟨ξ, rfl⟩ := torusProj_surjective x
      let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
      have h := P.hasFDerivAt.comp ξ (J.2 ξ)
      change HasFDerivAt ((fun y => J.1.1 y i) ∘ torusProj) _ ξ at h
      rw [torusPartial_torusProj h.differentiableAt, h.fderiv,
        torusPartial_eq_torusC1Submodule_snd]
      rfl
    have hCov :
        ‖covD act Bt j (fun y => J.1.1 y i) x‖ ≤ D :=
      (PiLp.norm_apply_le (covariantGradientOneForm act Bt J.1.1 x i) j).trans
        ((PiLp.norm_apply_le (covariantGradientOneForm act Bt J.1.1 x) i).trans (hGrad x))
    have hB : ‖Bt x j‖ ≤ A := (PiLp.norm_apply_le (Bt x) j).trans (hBt x)
    have hV : ‖J.1.1 x i‖ ≤ U := (PiLp.norm_apply_le (J.1.1 x) i).trans (hVal x)
    have hAct : ‖act (Bt x j) (J.1.1 x i)‖ ≤ L * U := by
      rw [← act.toContinuousBilinearMap_apply]
      calc
        _ ≤ ‖act.toContinuousBilinearMap (Bt x j)‖ * ‖J.1.1 x i‖ :=
          (act.toContinuousBilinearMap (Bt x j)).le_opNorm _
        _ ≤ _ := mul_le_mul ((act.toContinuousBilinearMap.le_opNorm (Bt x j)).trans
            (mul_le_mul_of_nonneg_left hB (norm_nonneg _))) hV (norm_nonneg _) hL
    rw [← hCoord]
    have hEq : torusPartial j (fun y => J.1.1 y i) x =
        covD act Bt j (fun y => J.1.1 y i) x - act (Bt x j) (J.1.1 x i) := by
      rw [covD, add_sub_cancel_right]
    rw [hEq]
    exact (norm_sub_le _ _).trans (add_le_add hCov hAct)
  have hJ : J = torusFirstJet J.1.1 hC := torusC1_ext_value fun _ => rfl
  rw [hJ]
  apply norm_torusFirstJet_le hC (add_nonneg hU
    (mul_nonneg (by norm_num) (add_nonneg hD (mul_nonneg hL hU))))
  · exact fun x => (hVal x).trans (le_add_of_nonneg_right (by positivity))
  · exact fun x j => (hη x j).trans (le_add_of_nonneg_left hU)

private theorem intervalIntegrable_of_norm_le_open {W : Type*}
    [NormedAddCommGroup W] {t : ℝ} (ht : 0 < t) {f : ℝ → W} {b : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo 0 t)) (hb : IntervalIntegrable b volume 0 t)
    (h : ∀ s ∈ Ioo 0 t, ‖f s‖ ≤ b s) : IntervalIntegrable f volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le] at hb ⊢
  exact hb.mono' (hf.aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall h))

private theorem norm_intervalIntegral_le_of_norm_le_open {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {t : ℝ} (ht : 0 < t)
    {f : ℝ → W} {b : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo 0 t)) (hb : IntervalIntegrable b volume 0 t)
    (h : ∀ s ∈ Ioo 0 t, ‖f s‖ ≤ b s) : ‖∫ s in 0..t, f s‖ ≤ ∫ s in 0..t, b s :=
  (intervalIntegral.norm_integral_le_integral_norm ht.le).trans
    (intervalIntegral.integral_mono_on_of_le_Ioo ht.le
      (intervalIntegrable_of_norm_le_open ht hf hb h).norm hb h)

/-- The actual curvature Duhamel term has a first spatial jet at time
`t`. Its value and covariant derivative obey the order-zero and
order-one forcing estimates on the initially smooth background slab. -/
theorem exists_covariantCurvatureDuhamel_firstJet :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}, IsYMFlowOn S (Icc 0 T) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
        IsCovHeatKernelCurv S act T B q → 0 < t → t ≤ T → t ≤ 1 →
      ∀ (g : ℝ → C(Torus2, OneFormVal E)), ContinuousOn g (Ioo 0 t) →
        IntervalIntegrable (fun s => ‖g s‖) volume 0 t →
        IntervalIntegrable (fun s => Real.sqrt s * ‖g s‖ / Real.sqrt (t - s)) volume 0 t →
        ∃ J : torusC1Submodule (OneFormVal E), ∀ x,
          J.1.1 x = (∫ s in 0..t, ∫ y, q s y t x (g s y)) ∧
          covariantGradientOneForm act (B t) J.1.1 x =
            (∫ s in 0..t, covariantCurvatureHeatGradientIntegral act (B t) q s t (g s) x) ∧
          ‖J.1.1 x‖ ≤ curvatureHeatGradientFactor S act B 0 t * (∫ s in 0..t, ‖g s‖) ∧
          Real.sqrt t * ‖covariantGradientOneForm act (B t) J.1.1 x‖ ≤
            C * curvatureHeatGradientFactor S act B 0 t *
              ((∫ s in 0..t, ‖g s‖) + ∫ s in 0..t, Real.sqrt s * ‖g s‖ / Real.sqrt (t - s)) := by
  obtain ⟨C, hC, hK⟩ := exists_norm_covariantCurvatureHeatGradientIntegral_le
    (𝔨 := 𝔨) (E := E) (V := V) (n := n)
  refine ⟨C, hC, ?_⟩
  intro S act hAct hSkew t T B hB q hq ht htT ht₁ g hgc hRaw hWeighted
  let M := curvatureHeatGradientFactor S act B 0 t
  have hM : 0 ≤ M := curvatureHeatGradientFactor_nonneg S act B ht.le
  have hCM : 0 ≤ C * M := mul_nonneg hC.le hM
  have hB₂ : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc 0 t ×ˢ univ) :=
    (hB.1.of_le (by simp)).mono (Set.prod_mono (Icc_subset_Icc_right htT) (fun _ h => h))
  have hB' : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (Set.prod_mono Ioc_subset_Icc_self (fun _ h => h)),
      fun s hs => hB.2 s (interior_mono Ioc_subset_Icc_self hs)⟩
  obtain ⟨H, hH⟩ := exists_continuous_covariantCurvatureHeatJet S act hq htT g hgc
  let Z (s : ℝ) : torusC1Submodule (OneFormVal E) :=
    if hs : s ∈ Ioo 0 t then H ⟨s, hs⟩ else 0
  have hZ (s : ℝ) (hs : s ∈ Ioo 0 t) : Z s = H ⟨s, hs⟩ := dite_eq_left hs
  have hZc : ContinuousOn Z (Ioo 0 t) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact H.continuous.congr fun s => (hZ s s.property).symm
  let f (s : ℝ) := ‖g s‖
  let f₁ (s : ℝ) := f s / Real.sqrt (t - s)
  obtain ⟨hF₁, hTime⟩ := intervalIntegrable_force_div_sqrt_lag ht hgc.norm
    (fun s _ => norm_nonneg (g s)) hRaw hWeighted
  have hVal (s : ℝ) (hs : s ∈ Ioo 0 t) (x : Torus2) : ‖(Z s).1.1 x‖ ≤ M * f s := by
    rw [hZ s hs, (hH ⟨s, hs⟩ x).1]
    have h := norm_integral_curvatureHeatKernel_apply_le S act hSkew hB' hq hs.1 hs.2 htT (g s) x
    exact h.trans
      (mul_le_mul_of_nonneg_right
        (curvatureHeatGradientFactor_le_initial S act hs.1.le hs.2 hB₂).2 (norm_nonneg _))
  have hGrad (s : ℝ) (hs : s ∈ Ioo 0 t) (x : Torus2) :
      ‖covariantGradientOneForm act (B t) (Z s).1.1 x‖ ≤ (C * M) * f₁ s := by
    rw [hZ s hs, (hH ⟨s, hs⟩ x).2]
    have h := hK S act hAct hSkew hB' hq hs.1 hs.2 htT
      ((sub_le_self _ hs.1.le).trans ht₁) (g s) x
    apply h.trans
    change C * curvatureHeatGradientFactor S act B s t * f s / Real.sqrt (t - s) ≤
      (C * M) * (f s / Real.sqrt (t - s))
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (curvatureHeatGradientFactor_le_initial S act hs.1.le hs.2 hB₂).1
        hC.le) (div_nonneg (norm_nonneg (g s)) (Real.sqrt_nonneg _))
  have hBc : Continuous (B t) := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice hB₂ ⟨ht.le, le_rfl⟩).continuous
  obtain ⟨A, hAb⟩ := isCompact_univ.exists_bound_of_continuousOn hBc.continuousOn
  have hA : 0 ≤ A := (norm_nonneg (B t 0)).trans (hAb 0 (mem_univ _))
  let D (s : ℝ) := 2 * (M * f s + 2 * ((C * M) * f₁ s +
    (‖act.toContinuousBilinearMap‖ * A) * (M * f s)))
  have hDI : IntervalIntegrable D volume 0 t := by
    have hValI := hRaw.const_mul M
    have hGradI := hF₁.const_mul (C * M)
    exact (hValI.add ((hGradI.add (hValI.const_mul
      (‖act.toContinuousBilinearMap‖ * A))).const_mul 2)).const_mul 2
  have hZI : IntervalIntegrable Z volume 0 t :=
    intervalIntegrable_of_norm_le_open ht hZc hDI fun s hs =>
      norm_covariantJet_le act (B t) (Z s) hA (mul_nonneg hM (norm_nonneg _))
        (mul_nonneg hCM (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)))
        (fun x => hAb x (mem_univ _)) (hVal s hs) (hGrad s hs)
  refine ⟨∫ s in 0..t, Z s, ?_⟩
  intro x
  let L := (ContinuousMap.evalCLM (R := ℝ) (M := OneFormVal E) x).comp
    (torusJetValueCLM (W := OneFormVal E))
  let G := covariantGradientAtJetCLM act (B t) x
  have hVL : (∫ s in 0..t, Z s).1.1 x = ∫ s in 0..t, L (Z s) := by
    change L (∫ s in 0..t, Z s) = _
    exact (L.intervalIntegral_comp_comm hZI).symm
  have hGL : covariantGradientOneForm act (B t) (∫ s in 0..t, Z s).1.1 x =
      ∫ s in 0..t, G (Z s) := by
    rw [← covariantGradientAtJetCLM_apply]
    exact (G.intervalIntegral_comp_comm hZI).symm
  refine ⟨hVL.trans (intervalIntegral.integral_congr_Ioo_of_le ht.le (fun s hs => ?_)),
    hGL.trans (intervalIntegral.integral_congr_Ioo_of_le ht.le (fun s hs => ?_)), ?_, ?_⟩
  · change (Z s).1.1 x = _
    rw [hZ s hs, (hH ⟨s, hs⟩ x).1]
  · rw [covariantGradientAtJetCLM_apply, hZ s hs, (hH ⟨s, hs⟩ x).2]
  · rw [hVL, ← intervalIntegral.integral_const_mul]
    exact norm_intervalIntegral_le_of_norm_le_open ht (L.continuous.comp_continuousOn hZc)
      (hRaw.const_mul M) fun s hs => hVal s hs x
  · rw [hGL]
    have hN := norm_intervalIntegral_le_of_norm_le_open ht (G.continuous.comp_continuousOn hZc)
      (hF₁.const_mul (C * M)) fun s hs => by
        change ‖covariantGradientAtJetCLM act (B t) x (Z s)‖ ≤ _
        rw [covariantGradientAtJetCLM_apply]
        exact hGrad s hs x
    rw [intervalIntegral.integral_const_mul] at hN
    calc
      _ ≤ Real.sqrt t * ((C * M) * ∫ s in 0..t, f₁ s) :=
        mul_le_mul_of_nonneg_left hN (Real.sqrt_nonneg _)
      _ = (C * M) * (Real.sqrt t * ∫ s in 0..t, f₁ s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hTime hCM

end CovariantJet

end YangMillsGlobal

end
