/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.HigherCurvatureKernelGradients
public import YangMillsGlobal.YMFlow.Gauge.BackgroundTemporalODE
public import YangMillsGlobal.YMFlow.FlowCalculus

import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.InvNorm.GaugeInvariance
import YangMillsGlobal.YMFlow.Gauge.ChartSmoothBootstrap
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-! # Spatial derivative estimates for the terminal background gauge -/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Matrix.Norms.Operator NNReal Topology

namespace YangMillsGlobal.YMHSetting

private noncomputable local instance {n : ℕ} : TopologicalSpace (GaugeMatrixSpace n) :=
  let m : MetricSpace (GaugeMatrixSpace n) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

local notation "GaugeMatrixDerivAt" =>
  @HasDerivAt ℝ _ (GaugeMatrixSpace _)
    Matrix.linftyOpNormedAddCommGroup.toAddCommGroup Matrix.linftyOpNormedSpace.toModule
    (@UniformSpace.toTopologicalSpace _
      Matrix.linftyOpNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace) _

local notation "GaugeMatrixDerivWithinAt" =>
  @HasDerivWithinAt ℝ _ (GaugeMatrixSpace _)
    Matrix.linftyOpNormedAddCommGroup.toAddCommGroup Matrix.linftyOpNormedSpace.toModule
    (@UniformSpace.toTopologicalSpace _
      Matrix.linftyOpNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace) _

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

/-- Express the ordinary spatial derivative of the background divergence in terms
of the ordered covariant Hessian and the connection bracket. -/
theorem torusPartial_backgroundCovDivergence_eq {B u : Torus2 → OneFormVal 𝔤}
    (hB : ContDiff ℝ 1 (B ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj))
    (i : Fin 2) (x : Torus2) :
    torusPartial i (backgroundCovDivergence S B u) x =
      (∑ j : Fin 2, covariantHessianOneForm S.bracket B u x j j i) -
        S.bracket (B x i) (backgroundCovDivergence S B u x) := by
  let F (j : Fin 2) := covD S.bracket B j (fun y => u y j)
  have hF (j : Fin 2) : Differentiable ℝ (F j ∘ torusProj) := by
    have huj : ContDiff ℝ 2 ((fun y => u y j) ∘ torusProj) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp hu
    exact (contDiff_covD_comp_torusProj S.bracket (m := 1) hB
      (by simpa only [one_add_one_eq_two] using huj) j).differentiable (by simp)
  have hPartial : torusPartial i (backgroundCovDivergence S B u) x =
      ∑ j : Fin 2, torusPartial i (F j) x := by
    obtain ⟨y, rfl⟩ := torusProj_surjective x
    have hLine (j : Fin 2) := hasDerivAt_torusLine (hF j y) i
    have hSum := HasDerivAt.sum (u := Finset.univ) (fun j _ => hLine j)
    have hDiff : Differentiable ℝ (backgroundCovDivergence S B u ∘ torusProj) := by
      exact Differentiable.sum (u := Finset.univ) (fun j _ => hF j)
    exact (hasDerivAt_torusLine (hDiff y) i).unique hSum
  rw [hPartial]
  change _ = (∑ j : Fin 2, covD S.bracket B i (F j) x) -
    S.bracket (B x i) (∑ j : Fin 2, F j x)
  simp only [covD, Finset.sum_add_distrib, map_sum, add_sub_cancel_right]

/-- The spatial derivative of the background divergence is controlled by the
covariant Hessian and a first-derivative term. -/
theorem norm_torusPartial_backgroundCovDivergence_le {B u : Torus2 → OneFormVal 𝔤}
    (hB : ContDiff ℝ 1 (B ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj))
    (i : Fin 2) (x : Torus2) :
    ‖torusPartial i (backgroundCovDivergence S B u) x‖ ≤
      2 * ‖covariantHessianOneForm S.bracket B u x‖ +
        (‖S.bracket.toContinuousBilinearMap‖ * ‖B x i‖) *
          (2 * ‖covariantGradientOneForm S.bracket B u x‖) := by
  let H := covariantHessianOneForm S.bracket B u x
  have hH : ‖∑ j : Fin 2, H j j i‖ ≤ 2 * ‖H‖ := calc
    ‖∑ j : Fin 2, H j j i‖ ≤ ∑ j : Fin 2, ‖H j j i‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 2, ‖H‖ := Finset.sum_le_sum fun j _ =>
      (PiLp.norm_apply_le (H j j) i).trans
        ((PiLp.norm_apply_le (H j) j).trans (PiLp.norm_apply_le H j))
    _ = 2 * ‖H‖ := by simp [two_mul]
  have hBnd : ‖S.bracket (B x i) (backgroundCovDivergence S B u x)‖ ≤
      (‖S.bracket.toContinuousBilinearMap‖ * ‖B x i‖) *
        (2 * ‖covariantGradientOneForm S.bracket B u x‖) := by
    have hb := S.bracket.toContinuousBilinearMap.le_opNorm₂ (B x i)
      (backgroundCovDivergence S B u x)
    exact hb.trans (mul_le_mul_of_nonneg_left (S.norm_backgroundCovDivergence_le B u x)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  rw [S.torusPartial_backgroundCovDivergence_eq hB hu i x]
  exact (norm_sub_le _ _).trans (add_le_add hH hBnd)

private theorem hasDerivAt_inv_matrixOf (g : ℝ → S.G) {t : ℝ}
    {X : GaugeMatrixSpace n} (hg : HasDerivAt (fun s => S.matrixOf (g s)) X t) :
    HasDerivAt (fun s => S.matrixOf (g s)⁻¹)
      (-(S.matrixOf (g t)⁻¹ * X * S.matrixOf (g t)⁻¹)) t := by
  let tr : GaugeMatrixSpace n →L[ℝ] GaugeMatrixSpace n :=
    (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap
  have hInv (s : ℝ) : S.matrixOf (g s)⁻¹ = (S.matrixOf (g s)).transpose :=
    S.gaugeMatrix_inv_eq_transpose (fun _ => g s) 0
  have hTranspose : HasDerivAt (fun s => S.matrixOf (g s)⁻¹) X.transpose t := by
    rw [funext hInv]
    exact tr.hasFDerivAt.comp_hasDerivAt t hg
  have hProd := hTranspose.mul hg
  have hUnit (s : ℝ) : S.matrixOf (g s)⁻¹ * S.matrixOf (g s) = 1 := by
    rw [← S.matrixOf_mul, inv_mul_cancel, S.matrixOf_one]
  rw [show (fun s => S.matrixOf (g s)⁻¹) * (fun s => S.matrixOf (g s)) =
    fun _ => 1 from funext hUnit] at hProd
  have hZero := hProd.unique (hasDerivAt_const t (1 : GaugeMatrixSpace n))
  have hMN : S.matrixOf (g t) * S.matrixOf (g t)⁻¹ = 1 := by
    rw [← S.matrixOf_mul, mul_inv_cancel, S.matrixOf_one]
  refine hTranspose.congr_deriv ?_
  calc
    X.transpose = X.transpose * S.matrixOf (g t) * S.matrixOf (g t)⁻¹ := by
      rw [mul_assoc, hMN, mul_one]
    _ = (X.transpose * S.matrixOf (g t) + S.matrixOf (g t)⁻¹ * X) * S.matrixOf (g t)⁻¹ -
          S.matrixOf (g t)⁻¹ * X * S.matrixOf (g t)⁻¹ := by
      rw [add_mul, add_sub_cancel_right]
    _ = _ := by rw [hZero, zero_mul, zero_sub]

/-- Differentiating the right matrix gauge equation in space gives the time
equation for its spatial right logarithmic derivative. -/
theorem hasDerivAt_torusPartial_matrixOf_mul_inv {I : Set ℝ}
    {g : ℝ → Torus2 → S.G} {w : ℝ → Torus2 → 𝔤} {t : ℝ} (ht : t ∈ interior I)
    (hg : ContDiffOn ℝ 2
      (fun z : ℝ × (Fin 2 → ℝ) => S.matrixOf (g z.1 (torusProj z.2))) (I ×ˢ univ))
    (hw : Differentiable ℝ (w t ∘ torusProj))
    (hTime : ∀ x, GaugeMatrixDerivAt (fun s => S.matrixOf (g s x))
      (S.matrixOf (g t x) * S.ι (w t x)) t)
    (x : Torus2) (i : Fin 2) :
    GaugeMatrixDerivAt
      (fun s => torusPartial i (fun y => S.matrixOf (g s y)) x * S.matrixOf (g s x)⁻¹)
      (S.matrixOf (g t x) * S.ι (torusPartial i (w t) x) * S.matrixOf (g t x)⁻¹) t := by
  let M (s : ℝ) (y : Torus2) : GaugeMatrixSpace n := S.matrixOf (g s y)
  let N (s : ℝ) : GaugeMatrixSpace n := S.matrixOf (g s x)⁻¹
  let P (s : ℝ) : GaugeMatrixSpace n := torusPartial i (M s) x
  let W (y : Torus2) : GaugeMatrixSpace n := S.ι (w t y)
  have hM : Differentiable ℝ (M t ∘ torusProj) :=
    (contDiff_torus_slice hg (interior_subset ht)).differentiable (by simp)
  have hSpace : torusPartial i (fun y => M t y * W y) x =
      P t * W x + M t x * S.ι (torusPartial i (w t) x) := by
    obtain ⟨y, rfl⟩ := torusProj_surjective x
    have hMl := hasDerivAt_torusLine (hM y) i
    have hWl := S.ι.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_torusLine (hw y) i)
    have hMW : DifferentiableAt ℝ ((fun z => M t z * W z) ∘ torusProj) y :=
      (hM y).mul (S.ι.toContinuousLinearMap.differentiableAt.comp y (hw y))
    have hProd := hMl.mul hWl
    simpa only [P, W, Function.comp_apply, LinearMap.coe_toContinuousLinearMap',
      zero_smul, add_zero] using (hasDerivAt_torusLine hMW i).unique hProd
  have hP := hasDerivAt_torusPartial ht hg hTime x i
  rw [hSpace] at hP
  have hN := S.hasDerivAt_inv_matrixOf (fun s => g s x) (hTime x)
  have hNM : N t * M t x = 1 := by
    change S.matrixOf (g t x)⁻¹ * S.matrixOf (g t x) = 1
    rw [← S.matrixOf_mul, inv_mul_cancel, S.matrixOf_one]
  change HasDerivAt N (-(N t * (M t x * W x) * N t)) t at hN
  rw [← mul_assoc (N t), hNM, one_mul] at hN
  change HasDerivAt P (P t * W x + M t x * S.ι (torusPartial i (w t) x)) t at hP
  have h := hP.mul hN
  refine h.congr_deriv ?_
  noncomm_ring

private theorem continuousOn_torusMatrix_time {E : Type*} [TopologicalSpace E] {I : Set ℝ}
    {f : ℝ → Torus2 → E} (hf : ContinuousOn
      (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2)) (I ×ˢ univ)) (x : Torus2) :
    ContinuousOn (fun s => f s x) I := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  exact hf.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hs => ⟨hs, mem_univ y⟩)

/-- The terminal identity makes the spatial right logarithmic derivative vanish
at the terminal slice. Integrating its evolution gives a weighted spatial bound. -/
theorem exists_weighted_norm_torusPartial_matrixOf_mul_inv_le {T p K : ℝ}
    (hp : 0 < p) (hK : 0 ≤ K) {g : ℝ → Torus2 → S.G} {w : ℝ → Torus2 → 𝔤}
    (hg : ContDiffOn ℝ ∞
      (fun z : ℝ × (Fin 2 → ℝ) => S.matrixOf (g z.1 (torusProj z.2))) (Ioc 0 T ×ˢ univ))
    (hw : ContDiffOn ℝ ∞
      (fun z : ℝ × (Fin 2 → ℝ) => w z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (hEnd : ∀ x, g T x = 1)
    (hTime : ∀ t ∈ Ioo 0 T, ∀ x, GaugeMatrixDerivAt (fun s => S.matrixOf (g s x))
      (S.matrixOf (g t x) * S.ι (w t x)) t)
    (hCoeff : ∀ t ∈ Ioc 0 T, ∀ x i, ‖torusPartial i (w t) x‖ ≤ K * t ^ (-p - 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 T, ∀ (x : Torus2) (i : Fin 2),
      t ^ p * ‖(torusPartial i (fun y => S.matrixOf (g t y)) x *
        S.matrixOf (g t x)⁻¹ : GaugeMatrixSpace n)‖ ≤ C := by
  let B : ℝ := (n : ℝ) * ‖S.ι.toContinuousLinearMap‖ * n
  have hB : 0 ≤ B := mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (Nat.cast_nonneg _)
  let C := B * K
  have hC : 0 ≤ C := mul_nonneg hB hK
  refine ⟨C / p, div_nonneg hC hp.le, fun t ht x i => ?_⟩
  let M (s : ℝ) (y : Torus2) : GaugeMatrixSpace n := S.matrixOf (g s y)
  let N (s : ℝ) : GaugeMatrixSpace n := S.matrixOf (g s x)⁻¹
  let R (s : ℝ) : GaugeMatrixSpace n := torusPartial i (M s) x * N s
  let Z (s : ℝ) : GaugeMatrixSpace n := M s x * S.ι (torusPartial i (w s) x) * N s
  have hM : ContinuousOn (fun s => M s x) (Ioc 0 T) :=
    continuousOn_torusMatrix_time (f := M) hg.continuousOn x
  have hN : ContinuousOn N (Ioc 0 T) := by
    have hInv (s : ℝ) : N s = (M s x).transpose := S.gaugeMatrix_inv_eq_transpose (g s) x
    exact (continuous_id.matrix_transpose.comp_continuousOn hM).congr (fun s _ => hInv s)
  have hP : ContinuousOn (fun s => torusPartial i (M s) x) (Ioc 0 T) :=
    continuousOn_torusMatrix_time (f := fun s => torusPartial i (M s))
      (contDiffOn_torusPartial_Ioc (f := M) (m := 0) (hg.of_le (by simp)) i).continuousOn x
  have hW : ContinuousOn (fun s => torusPartial i (w s) x) (Ioc 0 T) :=
    continuousOn_torusMatrix_time (f := fun s => torusPartial i (w s))
      (contDiffOn_torusPartial_Ioc (f := w) (m := 0) (hw.of_le (by simp)) i).continuousOn x
  have hR : ContinuousOn R (Ioc 0 T) := hP.mul hN
  have hZ : ContinuousOn Z (Ioc 0 T) :=
    (hM.mul (S.ι.toContinuousLinearMap.continuous.comp_continuousOn hW)).mul hN
  have hSub : Icc t T ⊆ Ioc 0 T := fun _ hs => ⟨ht.1.trans_le hs.1, hs.2⟩
  have hZInt : IntervalIntegrable Z volume t T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.2]
    exact hZ.mono hSub
  have hFtc : (∫ s in t..T, Z s) = R T - R t := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2 (hR.mono hSub) ?_ hZInt
    intro s hs
    have hs' : s ∈ Ioo 0 T := ⟨ht.1.trans hs.1, hs.2⟩
    have hInterior : s ∈ interior (Ioc (0 : ℝ) T) := by simpa only [interior_Ioc] using hs'
    have hWs : Differentiable ℝ (w s ∘ torusProj) :=
      (contDiff_torus_slice hw ⟨hs'.1, hs'.2.le⟩).differentiable (by simp)
    exact S.hasDerivAt_torusPartial_matrixOf_mul_inv hInterior (hg.of_le (by simp))
      hWs (hTime s hs') x i
  have hRT : R T = 0 := by
    have hMT : M T = fun _ => (1 : GaugeMatrixSpace n) := funext fun y => by
      change S.matrixOf (g T y) = 1
      rw [hEnd, S.matrixOf_one]
    simp [R, hMT, torusPartial]
  have hZBound (s : ℝ) (hs : s ∈ Ioc t T) : ‖Z s‖ ≤ C * s ^ (-p - 1) := by
    let v := torusPartial i (w s) x
    have hMs : ‖M s x‖ ≤ n := S.norm_matrixOf_le_card (g s x)
    have hNs : ‖N s‖ ≤ n := S.norm_matrixOf_le_card (g s x)⁻¹
    have hv : ‖(S.ι v : GaugeMatrixSpace n)‖ ≤ ‖S.ι.toContinuousLinearMap‖ * ‖v‖ :=
      S.ι.toContinuousLinearMap.le_opNorm v
    calc
      ‖Z s‖ ≤ (‖M s x‖ * ‖(S.ι v : GaugeMatrixSpace n)‖) * ‖N s‖ :=
        (Matrix.linfty_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ ((n : ℝ) * (‖S.ι.toContinuousLinearMap‖ * ‖v‖)) * n :=
        mul_le_mul (mul_le_mul hMs hv (norm_nonneg _) (Nat.cast_nonneg _)) hNs
          (norm_nonneg _) (by positivity)
      _ = B * ‖v‖ := by dsimp [B]; ring
      _ ≤ C * s ^ (-p - 1) := by
        rw [show C * s ^ (-p - 1) = B * (K * s ^ (-p - 1)) from mul_assoc _ _ _]
        exact mul_le_mul_of_nonneg_left (hCoeff s (hSub (Ioc_subset_Icc_self hs)) x i) hB
  have hZero : (0 : ℝ) ∉ uIcc t T := by rw [uIcc_of_le ht.2]; exact fun hs => ht.1.not_ge hs.1
  have hRpow : -p - 1 ≠ -1 ∧ (0 : ℝ) ∉ uIcc t T := ⟨by linarith, hZero⟩
  have hPowInt : IntervalIntegrable (fun s : ℝ => C * s ^ (-p - 1)) volume t T :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inr hZero)).const_mul C
  have hRBound : ‖R t‖ ≤ (C / p) * t ^ (-p) := calc
    ‖R t‖ = ‖∫ s in t..T, Z s‖ := by rw [hFtc, hRT, zero_sub, norm_neg]
    _ ≤ ∫ s in t..T, C * s ^ (-p - 1) :=
      intervalIntegral.norm_integral_le_of_norm_le ht.2 (Eventually.of_forall hZBound) hPowInt
    _ = (C / p) * (t ^ (-p) - T ^ (-p)) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr hRpow), sub_add_cancel]
      ring
    _ ≤ (C / p) * t ^ (-p) := mul_le_mul_of_nonneg_left
      (sub_le_self _ (Real.rpow_nonneg (ht.1.le.trans ht.2) _)) (div_nonneg hC hp.le)
  change t ^ p * ‖R t‖ ≤ C / p
  calc
    t ^ p * ‖R t‖ ≤ t ^ p * ((C / p) * t ^ (-p)) :=
      mul_le_mul_of_nonneg_left hRBound (Real.rpow_nonneg ht.1.le _)
    _ = C / p := by
      rw [mul_left_comm, ← Real.rpow_add ht.1, add_neg_cancel, Real.rpow_zero, mul_one]

/-- The weighted covariant gradient and Hessian bound both the spatial right
logarithmic derivative of the terminal background gauge and its ordinary derivative. -/
theorem exists_weighted_spatial_bound_backgroundTerminalGauge {T κ K₁ K₂ : ℝ}
    (hT₁ : T ≤ 1) (hκ : 0 < κ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    {B u : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hGrad : ∀ t ∈ Ioc 0 T, ∀ x,
      t ^ ((1 + κ) / 2) * ‖covariantGradientOneForm S.bracket (B t) (u t) x‖ ≤ K₁)
    (hHess : ∀ t ∈ Ioc 0 T, ∀ x,
      t ^ (1 + κ / 2) * ‖covariantHessianOneForm S.bracket (B t) (u t) x‖ ≤ K₂)
    {g : ℝ → Torus2 → S.G}
    (hg : ContDiffOn ℝ ∞
      (fun z : ℝ × (Fin 2 → ℝ) => S.matrixOf (g z.1 (torusProj z.2))) (Ioc 0 T ×ˢ univ))
    (hEnd : ∀ x, g T x = 1)
    (hTime : ∀ t ∈ Ioc 0 T, ∀ x, GaugeMatrixDerivWithinAt (fun s => S.matrixOf (g s x))
      (S.matrixOf (g t x) * S.ι (backgroundCovDivergence S (B t) (u t) x)) (Ioc 0 T) t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 T, ∀ (x : Torus2) (i : Fin 2),
      t ^ (κ / 2) * ‖(torusPartial i (fun y => S.matrixOf (g t y)) x *
        S.matrixOf (g t x)⁻¹ : GaugeMatrixSpace n)‖ ≤ C ∧
      t ^ (κ / 2) * ‖torusPartial i (fun y => (S.matrixOf (g t y) : GaugeMatrixSpace n)) x‖ ≤
        C * (n : ℝ) := by
  have hBJ : Continuous (fun z : Icc (0 : ℝ) T × Torus2 => B z.1 z.2) := by
    apply (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
    exact hB.continuousOn.comp_continuous (continuous_subtype_val.prodMap continuous_id)
      (fun z => ⟨z.1.property, mem_univ z.2⟩)
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn hBJ.continuousOn
  let M := max R 0
  have hM : 0 ≤ M := le_max_right _ _
  let D := ‖S.bracket.toContinuousBilinearMap‖ * M
  have hD : 0 ≤ D := mul_nonneg (norm_nonneg _) hM
  let K := 2 * K₂ + D * (2 * K₁)
  have hK : 0 ≤ K := by positivity
  let w (t : ℝ) := backgroundCovDivergence S (B t) (u t)
  have hw := S.contDiffOn_backgroundCovDivergence_Ioc
    (hB.mono (prod_mono Ioc_subset_Icc_self Subset.rfl)) hu
  have hUnweight {t a b A : ℝ} (ht : 0 < t) (h : t ^ a * b ≤ A) :
      b ≤ A * t ^ (-a) := by
    rw [Real.rpow_neg ht.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos ht _)).mpr (by simpa only [mul_comm] using h)
  have hCoeff (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) (i : Fin 2) :
      ‖torusPartial i (w t) x‖ ≤ K * t ^ (-(κ / 2) - 1) := by
    have hBt : ContDiff ℝ 1 (B t ∘ torusProj) :=
      (contDiff_torus_slice hB (Ioc_subset_Icc_self ht)).of_le (by simp)
    have hut : ContDiff ℝ 2 (u t ∘ torusProj) :=
      (contDiff_torus_slice hu ht).of_le (by simp)
    have hBM : ‖B t x i‖ ≤ M :=
      (PiLp.norm_apply_le (B t x) i).trans
        ((hR (⟨t, Ioc_subset_Icc_self ht⟩, x) (mem_univ _)).trans (le_max_left _ _))
    have hBGrad : ‖S.bracket.toContinuousBilinearMap‖ * ‖B t x i‖ ≤ D :=
      mul_le_mul_of_nonneg_left hBM (norm_nonneg _)
    have hGrad' := hUnweight ht.1 (hGrad t ht x)
    have hHess' := hUnweight ht.1 (hHess t ht x)
    have hPow : t ^ (-((1 + κ) / 2)) ≤ t ^ (-(κ / 2) - 1) :=
      Real.rpow_le_rpow_of_exponent_ge ht.1 (ht.2.trans hT₁) (by linarith)
    rw [show -(1 + κ / 2) = -(κ / 2) - 1 by ring] at hHess'
    calc
      ‖torusPartial i (w t) x‖ ≤ 2 * ‖covariantHessianOneForm S.bracket (B t) (u t) x‖ +
          (‖S.bracket.toContinuousBilinearMap‖ * ‖B t x i‖) *
            (2 * ‖covariantGradientOneForm S.bracket (B t) (u t) x‖) :=
        S.norm_torusPartial_backgroundCovDivergence_le hBt hut i x
      _ ≤ 2 * (K₂ * t ^ (-(κ / 2) - 1)) + D * (2 * (K₁ * t ^ (-(κ / 2) - 1))) :=
        add_le_add (mul_le_mul_of_nonneg_left hHess' zero_le_two)
          (mul_le_mul hBGrad (mul_le_mul_of_nonneg_left
            (hGrad'.trans (mul_le_mul_of_nonneg_left hPow hK₁)) zero_le_two)
            (mul_nonneg zero_le_two (norm_nonneg _)) hD)
      _ = K * t ^ (-(κ / 2) - 1) := by dsimp [K]; ring
  have hTime' (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Torus2) :
      GaugeMatrixDerivAt (fun s => S.matrixOf (g s x))
        (S.matrixOf (g t x) * S.ι (w t x)) t :=
    (hTime t ⟨ht.1, ht.2.le⟩ x).hasDerivAt (Ioc_mem_nhds ht.1 ht.2)
  obtain ⟨C, hC, hBound⟩ := S.exists_weighted_norm_torusPartial_matrixOf_mul_inv_le
    (half_pos hκ) hK hg hw hEnd hTime' hCoeff
  refine ⟨C, hC, fun t ht x i => ⟨hBound t ht x i, ?_⟩⟩
  let P := torusPartial i (fun y => (S.matrixOf (g t y) : GaugeMatrixSpace n)) x
  let N := S.matrixOf (g t x)⁻¹
  let A := S.matrixOf (g t x)
  have hNA : N * A = 1 := by
    change S.matrixOf (g t x)⁻¹ * S.matrixOf (g t x) = 1
    rw [← S.matrixOf_mul, inv_mul_cancel, S.matrixOf_one]
  have hP : ‖P‖ ≤ ‖P * N‖ * (n : ℝ) := calc
    ‖P‖ = ‖(P * N) * A‖ := by rw [mul_assoc, hNA, mul_one]
    _ ≤ ‖P * N‖ * ‖A‖ := Matrix.linfty_opNorm_mul _ _
    _ ≤ ‖P * N‖ * (n : ℝ) := mul_le_mul_of_nonneg_left (S.norm_matrixOf_le_card _) (norm_nonneg _)
  change t ^ (κ / 2) * ‖P‖ ≤ C * (n : ℝ)
  calc
    t ^ (κ / 2) * ‖P‖ ≤ t ^ (κ / 2) * (‖P * N‖ * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hP (Real.rpow_nonneg ht.1.le _)
    _ = (t ^ (κ / 2) * ‖P * N‖) * (n : ℝ) := (mul_assoc _ _ _).symm
    _ ≤ C * (n : ℝ) := mul_le_mul_of_nonneg_right (hBound t ht x i) (Nat.cast_nonneg _)

end YangMillsGlobal.YMHSetting
