/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Gauge.MatrixRepresentation
public import YangMillsGlobal.Heat.CurvatureGradientLocalization
public import YangMillsGlobal.YMFlow.Gauge.ExpChart
public import YangMillsGlobal.YMFlow.RoughBackground
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.YMFlow.Gauge.JointRegularity
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.Order.ProjIcc

/-! # Terminal-value temporal gauge on closed time windows -/

public section

open Filter Function MeasureTheory Metric ODE Set
open scoped ContDiff Matrix.Norms.Operator NNReal Topology

namespace YangMillsGlobal.YMHSetting

private noncomputable local instance {n : ℕ} : TopologicalSpace (GaugeMatrixSpace n) :=
  let m : MetricSpace (GaugeMatrixSpace n) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

local notation "GaugeMatrixIntervalIntegrable" =>
  @IntervalIntegrable (GaugeMatrixSpace _)
    (@UniformSpace.toTopologicalSpace _
      Matrix.linftyOpNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace)
    (@NormedAddGroup.toENormedAddMonoid _
      (@NormedAddCommGroup.toNormedAddGroup _ Matrix.linftyOpNormedAddCommGroup))

local notation "GaugeMatrixDerivWithinAt" =>
  @HasDerivWithinAt ℝ _ (GaugeMatrixSpace _)
    Matrix.linftyOpNormedAddCommGroup.toAddCommGroup Matrix.linftyOpNormedSpace.toModule
    (@UniformSpace.toTopologicalSpace _
      Matrix.linftyOpNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace) _

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

/-- The exponential chart converts the right-multiplication equation into a Lie-algebra
equation wherever its right logarithmic differential is invertible. -/
theorem fderiv_gaugeExpMatrix_inverse_rightLog_apply (Z W : 𝔤)
    (hZ : (S.gaugeExpRightLogDifferential Z).IsInvertible) :
    fderiv ℝ S.gaugeExpMatrix Z
        ((S.gaugeExpRightLogDifferential Z).inverse (S.gaugeExpAdjoint Z W)) =
      S.gaugeExpMatrix Z * S.ι W := by
  let Y := (S.gaugeExpRightLogDifferential Z).inverse (S.gaugeExpAdjoint Z W)
  have hY : S.gaugeExpRightLogDifferential Z Y = S.gaugeExpAdjoint Z W :=
    (hZ.inverse_apply_eq.mp (show _ = Y from rfl)).symm
  have hOrth : (S.gaugeExpMatrix Z).transpose * S.gaugeExpMatrix Z = 1 := by
    rw [← S.coe_inv_gaugeExpElement, ← S.coe_gaugeExpElement]
    change S.matrixOf ((S.gaugeExpElement Z)⁻¹) * S.matrixOf (S.gaugeExpElement Z) = 1
    rw [← S.matrixOf_mul, inv_mul_cancel, S.matrixOf_one]
  calc
    fderiv ℝ S.gaugeExpMatrix Z Y =
        (fderiv ℝ S.gaugeExpMatrix Z Y * (S.gaugeExpMatrix Z).transpose) * S.gaugeExpMatrix Z :=
      by rw [mul_assoc, hOrth, mul_one]
    _ = S.ι (S.gaugeExpAdjoint Z W) * S.gaugeExpMatrix Z := by
      have h := S.iota_gaugeExpRightLogDifferential Z Y
      rw [hY] at h
      exact congrArg (fun A : GaugeMatrixSpace n => A * S.gaugeExpMatrix Z) h.symm
    _ = S.gaugeExpMatrix Z * S.ι W := by
      rw [S.gaugeExpAdjoint_eq, S.iota_matrixAdjointOperator, S.coe_gaugeExpElement,
        S.coe_inv_gaugeExpElement, mul_assoc (S.gaugeExpMatrix Z * S.ι W), hOrth, mul_one]

/-- The ambient matrix evolution for the terminal-value gauge equation. The equation
uses right multiplication by the Lie-algebra coefficient and holds within the closed slab. -/
theorem exists_smooth_terminalMatrixGauge {a T : ℝ} (haT : a < T)
    (w : ℝ → Torus2 → 𝔤)
    (hw : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => w z.1 (torusProj z.2))
      (Icc a T ×ˢ univ)) :
    ∃ g : ℝ → Torus2 → GaugeMatrixSpace n,
      ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => g z.1 (torusProj z.2))
        (Icc a T ×ˢ univ) ∧ (∀ x, g T x = 1) ∧
      ∀ t ∈ Icc a T, ∀ x, GaugeMatrixDerivWithinAt (fun s => g s x)
        (g t x * S.ι (w t x)) (Icc a T) t := by
  let δ := T - a
  have hδ : 0 < δ := sub_pos.mpr haT
  let rev (z : ℝ × (Fin 2 → ℝ)) := (T - z.1, z.2)
  have hRev : ContDiff ℝ ∞ rev := (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  have hBack : MapsTo (fun s : ℝ => T - s) (Icc 0 δ) (Icc a T) := by
    intro s hs
    exact ⟨by linarith [hs.2, show δ = T - a from rfl], sub_le_self T hs.1⟩
  have hForward : MapsTo (fun s : ℝ => T - s) (Icc a T) (Icc 0 δ) :=
    fun _ hs => ⟨sub_nonneg.mpr hs.2, sub_le_sub_left hs.1 T⟩
  have hBackLift : MapsTo rev (Icc 0 δ ×ˢ univ) (Icc a T ×ˢ univ) :=
    fun _ hz => ⟨hBack hz.1, hz.2⟩
  let rightMul : GaugeMatrixSpace n →L[ℝ] GaugeMatrixSpace n →L[ℝ] GaugeMatrixSpace n :=
    (LinearMap.mul ℝ (GaugeMatrixSpace n)).toContinuousBilinearMap.flip
  let A (s : ℝ) (x : Torus2) := -rightMul (S.ι (w (T - s) x))
  have hA : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => A z.1 (torusProj z.2))
      (Icc 0 δ ×ˢ univ) :=
    (rightMul.contDiff.comp_contDiffOn (S.ι.toContinuousLinearMap.contDiff.comp_contDiffOn
      (hw.comp hRev.contDiffOn hBackLift))).neg
  let g := TemporalGauge.torusLinearSolution hδ.le A hA.continuousOn (fun _ => 1)
  have hg := TemporalGauge.contDiffOn_torusLinearSolution hδ A hA (fun _ => 1) contDiff_const
  refine ⟨fun s x => g (T - s) x,
    hg.comp hRev.contDiffOn (fun _ hz => ⟨hForward hz.1, hz.2⟩), ?_, ?_⟩
  · intro x
    simpa only [sub_self, g] using
      TemporalGauge.torusLinearSolution_initial hδ.le A hA.continuousOn (fun _ => 1) x
  · intro t ht x
    have hg' : HasDerivWithinAt (fun s => g s x) (A (T - t) x (g (T - t) x))
        (Icc 0 δ) (T - t) :=
      TemporalGauge.hasDerivWithinAt_torusLinearSolution hδ.le A hA.continuousOn (fun _ => 1)
        x (T - t) (hForward ht)
    have htime : HasDerivWithinAt (fun s : ℝ => T - s) (-1) (Icc a T) t :=
      ((hasDerivAt_id t).const_sub T).hasDerivWithinAt
    have h := hg'.scomp t htime hForward
    have hCoeff : A (T - t) x (g (T - t) x) = -(g (T - t) x * S.ι (w t x)) := by
      simp only [A, neg_apply, sub_sub_cancel]
      rfl
    simpa only [Function.comp_def, hCoeff, neg_smul, one_smul, neg_neg] using h

private theorem eqOn_terminalMatrixGauge_Icc {a T : ℝ} {w : ℝ → 𝔤}
    (hw : ContinuousOn w (Icc a T)) {g h : ℝ → GaugeMatrixSpace n}
    (hg : ∀ t ∈ Icc a T,
      GaugeMatrixDerivWithinAt g (g t * S.ι (w t)) (Icc a T) t)
    (hh : ∀ t ∈ Icc a T,
      GaugeMatrixDerivWithinAt h (h t * S.ι (w t)) (Icc a T) t)
    (hEnd : g T = h T) :
    EqOn g h (Icc a T) := by
  let mul : GaugeMatrixSpace n →L[ℝ] GaugeMatrixSpace n →L[ℝ] GaugeMatrixSpace n :=
    (LinearMap.mul ℝ (GaugeMatrixSpace n)).toContinuousBilinearMap
  let A (s : ℝ) := mul.flip (S.ι (w s))
  have hA : ContinuousOn A (Icc a T) :=
    mul.flip.continuous.comp_continuousOn
      (S.ι.toContinuousLinearMap.continuous.comp_continuousOn hw)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let K : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  refine ODE_solution_unique_of_mem_Icc_left (v := fun s p => A s p)
    (s := fun _ => univ) (K := K) ?_ (HasDerivWithinAt.continuousOn hg) ?_
    (fun _ _ => mem_univ _) (HasDerivWithinAt.continuousOn hh) ?_
    (fun _ _ => mem_univ _) hEnd
  · intro s hs
    exact ((ContinuousLinearMap.opNorm_le_iff_lipschitzWith (f := A s)).mp
      ((hM s (Ioc_subset_Icc_self hs)).trans (le_max_left _ _))).lipschitzOnWith
  · intro s hs
    exact (hg s (Ioc_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem hs)
  · intro s hs
    exact (hh s (Ioc_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem hs)

private theorem exists_picard_mem_closedBall₀
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E → E} {tmin tmax : ℝ} {t₀ : Icc tmin tmax} {x₀ : E} {a L K : ℝ≥0}
    (hf : IsPicardLindelof f t₀ x₀ a 0 L K) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧ (∀ t ∈ Icc tmin tmax, α t ∈ closedBall x₀ a) ∧
      ∀ t ∈ Icc tmin tmax, HasDerivWithinAt α (f t (α t)) (Icc tmin tmax) t := by
  have hx : x₀ ∈ closedBall x₀ (0 : ℝ≥0) := mem_closedBall_self le_rfl
  obtain ⟨α, hα⟩ := FunSpace.exists_isFixedPt_next hf hx
  refine ⟨α.compProj, by rw [FunSpace.compProj_val, ← hα, FunSpace.next_apply₀],
    fun _ _ => α.compProj_mem_closedBall hf.mul_max_le, fun t ht => ?_⟩
  apply hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
    α.continuous_compProj.continuousOn (fun _ ht' ↦ α.compProj_mem_closedBall hf.mul_max_le)
    x₀ ht |>.congr_of_mem _ ht
  intro t' ht'
  nth_rw 1 [← hα]
  rw [FunSpace.compProj_of_mem ht', FunSpace.next_apply]

private theorem exists_chart_coefficient_bounds {a T : ℝ}
    {w : ℝ → 𝔤} (hw : ContinuousOn w (Icc a T)) :
    ∃ r L K : ℝ≥0, 0 < r ∧
      (∀ Z ∈ closedBall (0 : 𝔤) r, (S.gaugeExpRightLogDifferential Z).IsInvertible) ∧
      (∀ t ∈ Icc a T, ∀ Z ∈ closedBall (0 : 𝔤) r,
        ‖(S.gaugeExpRightLogDifferential Z).inverse (S.gaugeExpAdjoint Z (w t))‖ ≤ L) ∧
      (∀ t ∈ Icc a T, LipschitzOnWith K
        (fun Z => (S.gaugeExpRightLogDifferential Z).inverse (S.gaugeExpAdjoint Z (w t)))
        (closedBall (0 : 𝔤) r)) ∧
      (∀ Z ∈ closedBall (0 : 𝔤) r, ContinuousOn
        (fun t => (S.gaugeExpRightLogDifferential Z).inverse (S.gaugeExpAdjoint Z (w t)))
        (Icc a T)) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    S.eventually_isInvertible_gaugeExpRightLogDifferential
  let r : ℝ≥0 := ⟨ε / 2, (half_pos hε).le⟩
  have hrpos : 0 < r := NNReal.coe_pos.mp (half_pos hε)
  have hsub : closedBall (0 : 𝔤) r ⊆ ball 0 ε := closedBall_subset_ball (half_lt_self hε)
  have hinv : closedBall (0 : 𝔤) r ⊆
      {Z | (S.gaugeExpRightLogDifferential Z).IsInvertible} := hsub.trans hball
  let B : 𝔤 → 𝔤 →L[ℝ] 𝔤 := fun Z =>
    (S.gaugeExpRightLogDifferential Z).inverse.comp (S.gaugeExpAdjoint Z)
  have hB : ContDiffOn ℝ (⊤ : ℕ∞) B (closedBall (0 : 𝔤) r) :=
    (S.contDiffOn_gaugeExpRightLogDifferential_inverse.mono hinv).clm_comp
      S.contDiff_gaugeExpAdjoint.contDiffOn
  obtain ⟨K, hK⟩ := hB.exists_lipschitzOnWith (by simp) (convex_closedBall _ _)
    (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : 𝔤) r).exists_bound_of_continuousOn
    hB.continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  let Cn : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  let Mn : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  have hCn : ∀ Z ∈ closedBall (0 : 𝔤) r, ‖B Z‖ ≤ Cn := fun Z hZ => (hC Z hZ).trans (le_max_left _ _)
  have hMn : ∀ t ∈ Icc a T, ‖w t‖ ≤ Mn := fun t ht => (hM t ht).trans (le_max_left _ _)
  refine ⟨r, Cn * Mn, K * Mn, hrpos, fun Z hZ => hinv hZ, fun t ht Z hZ => ?_,
    fun t ht => ?_, fun Z _ => ?_⟩
  · change ‖B Z (w t)‖ ≤ ((Cn * Mn : ℝ≥0) : ℝ)
    rw [NNReal.coe_mul]
    exact ((B Z).le_opNorm _).trans
      (mul_le_mul (hCn Z hZ) (hMn t ht) (norm_nonneg _) Cn.2)
  · refine LipschitzOnWith.of_dist_le_mul fun Z hZ Z' hZ' => ?_
    calc dist (B Z (w t)) (B Z' (w t)) = ‖(B Z - B Z') (w t)‖ := by
          rw [dist_eq_norm, sub_apply]
      _ ≤ ‖B Z - B Z'‖ * ‖w t‖ := (B Z - B Z').le_opNorm _
      _ ≤ (K * dist Z Z') * Mn := by
          rw [← dist_eq_norm]
          exact mul_le_mul (hK.dist_le_mul Z hZ Z' hZ') (hMn t ht) (norm_nonneg _)
            (by positivity)
      _ = ((K * Mn : ℝ≥0) : ℝ) * dist Z Z' := by rw [NNReal.coe_mul, mul_right_comm]
  · exact (B Z).continuous.comp_continuousOn hw

private theorem exists_short_expGauge_coordinates {a T : ℝ} {w : ℝ → 𝔤}
    (hw : ContinuousOn w (Icc a T)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {l r s : ℝ}, a ≤ l → r ≤ T → s ∈ Icc l r → r - l ≤ δ →
      ∃ α : ℝ → 𝔤, α s = 0 ∧ ∀ t ∈ Icc l r,
        (S.gaugeExpRightLogDifferential (α t)).IsInvertible ∧
        HasDerivWithinAt α
          ((S.gaugeExpRightLogDifferential (α t)).inverse (S.gaugeExpAdjoint (α t) (w t)))
          (Icc l r) t := by
  obtain ⟨ρ, L, K, hρ, hInv, hNorm, hLip, hCont⟩ := exists_chart_coefficient_bounds S hw
  let δ : ℝ := (ρ : ℝ) / ((L : ℝ) + 1)
  have hL : 0 < (L : ℝ) + 1 := by positivity
  have hδ : 0 < δ := div_pos (NNReal.coe_pos.mpr hρ) hL
  have hprod : ((L : ℝ) + 1) * δ = (ρ : ℝ) := by
    dsimp [δ]
    field_simp [hL.ne']
  refine ⟨δ, hδ, ?_⟩
  intro l r s hal hrT hs hWidth
  let f (t : ℝ) (z : 𝔤) :=
    (S.gaugeExpRightLogDifferential z).inverse (S.gaugeExpAdjoint z (w t))
  have hSub : Icc l r ⊆ Icc a T := Icc_subset_Icc hal hrT
  have hPicard : IsPicardLindelof f (⟨s, hs⟩ : Icc l r) 0 ρ 0 L K := by
    refine ⟨fun t ht => hLip t (hSub ht), fun z hz => (hCont z hz).mono hSub,
      fun t ht => hNorm t (hSub ht), ?_⟩
    simp only [NNReal.coe_zero, sub_zero]
    have hMax : max (r - s) (s - l) ≤ δ :=
      max_le (le_trans (sub_le_sub_left hs.1 r) hWidth)
        (le_trans (sub_le_sub_right hs.2 l) hWidth)
    exact (mul_le_mul_of_nonneg_left hMax L.2).trans
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq hprod)
  obtain ⟨α, hα, hBall, hDeriv⟩ := exists_picard_mem_closedBall₀ hPicard
  exact ⟨α, hα, fun t ht => ⟨hInv _ (hBall t ht), hDeriv t ht⟩⟩

/-- The terminal-value matrix evolution takes its values in the gauge group. Its matrix
representative is jointly smooth and satisfies the gauge equation within the closed slab. -/
theorem exists_smooth_terminalGauge {a T : ℝ} (haT : a < T)
    (w : ℝ → Torus2 → 𝔤)
    (hw : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => w z.1 (torusProj z.2))
      (Icc a T ×ˢ univ)) :
    ∃ g : ℝ → Torus2 → S.G,
      ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => S.matrixOf (g z.1 (torusProj z.2)))
        (Icc a T ×ˢ univ) ∧ (∀ x, g T x = 1) ∧
      ∀ t ∈ Icc a T, ∀ x, GaugeMatrixDerivWithinAt (fun s => S.matrixOf (g s x))
        (S.matrixOf (g t x) * S.ι (w t x)) (Icc a T) t := by
  obtain ⟨g, hg, hEnd, hDeriv⟩ := S.exists_smooth_terminalMatrixGauge haT w hw
  have hGroup (x : Torus2) (t : ℝ) (ht : t ∈ Icc a T) : g t x ∈ range S.matrixOf := by
    have hwx : ContinuousOn (fun s => w s x) (Icc a T) := by
      obtain ⟨y, rfl⟩ := torusProj_surjective x
      exact hw.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hs => ⟨hs, mem_univ y⟩)
    obtain ⟨δ, hδ, hChart⟩ := S.exists_short_expGauge_coordinates hwx
    let mul : GaugeMatrixSpace n →L[ℝ] GaugeMatrixSpace n →L[ℝ] GaugeMatrixSpace n :=
      (LinearMap.mul ℝ (GaugeMatrixSpace n)).toContinuousBilinearMap
    have step (l r : ℝ) (hal : a ≤ l) (hrT : r ≤ T) (hlr : l ≤ r) (hWidth : r - l ≤ δ)
        (hmem : g r x ∈ range S.matrixOf) : g l x ∈ range S.matrixOf := by
      obtain ⟨k₀, hk₀⟩ := hmem
      obtain ⟨α, hα₀, hα⟩ := hChart hal hrT (right_mem_Icc.mpr hlr) hWidth
      let k (s : ℝ) := k₀ * S.gaugeExpElement (α s)
      let F (s : ℝ) := S.matrixOf (k s)
      have hF (s : ℝ) : F s = S.matrixOf k₀ * S.gaugeExpMatrix (α s) := by
        simp only [F, k, S.matrixOf_mul]
        exact congrArg (fun A => S.matrixOf k₀ * A) (S.coe_gaugeExpElement (α s))
      have hFDeriv (s : ℝ) (hs : s ∈ Icc l r) :
          GaugeMatrixDerivWithinAt F (F s * S.ι (w s x)) (Icc l r) s := by
        obtain ⟨hInv, hαs⟩ := hα s hs
        have hExpAt := (S.contDiff_gaugeExpMatrix.differentiable (by simp) (α s)).hasFDerivAt
        have hExp : GaugeMatrixDerivWithinAt (S.gaugeExpMatrix ∘ α)
            (S.gaugeExpMatrix (α s) * S.ι (w s x)) (Icc l r) s := by
          convert hExpAt.comp_hasDerivWithinAt s hαs using 1
          exact (S.fderiv_gaugeExpMatrix_inverse_rightLog_apply (α s) (w s x) hInv).symm
        have hMul := (mul (S.matrixOf k₀)).hasFDerivAt.comp_hasDerivWithinAt s hExp
        have h := hMul.congr_of_mem (fun q _ => hF q) hs
        convert h using 1
        change F s * S.ι (w s x) = S.matrixOf k₀ * (S.gaugeExpMatrix (α s) * S.ι (w s x))
        rw [hF, mul_assoc]
      have hgDeriv (s : ℝ) (hs : s ∈ Icc l r) :
          GaugeMatrixDerivWithinAt (fun q => g q x) (g s x * S.ι (w s x)) (Icc l r) s :=
        (hDeriv s ⟨hal.trans hs.1, hs.2.trans hrT⟩ x).mono (Icc_subset_Icc hal hrT)
      have hEq : EqOn F (fun q => g q x) (Icc l r) := by
        refine S.eqOn_terminalMatrixGauge_Icc (hwx.mono (Icc_subset_Icc hal hrT))
          hFDeriv hgDeriv ?_
        simp only [F, k, hα₀, S.gaugeExpElement_zero, mul_one, hk₀]
      exact ⟨k l, hEq (left_mem_Icc.mpr hlr)⟩
    let r (j : ℕ) := max t (T - (j : ℝ) * δ)
    have hr (j : ℕ) : r j ∈ Icc a T :=
      ⟨ht.1.trans (le_max_left _ _),
        max_le ht.2 (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hδ.le))⟩
    have hIter (j : ℕ) : g (r j) x ∈ range S.matrixOf := by
      induction j with
      | zero =>
        have hzero : r 0 = T := by simp [r, max_eq_right ht.2]
        exact ⟨1, by rw [hzero, hEnd, S.matrixOf_one]⟩
      | succ j hj =>
        have hMono : r (j + 1) ≤ r j := by
          apply max_le_max_left
          rw [Nat.cast_succ, add_mul, one_mul]
          linarith
        have hWidth : r j ≤ r (j + 1) + δ := by
          apply max_le
          · exact (le_max_left _ _).trans (le_add_of_nonneg_right hδ.le)
          · have h : T - ((j : ℝ) * δ + δ) ≤ r (j + 1) := by
              change T - ((j : ℝ) * δ + δ) ≤ max t (T - (↑(j + 1) : ℝ) * δ)
              rw [Nat.cast_succ, add_mul, one_mul]
              exact le_max_right _ _
            linarith
        exact step (r (j + 1)) (r j) (hr _).1 (hr _).2 hMono (by linarith) hj
    obtain ⟨j, hj⟩ := exists_nat_gt ((T - t) / δ)
    have hj' : T - (j : ℝ) * δ ≤ t := by linarith [(div_lt_iff₀ hδ).mp hj]
    simpa only [r, max_eq_left hj'] using hIter j
  let G (t : ℝ) (x : Torus2) : S.G :=
    if ht : t ∈ Icc a T then (hGroup x t ht).choose else 1
  have hG (t : ℝ) (ht : t ∈ Icc a T) (x : Torus2) : S.matrixOf (G t x) = g t x := by
    simp only [G, dite_eq_left ht]
    exact (hGroup x t ht).choose_spec
  refine ⟨G, hg.congr (fun z hz => hG z.1 hz.1 (torusProj z.2)), ?_, ?_⟩
  · intro x
    apply S.matrixOf_injective
    rw [hG T (right_mem_Icc.mpr haT.le), hEnd, S.matrixOf_one]
  · intro t ht x
    rw [hG t ht x]
    exact (hDeriv t ht x).congr_of_mem (fun s hs => hG s hs x) ht

private theorem eqOn_terminalGauge_of_Icc_subset {a T : ℝ} {s₁ s₂ : Set ℝ}
    {w : ℝ → 𝔤} (hw : ContinuousOn w (Icc a T)) {g h : ℝ → S.G}
    (hs₁ : Icc a T ⊆ s₁) (hs₂ : Icc a T ⊆ s₂)
    (hg : ∀ t ∈ s₁, GaugeMatrixDerivWithinAt (S.matrixOf ∘ g)
      (S.matrixOf (g t) * S.ι (w t)) s₁ t)
    (hh : ∀ t ∈ s₂, GaugeMatrixDerivWithinAt (S.matrixOf ∘ h)
      (S.matrixOf (h t) * S.ι (w t)) s₂ t)
    (hEnd : g T = h T) : EqOn g h (Icc a T) := by
  have hEq := S.eqOn_terminalMatrixGauge_Icc hw
    (fun t ht => (hg t (hs₁ ht)).mono hs₁) (fun t ht => (hh t (hs₂ ht)).mono hs₂)
    (congrArg S.matrixOf hEnd)
  exact fun t ht => S.matrixOf_injective (hEq ht)

/-- Two solutions of the terminal gauge equation agree at every positive time. -/
theorem eqOn_terminalGauge_Ioc {T : ℝ} {w : ℝ → 𝔤}
    (hw : ContinuousOn w (Ioc 0 T)) {g h : ℝ → S.G}
    (hg : ∀ t ∈ Ioc 0 T, GaugeMatrixDerivWithinAt (S.matrixOf ∘ g)
      (S.matrixOf (g t) * S.ι (w t)) (Ioc 0 T) t)
    (hh : ∀ t ∈ Ioc 0 T, GaugeMatrixDerivWithinAt (S.matrixOf ∘ h)
      (S.matrixOf (h t) * S.ι (w t)) (Ioc 0 T) t)
    (hEnd : g T = h T) : EqOn g h (Ioc 0 T) := by
  intro t ht
  have hSub : Icc t T ⊆ Ioc 0 T := fun _ hs => ⟨ht.1.trans_le hs.1, hs.2⟩
  exact S.eqOn_terminalGauge_of_Icc_subset (hw.mono hSub) hSub hSub hg hh hEnd
    (left_mem_Icc.mpr ht.2)

/-- A smooth Lie-algebra coefficient on the positive time slab has a group-valued
terminal evolution on the whole slab. The derivative at the terminal slice is within the slab. -/
theorem exists_smooth_terminalGauge_Ioc {T : ℝ} (hT : 0 < T)
    (w : ℝ → Torus2 → 𝔤)
    (hw : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => w z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) :
    ∃ g : ℝ → Torus2 → S.G,
      ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => S.matrixOf (g z.1 (torusProj z.2)))
        (Ioc 0 T ×ˢ univ) ∧ (∀ x, g T x = 1) ∧
      ∀ t ∈ Ioc 0 T, ∀ x, GaugeMatrixDerivWithinAt (fun s => S.matrixOf (g s x))
        (S.matrixOf (g t x) * S.ι (w t x)) (Ioc 0 T) t := by
  have hwx (x : Torus2) : ContinuousOn (fun t => w t x) (Ioc 0 T) := by
    obtain ⟨y, rfl⟩ := torusProj_surjective x
    exact hw.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ⟨ht, mem_univ y⟩)
  have hSub (a : Ioo 0 T) : Icc (a : ℝ) T ⊆ Ioc 0 T :=
    fun _ ht => ⟨a.2.1.trans_le ht.1, ht.2⟩
  have hWindows (a : Ioo 0 T) := S.exists_smooth_terminalGauge a.2.2 w
    (hw.mono (fun _ hz => ⟨hSub a hz.1, hz.2⟩))
  choose G hSmooth hEnd hDeriv using hWindows
  have hAgree (a b : Ioo 0 T) {t : ℝ} (ha : (a : ℝ) ≤ t) (hb : (b : ℝ) ≤ t)
      (ht : t ≤ T) (x : Torus2) : G a t x = G b t x := by
    let c := max (a : ℝ) (b : ℝ)
    have hca : Icc c T ⊆ Icc (a : ℝ) T := Icc_subset_Icc (le_max_left _ _) le_rfl
    have hcb : Icc c T ⊆ Icc (b : ℝ) T := Icc_subset_Icc (le_max_right _ _) le_rfl
    exact S.eqOn_terminalGauge_of_Icc_subset ((hwx x).mono (hca.trans (hSub a))) hca hcb
      (fun s hs => hDeriv a s hs x) (fun s hs => hDeriv b s hs x)
      ((hEnd a x).trans (hEnd b x).symm) ⟨max_le ha hb, ht⟩
  let start (t : ℝ) (ht : t ∈ Ioc 0 T) : Ioo 0 T :=
    ⟨t / 2, half_pos ht.1, (half_lt_self ht.1).trans_le ht.2⟩
  let g (t : ℝ) (x : Torus2) : S.G :=
    if ht : t ∈ Ioc 0 T then G (start t ht) t x else 1
  have hRestrict (a : Ioo 0 T) {t : ℝ} (ht : t ∈ Icc (a : ℝ) T) (x : Torus2) :
      g t x = G a t x := by
    have h := hSub a ht
    simp only [g, dite_eq_left h]
    exact hAgree (start t h) a (half_le_self h.1.le) ht.1 ht.2 x
  refine ⟨g, ?_, ?_, ?_⟩
  · apply contDiffOn_of_locally_contDiffOn
    rintro ⟨t, y⟩ ⟨ht, -⟩
    let a := start t ht
    refine ⟨Ioi (a : ℝ) ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨half_lt_self ht.1, mem_univ _⟩,
      ((hSmooth a).mono ?_).congr ?_⟩
    · exact fun _ hz => ⟨⟨hz.2.1.le, hz.1.1.2⟩, mem_univ _⟩
    · exact fun z hz => congrArg S.matrixOf
        (hRestrict a ⟨hz.2.1.le, hz.1.1.2⟩ (torusProj z.2))
  · intro x
    let a := start T (right_mem_Ioc.mpr hT)
    exact (hRestrict a (right_mem_Icc.mpr a.2.2.le) x).trans (hEnd a x)
  · intro t ht x
    let a := start t ht
    have hat : (a : ℝ) < t := half_lt_self ht.1
    have ht' : t ∈ Icc (a : ℝ) T := ⟨hat.le, ht.2⟩
    have hLocal : Icc (a : ℝ) T ∈ 𝓝[Ioc 0 T] t :=
      mem_of_superset
        (inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hat)) self_mem_nhdsWithin)
        (fun _ hs => ⟨hs.1.le, hs.2.2⟩)
    rw [hRestrict a ht' x]
    exact ((hDeriv a t ht' x).congr_of_mem
      (fun s hs => congrArg S.matrixOf (hRestrict a hs x)) ht').mono_of_mem_nhdsWithin hLocal

/-- The coefficient of the terminal gauge equation is smooth wherever the background
and perturbation are jointly smooth at positive times. -/
theorem contDiffOn_backgroundCovDivergence_Ioc {T : ℝ} {B u : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) =>
      backgroundCovDivergence S (B z.1) (u z.1) (torusProj z.2)) (Ioc 0 T ×ˢ univ) := by
  apply contDiffOn_of_locally_contDiffOn
  rintro ⟨t, y⟩ ⟨ht, -⟩
  have haT : t / 2 < T := (half_lt_self ht.1).trans_le ht.2
  have hSub : Icc (t / 2) T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
    fun _ hz => ⟨⟨(half_pos ht.1).trans_le hz.1.1, hz.1.2⟩, hz.2⟩
  have hDiv : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) =>
      backgroundCovDivergence S (B z.1) (u z.1) (torusProj z.2)) (Icc (t / 2) T ×ˢ univ) := by
    unfold backgroundCovDivergence
    apply ContDiffOn.sum (s := Finset.univ)
    intro j _
    have hUj : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2) j)
        (Ioc 0 T ×ˢ univ) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn hu
    exact Proofs.contDiffOn_covD_torusLift S.bracket haT (m := (⊤ : ℕ∞))
      (u := fun s x => u s x j) (hB.mono hSub) (by simpa using hUj.mono hSub) j
  refine ⟨Ioi (t / 2) ×ˢ univ, isOpen_Ioi.prod isOpen_univ,
    ⟨half_lt_self ht.1, mem_univ _⟩, hDiv.mono ?_⟩
  exact fun _ hz => ⟨⟨hz.2.1.le, hz.1.1.2⟩, mem_univ _⟩

/-- The background DeTurck gauge equation on all positive times, with the identity
at the terminal time. The right matrix equation uses the background covariant divergence. -/
theorem exists_smooth_backgroundTerminalGauge_Ioc {T : ℝ} (hT : 0 < T)
    {B u : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) :
    ∃ g : ℝ → Torus2 → S.G,
      ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => S.matrixOf (g z.1 (torusProj z.2)))
        (Ioc 0 T ×ˢ univ) ∧ (∀ x, g T x = 1) ∧
      ∀ t ∈ Ioc 0 T, ∀ x, GaugeMatrixDerivWithinAt (fun s => S.matrixOf (g s x))
        (S.matrixOf (g t x) * S.ι (backgroundCovDivergence S (B t) (u t) x)) (Ioc 0 T) t :=
  S.exists_smooth_terminalGauge_Ioc hT _ (S.contDiffOn_backgroundCovDivergence_Ioc hB hu)

/-- In two dimensions the background covariant divergence is the sum of two
diagonal entries of the covariant gradient. -/
theorem norm_backgroundCovDivergence_le (B u : Torus2 → OneFormVal 𝔤) (x : Torus2) :
    ‖backgroundCovDivergence S B u x‖ ≤ 2 * ‖covariantGradientOneForm S.bracket B u x‖ := by
  let D := covariantGradientOneForm S.bracket B u x
  change ‖∑ j : Fin 2, D j j‖ ≤ 2 * ‖D‖
  calc
    ‖∑ j : Fin 2, D j j‖ ≤ ∑ j : Fin 2, ‖D j j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 2, ‖D‖ :=
      Finset.sum_le_sum fun j _ => (PiLp.norm_apply_le (D j) j).trans (PiLp.norm_apply_le D j)
    _ = 2 * ‖D‖ := by simp [two_mul]

/-- Orthogonality bounds the row-sum norm of a gauge matrix by the matrix dimension. -/
theorem norm_matrixOf_le_card (k : S.G) : ‖(S.matrixOf k : GaugeMatrixSpace n)‖ ≤ n := by
  have hEntry (i j : Fin n) : ‖S.matrixOf k i j‖₊ ≤ 1 := by
    exact_mod_cast entry_norm_bound_of_unitary (S.matrixOf_mem_unitary k) i j
  have hRow : (Finset.univ.sup fun i : Fin n => ∑ j : Fin n, ‖S.matrixOf k i j‖₊) ≤
      (n : ℝ≥0) := by
    apply Finset.sup_le
    intro i _
    exact (Finset.sum_le_sum fun j _ => hEntry i j).trans_eq (by simp)
  rw [Matrix.linfty_opNorm_def]
  exact_mod_cast hRow

private theorem exists_norm_matrixOf_mul_iota_le :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (k : S.G) (Z : 𝔤),
      ‖(S.matrixOf k * S.ι Z : GaugeMatrixSpace n)‖ ≤ M * ‖Z‖ := by
  let L := ‖S.ι.toContinuousLinearMap‖
  refine ⟨(n : ℝ) * L, mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _), fun k Z => ?_⟩
  calc
    ‖(S.matrixOf k * S.ι Z : GaugeMatrixSpace n)‖ ≤ ‖(S.matrixOf k : GaugeMatrixSpace n)‖ *
        ‖(S.ι Z : GaugeMatrixSpace n)‖ := Matrix.linfty_opNorm_mul _ _
    _ ≤ (n : ℝ) * (L * ‖Z‖) := mul_le_mul (S.norm_matrixOf_le_card k)
      (S.ι.toContinuousLinearMap.le_opNorm Z) (norm_nonneg _) (Nat.cast_nonneg _)
    _ = ((n : ℝ) * L) * ‖Z‖ := (mul_assoc _ _ _).symm

private theorem norm_matrixOf_sub_le_of_gaugeDeriv_bound {T p K M : ℝ}
    (hp : p < 1) (hM : 0 ≤ M)
    (hMul : ∀ (k : S.G) (Z : 𝔤),
      ‖(S.matrixOf k * S.ι Z : GaugeMatrixSpace n)‖ ≤ M * ‖Z‖)
    {w : ℝ → Torus2 → 𝔤} (hw : ∀ x, ContinuousOn (fun r => w r x) (Ioc 0 T))
    {g : ℝ → Torus2 → S.G}
    (hg : ∀ r ∈ Ioc 0 T, ∀ x, GaugeMatrixDerivWithinAt (fun s => S.matrixOf (g s x))
      (S.matrixOf (g r x) * S.ι (w r x)) (Ioc 0 T) r)
    (hW : ∀ r ∈ Ioc 0 T, ∀ x, ‖w r x‖ ≤ K * r ^ (-p))
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ T) (x : Torus2) :
    ‖(S.matrixOf (g t x) : GaugeMatrixSpace n) - S.matrixOf (g s x)‖ ≤
      (M * K / (1 - p)) * (t ^ (1 - p) - s ^ (1 - p)) := by
  let C := M * K
  let f (r : ℝ) : GaugeMatrixSpace n := S.matrixOf (g r x)
  let v (r : ℝ) : GaugeMatrixSpace n := f r * S.ι (w r x)
  have hSub : Icc s t ⊆ Ioc 0 T := fun _ hr => ⟨hs.trans_le hr.1, hr.2.trans ht⟩
  have hf : ContinuousOn f (Ioc 0 T) :=
    HasDerivWithinAt.continuousOn fun r hr => hg r hr x
  have hv : ContinuousOn v (Ioc 0 T) :=
    hf.mul (S.ι.toContinuousLinearMap.continuous.comp_continuousOn (hw x))
  have hInt : IntervalIntegrable v volume s t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hst]
    exact hv.mono hSub
  have hFtc : (∫ r in s..t, v r) = f t - f s := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst (hf.mono hSub) ?_ hInt
    intro r hr
    exact (hg r (hSub (Ioo_subset_Icc_self hr)) x).hasDerivAt
      (Ioc_mem_nhds (hs.trans hr.1) (hr.2.trans_le ht))
  have hBound (r : ℝ) (hr : r ∈ Ioc s t) : ‖v r‖ ≤ C * r ^ (-p) := by
    have hr' := hSub (Ioc_subset_Icc_self hr)
    rw [show C * r ^ (-p) = M * (K * r ^ (-p)) from mul_assoc _ _ _]
    exact (hMul (g r x) (w r x)).trans (mul_le_mul_of_nonneg_left (hW r hr' x) hM)
  have hExp : -1 < -p := neg_lt_neg hp
  change ‖f t - f s‖ ≤ _
  rw [← hFtc]
  refine (intervalIntegral.norm_integral_le_of_norm_le hst (Eventually.of_forall hBound)
    ((intervalIntegral.intervalIntegrable_rpow' hExp).const_mul C)).trans_eq ?_
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hExp), neg_add_eq_sub]
  dsimp [C]
  ring

/-- Integrating the right matrix equation bounds the variation of the gauge
uniformly in space when its coefficient has an integrable power bound. -/
theorem exists_norm_matrixOf_sub_le_of_gaugeDeriv {T p K : ℝ} (hp : p < 1) (hK : 0 ≤ K)
    {w : ℝ → Torus2 → 𝔤} (hw : ∀ x, ContinuousOn (fun r => w r x) (Ioc 0 T))
    {g : ℝ → Torus2 → S.G}
    (hg : ∀ r ∈ Ioc 0 T, ∀ x, GaugeMatrixDerivWithinAt (fun s => S.matrixOf (g s x))
      (S.matrixOf (g r x) * S.ι (w r x)) (Ioc 0 T) r)
    (hW : ∀ r ∈ Ioc 0 T, ∀ x, ‖w r x‖ ≤ K * r ^ (-p)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s t : ℝ}, 0 < s → s ≤ t → t ≤ T → ∀ x : Torus2,
      ‖(S.matrixOf (g t x) : GaugeMatrixSpace n) - S.matrixOf (g s x)‖ ≤
        C * (t ^ (1 - p) - s ^ (1 - p)) := by
  obtain ⟨M, hM, hMul⟩ := S.exists_norm_matrixOf_mul_iota_le
  exact ⟨M * K / (1 - p), div_nonneg (mul_nonneg hM hK) (sub_nonneg.mpr hp.le),
    S.norm_matrixOf_sub_le_of_gaugeDeriv_bound hp hM hMul hw hg hW⟩

/-- If the weighted coefficient vanishes uniformly at zero, the gauge increment
is little o of the integrated time power, uniformly in space. -/
theorem eventually_norm_matrixOf_sub_zero_le_of_vanishing_coefficient {T p : ℝ}
    (hT : 0 < T) (hp : p < 1)
    {w : ℝ → Torus2 → 𝔤} (hw : ∀ x, ContinuousOn (fun r => w r x) (Ioc 0 T))
    {g : ℝ → Torus2 → S.G}
    (hCont : ContinuousOn (fun z : ℝ × Torus2 => S.matrixOf (g z.1 z.2)) (Icc 0 T ×ˢ univ))
    (hg : ∀ r ∈ Ioc 0 T, ∀ x, GaugeMatrixDerivWithinAt (fun s => S.matrixOf (g s x))
      (S.matrixOf (g r x) * S.ι (w r x)) (Ioc 0 T) r)
    (hW : ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, ‖w t x‖ ≤ ε * t ^ (-p)) :
    ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x,
      ‖(S.matrixOf (g t x) : GaugeMatrixSpace n) - S.matrixOf (g 0 x)‖ ≤ ε * t ^ (1 - p) := by
  intro ε hε
  obtain ⟨M, hM, hMul⟩ := S.exists_norm_matrixOf_mul_iota_le
  let η := ε * (1 - p) / (M + 1)
  have hp' : 0 < 1 - p := sub_pos.mpr hp
  have hM' : 0 < M + 1 := by linarith
  have hη : 0 < η := div_pos (mul_pos hε hp') hM'
  obtain ⟨b, hb, hSmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hW η hη)
  have hNear : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 (min (b / 2) T) :=
    Ioc_mem_nhdsGT (lt_min (half_pos hb) hT)
  have hConst : M * η / (1 - p) ≤ ε := by
    rw [div_le_iff₀ hp']
    calc
      M * η = (M / (M + 1)) * (ε * (1 - p)) := by dsimp [η]; ring
      _ ≤ 1 * (ε * (1 - p)) := mul_le_mul_of_nonneg_right
        ((div_le_one hM').mpr (by linarith)) (mul_nonneg hε.le hp'.le)
      _ = ε * (1 - p) := one_mul _
  filter_upwards [hNear] with t ht
  intro x
  have htT : t ≤ T := ht.2.trans (min_le_right _ _)
  have hSub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right htT
  have hg' (r : ℝ) (hr : r ∈ Ioc 0 t) (y : Torus2) :
      GaugeMatrixDerivWithinAt (fun s => S.matrixOf (g s y))
        (S.matrixOf (g r y) * S.ι (w r y)) (Ioc 0 t) r := (hg r (hSub hr) y).mono hSub
  have hW' (r : ℝ) (hr : r ∈ Ioc 0 t) (y : Torus2) : ‖w r y‖ ≤ η * r ^ (-p) :=
    hSmall (show r ∈ Ioo 0 b from
      ⟨hr.1, hr.2.trans_lt ((ht.2.trans (min_le_left _ _)).trans_lt (half_lt_self hb))⟩) y
  have hSlice : ContinuousOn (fun r => S.matrixOf (g r x)) (Icc 0 T) :=
    hCont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hs => ⟨hs, mem_univ x⟩)
  have hLim : Tendsto (fun r => S.matrixOf (g r x)) (𝓝[>] (0 : ℝ)) (𝓝 (S.matrixOf (g 0 x))) := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT hT]
    exact (hSlice 0 ⟨le_rfl, hT.le⟩).mono Ioc_subset_Icc_self
  apply le_of_tendsto (tendsto_const_nhds.sub hLim).norm
  filter_upwards [Ioc_mem_nhdsGT ht.1] with s hs
  have hDiff := S.norm_matrixOf_sub_le_of_gaugeDeriv_bound hp hM hMul
    (fun y => (hw y).mono hSub) hg' hW' hs.1 hs.2 le_rfl x
  exact hDiff.trans ((mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg hs.1.le _))
    (div_nonneg (mul_nonneg hM hη.le) hp'.le)).trans
      (mul_le_mul_of_nonneg_right hConst (Real.rpow_nonneg ht.1.le _)))

/-- A continuous envelope for the weighted gradient that vanishes at zero gives a
vanishing time-increment coefficient for the same background terminal gauge. -/
theorem eventually_norm_matrixOf_sub_zero_le_of_running_gradient {T κ : ℝ}
    (hT : 0 < T) (hκ : κ < 1) {B u : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (X : C(Icc (0 : ℝ) T, ℝ)) (hX₀ : X ⟨0, le_rfl, hT.le⟩ = 0)
    (hGrad : ∀ s : Icc (0 : ℝ) T, 0 < (s : ℝ) → ∀ x,
      (s : ℝ) ^ ((1 + κ) / 2) * ‖covariantGradientOneForm S.bracket (B s) (u s) x‖ ≤ X s)
    {g : ℝ → Torus2 → S.G}
    (hCont : ContinuousOn (fun z : ℝ × Torus2 => S.matrixOf (g z.1 z.2)) (Icc 0 T ×ˢ univ))
    (hg : ∀ r ∈ Ioc 0 T, ∀ x, GaugeMatrixDerivWithinAt (fun s => S.matrixOf (g s x))
      (S.matrixOf (g r x) * S.ι (backgroundCovDivergence S (B r) (u r) x)) (Ioc 0 T) r) :
    ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x,
      ‖(S.matrixOf (g t x) : GaugeMatrixSpace n) - S.matrixOf (g 0 x)‖ ≤
        ε * t ^ ((1 - κ) / 2) := by
  let p : ℝ := (1 + κ) / 2
  have hp : p < 1 := by dsimp [p]; linarith
  let w (t : ℝ) := backgroundCovDivergence S (B t) (u t)
  have hw := S.contDiffOn_backgroundCovDivergence_Ioc hB hu
  have hwx (x : Torus2) : ContinuousOn (fun t => w t x) (Ioc 0 T) := by
    obtain ⟨y, rfl⟩ := torusProj_surjective x
    exact hw.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ⟨ht, mem_univ y⟩)
  have hXcont : Continuous (fun r : ℝ => X (projIcc 0 T hT.le r)) :=
    X.continuous.comp continuous_projIcc
  have hXlim : Tendsto (fun r : ℝ => X (projIcc 0 T hT.le r)) (𝓝[>] 0) (𝓝 0) := by
    have hAtZero : X (projIcc 0 T hT.le 0) = 0 := by
      rw [projIcc_of_mem hT.le (left_mem_Icc.mpr hT.le)]
      exact hX₀
    simpa only [hAtZero] using (hXcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hW (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, ‖w t x‖ ≤ ε * t ^ (-p) := by
    filter_upwards [Ioc_mem_nhdsGT hT, hXlim.eventually (Iic_mem_nhds (half_pos hε))]
      with t ht hSmall
    intro x
    let s : Icc (0 : ℝ) T := ⟨t, ht.1.le, ht.2⟩
    have hXs : X s ≤ ε / 2 := by
      change X (projIcc 0 T hT.le t) ≤ ε / 2 at hSmall
      rw [projIcc_of_mem hT.le s.property] at hSmall
      exact hSmall
    have hGrad' : ‖covariantGradientOneForm S.bracket (B t) (u t) x‖ ≤
        (ε / 2) * t ^ (-p) := by
      rw [Real.rpow_neg ht.1.le, ← div_eq_mul_inv]
      exact (le_div_iff₀ (Real.rpow_pos_of_pos ht.1 _)).mpr
        (by simpa only [mul_comm] using (hGrad s ht.1 x).trans hXs)
    calc
      ‖w t x‖ ≤ 2 * ‖covariantGradientOneForm S.bracket (B t) (u t) x‖ :=
        S.norm_backgroundCovDivergence_le (B t) (u t) x
      _ ≤ 2 * ((ε / 2) * t ^ (-p)) := mul_le_mul_of_nonneg_left hGrad' zero_le_two
      _ = ε * t ^ (-p) := by ring
  have hExp : 1 - p = (1 - κ) / 2 := by dsimp [p]; ring
  simpa only [hExp] using
    S.eventually_norm_matrixOf_sub_zero_le_of_vanishing_coefficient hT hp hwx hCont hg hW

private theorem isClosed_range_matrixOf : IsClosed (range S.matrixOf) := by
  have hOrth : IsClosed (Matrix.orthogonalGroup (Fin n) ℝ : Set (GaugeMatrixSpace n)) := by
    have hEq : (Matrix.orthogonalGroup (Fin n) ℝ : Set (GaugeMatrixSpace n)) =
        {A | A.transpose * A = 1} := by
      ext A
      exact Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ
    rw [hEq]
    exact isClosed_eq (continuous_id.matrix_transpose.mul continuous_id) continuous_const
  have hRange : range S.matrixOf =
      (Subtype.val : Matrix.orthogonalGroup (Fin n) ℝ → GaugeMatrixSpace n) ''
        (S.G : Set (Matrix.orthogonalGroup (Fin n) ℝ)) := by
    ext A
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g.1, g.2, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g, hg⟩, rfl⟩
  rw [hRange]
  exact hOrth.isClosedMap_subtype_val _ S.isClosed_G

/-- A gauge with an integrable power bound on the coefficient of its time equation
extends continuously at zero with a spatially uniform rate. -/
theorem exists_continuous_extension_of_gaugeDeriv {T p K : ℝ}
    (hT : 0 < T) (hp : p < 1) (hK : 0 ≤ K)
    {w : ℝ → Torus2 → 𝔤} (hw : ∀ x, ContinuousOn (fun r => w r x) (Ioc 0 T))
    {g : ℝ → Torus2 → S.G}
    (hSmooth : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => S.matrixOf (g z.1 (torusProj z.2)))
      (Ioc 0 T ×ˢ univ))
    (hg : ∀ r ∈ Ioc 0 T, ∀ x, GaugeMatrixDerivWithinAt (fun s => S.matrixOf (g s x))
      (S.matrixOf (g r x) * S.ι (w r x)) (Ioc 0 T) r)
    (hW : ∀ r ∈ Ioc 0 T, ∀ x, ‖w r x‖ ≤ K * r ^ (-p)) :
    ∃ (G : ℝ → Torus2 → S.G) (C : ℝ), 0 ≤ C ∧
      (∀ t ∈ Ioc 0 T, ∀ x, G t x = g t x) ∧
      ContinuousOn (fun z : ℝ × Torus2 => S.matrixOf (G z.1 z.2)) (Icc 0 T ×ˢ univ) ∧
      ∀ t ∈ Ioc 0 T, ∀ x,
        ‖(S.matrixOf (G t x) : GaugeMatrixSpace n) - S.matrixOf (G 0 x)‖ ≤ C * t ^ (1 - p) := by
  obtain ⟨C, hC, hDiff⟩ := S.exists_norm_matrixOf_sub_le_of_gaugeDeriv hp hK hw hg hW
  let I := Ioc (0 : ℝ) T
  let J := Icc (0 : ℝ) T
  have hIJ : I ⊆ J := Ioc_subset_Icc_self
  have hClosure : closure I = J := closure_Ioc hT.ne
  have hJoint : Continuous (fun z : I × Torus2 => S.matrixOf (g z.1 z.2)) := by
    apply (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
    exact hSmooth.continuousOn.comp_continuous (continuous_subtype_val.prodMap continuous_id)
      (fun z => ⟨z.1.property, mem_univ z.2⟩)
  let P : C(I × Torus2, GaugeMatrixSpace n) := ⟨_, hJoint⟩
  let F (t : ℝ) : C(Torus2, GaugeMatrixSpace n) :=
    if ht : t ∈ I then P.curry ⟨t, ht⟩ else 0
  have hF : ContinuousOn F I := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact P.curry.continuous.congr (fun t => by simp [F, Set.domRestrict, t.2])
  have hEval (t : ℝ) (ht : t ∈ I) (x : Torus2) : F t x = S.matrixOf (g t x) := by
    simp only [F, dite_eq_left ht]
    rfl
  have hDist {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) :
      dist (F t) (F s) ≤ C * t ^ (1 - p) := by
    refine (ContinuousMap.dist_le (mul_nonneg hC (Real.rpow_nonneg ht.1.le _))).mpr ?_
    intro x
    rw [hEval t ht, hEval s hs, dist_eq_norm]
    exact (hDiff hs.1 hst ht.2 x).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg hs.1.le _)) hC)
  let L := 𝓝[I] (0 : ℝ)
  have : L.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by rw [hClosure]; exact ⟨le_rfl, hT.le⟩)
  have hp' : 0 < 1 - p := sub_pos.mpr hp
  have hPow : Tendsto (fun r : ℝ => r ^ (1 - p)) L (𝓝 0) := by
    simpa only [Real.zero_rpow hp'.ne'] using
      (Real.continuousAt_rpow_const 0 (1 - p) (Or.inr hp'.le)).tendsto.mono_left nhdsWithin_le_nhds
  have hSmall : Tendsto (fun r : ℝ => C * r ^ (1 - p)) L (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hPow
  have hCauchy : Cauchy (map F L) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
    let A := I ∩ {r | C * r ^ (1 - p) < ε}
    have hA : A ∈ L :=
      inter_mem self_mem_nhdsWithin (hSmall.eventually (gt_mem_nhds hε))
    refine ⟨F '' A, image_mem_map hA, ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rcases le_total s t with hst | hts
    · rw [dist_comm]
      exact (hDist hs.1 ht.1 hst).trans_lt ht.2
    · exact (hDist ht.1 hs.1 hts).trans_lt hs.2
  have hLim (t : ℝ) (ht : t ∈ J) : ∃ a, Tendsto F (𝓝[I] t) (𝓝 a) := by
    rcases ht.1.eq_or_lt with he | hp
    · subst t
      have : CompleteSpace (GaugeMatrixSpace n) := FiniteDimensional.complete ℝ _
      have : CompleteSpace C(Torus2, GaugeMatrixSpace n) :=
        (completeSpace_congr
          (ContinuousMap.isUniformEmbedding_equivBoundedOfCompact Torus2 (GaugeMatrixSpace n))).2
          inferInstance
      exact cauchy_map_iff_exists_tendsto.mp hCauchy
    · exact ⟨F t, hF t ⟨hp, ht.2⟩⟩
  let E := extendFrom I F
  have hE : ContinuousOn E J :=
    continuousOn_extendFrom (by rw [hClosure]) hLim
  have hEpos (t : ℝ) (ht : t ∈ I) : E t = F t := extendFrom_extends hF t ht
  have hMem (t : ℝ) (ht : t ∈ J) (x : Torus2) : E t x ∈ range S.matrixOf := by
    have : (𝓝[I] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hClosure.symm ▸ ht)
    have hEvalLim : Tendsto (fun s => F s x) (𝓝[I] t) (𝓝 (E t x)) :=
      (continuous_eval_const x).continuousAt.tendsto.comp (tendsto_extendFrom (hLim t ht))
    refine S.isClosed_range_matrixOf.mem_of_tendsto hEvalLim ?_
    filter_upwards [self_mem_nhdsWithin (s := I)] with s hs
    exact ⟨g s x, (hEval s hs x).symm⟩
  let G (t : ℝ) (x : Torus2) : S.G :=
    if ht : t ∈ J then (hMem t ht x).choose else 1
  have hG (t : ℝ) (ht : t ∈ J) (x : Torus2) : S.matrixOf (G t x) = E t x := by
    simp only [G, dite_eq_left ht]
    exact (hMem t ht x).choose_spec
  refine ⟨G, C, hC, ?_, ?_, ?_⟩
  · intro t ht x
    exact S.matrixOf_injective ((hG t (hIJ ht) x).trans (by rw [hEpos t ht, hEval t ht]))
  · have hPair : ContinuousOn (fun q : ℝ × Torus2 => (E q.1, q.2)) (J ×ˢ univ) :=
      (hE.comp (continuous_fst : Continuous (Prod.fst : ℝ × Torus2 → ℝ)).continuousOn
        (fun z (hz : z ∈ J ×ˢ (univ : Set Torus2)) => hz.1)).prodMk continuous_snd.continuousOn
    have hEvaluation : Continuous (fun q : C(Torus2, GaugeMatrixSpace n) × Torus2 => q.1 q.2) :=
      continuous_eval
    exact (hEvaluation.comp_continuousOn hPair).congr
      (fun q hq => hG q.1 hq.1 q.2)
  · intro t ht x
    have hE0 : (0 : ℝ) ∈ J := ⟨le_rfl, hT.le⟩
    have hRate : dist (F t) (E 0) ≤ C * t ^ (1 - p) := by
      have hConv : Tendsto F L (𝓝 (E 0)) := tendsto_extendFrom (hLim 0 hE0)
      apply le_of_tendsto (tendsto_const_nhds.dist hConv)
      filter_upwards [self_mem_nhdsWithin (s := I),
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.1)] with s hs hst
      exact hDist hs ht hst.le
    rw [hG t (hIJ ht) x, hG 0 hE0 x, hEpos t ht, ← dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist x).trans hRate

private theorem matrixOf_zero_eq_terminal_sub_integral {T p K : ℝ} (hT : 0 < T) (hp : p < 1)
    {w : ℝ → Torus2 → 𝔤} (hw : ∀ x, ContinuousOn (fun r => w r x) (Ioc 0 T))
    {g : ℝ → Torus2 → S.G}
    (hCont : ContinuousOn (fun z : ℝ × Torus2 => S.matrixOf (g z.1 z.2)) (Icc 0 T ×ˢ univ))
    (hEnd : ∀ x, g T x = 1)
    (hg : ∀ r ∈ Ioc 0 T, ∀ x, GaugeMatrixDerivWithinAt (fun s => S.matrixOf (g s x))
      (S.matrixOf (g r x) * S.ι (w r x)) (Ioc 0 T) r)
    (hW : ∀ r ∈ Ioc 0 T, ∀ x, ‖w r x‖ ≤ K * r ^ (-p)) (x : Torus2) :
    IntervalIntegrable (fun t => (S.matrixOf (g t x) * S.ι (w t x) : GaugeMatrixSpace n))
      volume 0 T ∧
    (S.matrixOf (g 0 x) : GaugeMatrixSpace n) = 1 -
      ∫ t in 0..T, (S.matrixOf (g t x) * S.ι (w t x) : GaugeMatrixSpace n) := by
  let f (t : ℝ) : GaugeMatrixSpace n := S.matrixOf (g t x)
  let v (t : ℝ) : GaugeMatrixSpace n := f t * S.ι (w t x)
  have hf : ContinuousOn f (Icc 0 T) :=
    hCont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ⟨ht, mem_univ x⟩)
  have hv : ContinuousOn v (Ioc 0 T) :=
    (hf.mono Ioc_subset_Icc_self).mul
      (S.ι.toContinuousLinearMap.continuous.comp_continuousOn (hw x))
  obtain ⟨M, hM, hMul⟩ := S.exists_norm_matrixOf_mul_iota_le
  have hPow : IntervalIntegrable (fun t : ℝ => (M * K) * t ^ (-p)) volume 0 T :=
    (intervalIntegral.intervalIntegrable_rpow' (neg_lt_neg hp)).const_mul _
  have hInt : IntervalIntegrable v volume 0 T := by
    apply hPow.mono_fun'
    · rw [uIoc_of_le hT.le]
      exact hv.aestronglyMeasurable measurableSet_Ioc
    · rw [uIoc_of_le hT.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (hMul (g t x) (w t x)).trans
        ((mul_le_mul_of_nonneg_left (hW t ht x) hM).trans_eq (mul_assoc _ _ _).symm)
  have hFtc : (∫ t in 0..T, v t) = f T - f 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hf ?_ hInt
    intro t ht
    exact (hg t ⟨ht.1, ht.2.le⟩ x).hasDerivAt (Ioc_mem_nhds ht.1 ht.2)
  refine ⟨hInt, ?_⟩
  change f 0 = 1 - ∫ t in 0..T, v t
  have hOne : f T = 1 := by
    change S.matrixOf (g T x) = 1
    rw [hEnd x, S.matrixOf_one]
  rw [hFtc, hOne, sub_sub_cancel]

/-- A weighted bound on the perturbation's covariant gradient gives the terminal gauge
a continuous group-valued extension and the time-zero rate from the background equation. -/
theorem exists_backgroundTerminalGauge_with_uniformTrace {T κ K : ℝ}
    (hT : 0 < T) (hκ : κ < 1) (hK : 0 ≤ K)
    {B u : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hGrad : ∀ t ∈ Ioc 0 T, ∀ x,
      t ^ ((1 + κ) / 2) * ‖covariantGradientOneForm S.bracket (B t) (u t) x‖ ≤ K) :
    ∃ (g : ℝ → Torus2 → S.G) (C : ℝ), 0 ≤ C ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => S.matrixOf (g z.1 (torusProj z.2)))
        (Ioc 0 T ×ˢ univ) ∧
      ContinuousOn (fun z : ℝ × Torus2 => S.matrixOf (g z.1 z.2)) (Icc 0 T ×ˢ univ) ∧
      (∀ x, g T x = 1) ∧
      (∀ t ∈ Ioc 0 T, ∀ x, GaugeMatrixDerivWithinAt (fun s => S.matrixOf (g s x))
        (S.matrixOf (g t x) * S.ι (backgroundCovDivergence S (B t) (u t) x)) (Ioc 0 T) t) ∧
      (∀ t ∈ Ioc 0 T, ∀ x,
        ‖(S.matrixOf (g t x) : GaugeMatrixSpace n) - S.matrixOf (g 0 x)‖ ≤
          C * t ^ ((1 - κ) / 2)) ∧
      ∀ x,
        GaugeMatrixIntervalIntegrable (fun t => (S.matrixOf (g t x) *
          S.ι (backgroundCovDivergence S (B t) (u t) x) : GaugeMatrixSpace n)) volume 0 T ∧
        (S.matrixOf (g 0 x) : GaugeMatrixSpace n) = 1 -
          ∫ t in 0..T, (S.matrixOf (g t x) * S.ι (backgroundCovDivergence S (B t) (u t) x) :
            GaugeMatrixSpace n) := by
  let p : ℝ := (1 + κ) / 2
  have hp : p < 1 := by dsimp [p]; linarith
  let w (t : ℝ) := backgroundCovDivergence S (B t) (u t)
  have hw := S.contDiffOn_backgroundCovDivergence_Ioc hB hu
  have hwx (x : Torus2) : ContinuousOn (fun t => w t x) (Ioc 0 T) := by
    obtain ⟨y, rfl⟩ := torusProj_surjective x
    exact hw.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ⟨ht, mem_univ y⟩)
  have hW (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) : ‖w t x‖ ≤ (2 * K) * t ^ (-p) := by
    have hPos : 0 < t ^ p := Real.rpow_pos_of_pos ht.1 _
    have hG : ‖covariantGradientOneForm S.bracket (B t) (u t) x‖ ≤ K * t ^ (-p) := by
      rw [Real.rpow_neg ht.1.le, ← div_eq_mul_inv]
      exact (le_div_iff₀ hPos).mpr (by simpa only [mul_comm] using hGrad t ht x)
    calc
      ‖w t x‖ ≤ 2 * ‖covariantGradientOneForm S.bracket (B t) (u t) x‖ :=
        S.norm_backgroundCovDivergence_le (B t) (u t) x
      _ ≤ (2 * K) * t ^ (-p) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hG zero_le_two
  obtain ⟨g, hg, hEnd, hDeriv⟩ := S.exists_smooth_backgroundTerminalGauge_Ioc hT hB hu
  obtain ⟨G, C, hC, hEq, hCont, hRate⟩ := S.exists_continuous_extension_of_gaugeDeriv
    hT hp (mul_nonneg zero_le_two hK) hwx hg hDeriv hW
  have hGEnd (x : Torus2) : G T x = 1 := (hEq T (right_mem_Ioc.mpr hT) x).trans (hEnd x)
  have hGDiff (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      GaugeMatrixDerivWithinAt (fun s => S.matrixOf (G s x))
        (S.matrixOf (G t x) * S.ι (w t x)) (Ioc 0 T) t := by
    rw [hEq t ht x]
    exact (hDeriv t ht x).congr_of_mem (fun s hs => congrArg S.matrixOf (hEq s hs x)) ht
  have hExp : 1 - p = (1 - κ) / 2 := by dsimp [p]; ring
  refine ⟨G, C, hC, hg.congr (fun z hz => congrArg S.matrixOf (hEq z.1 hz.1 (torusProj z.2))),
    hCont, hGEnd, hGDiff, ?_,
    S.matrixOf_zero_eq_terminal_sub_integral hT hp hwx hCont hGEnd hGDiff hW⟩
  simpa only [hExp] using hRate

end YangMillsGlobal.YMHSetting
