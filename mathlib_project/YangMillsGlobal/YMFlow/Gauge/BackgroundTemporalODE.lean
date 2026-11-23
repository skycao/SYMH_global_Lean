module

public import YangMillsGlobal.Gauge.MatrixRepresentation
public import YangMillsGlobal.YMFlow.Gauge.ExpChart

import YangMillsGlobal.YMFlow.Gauge.JointRegularity
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith

/-! # Terminal-value temporal gauge on closed time windows -/

public section

open Function Metric ODE Set
open scoped ContDiff Matrix.Norms.Operator NNReal

namespace YangMillsGlobal.YMHSetting

private noncomputable local instance {n : ℕ} : TopologicalSpace (GaugeMatrixSpace n) :=
  let m : MetricSpace (GaugeMatrixSpace n) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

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
    let A (s : ℝ) := mul.flip (S.ι (w s x))
    have hA : ContinuousOn A (Icc a T) :=
      mul.flip.continuous.comp_continuousOn
        (S.ι.toContinuousLinearMap.continuous.comp_continuousOn hwx)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
    let K : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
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
          GaugeMatrixDerivWithinAt F (A s (F s)) (Icc l r) s := by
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
          GaugeMatrixDerivWithinAt (fun q => g q x) (A s (g s x)) (Icc l r) s :=
        (hDeriv s ⟨hal.trans hs.1, hs.2.trans hrT⟩ x).mono (Icc_subset_Icc hal hrT)
      have hEq : EqOn F (fun q => g q x) (Icc l r) := by
        refine ODE_solution_unique_of_mem_Icc_left (v := fun s p => A s p)
          (s := fun _ => univ) (K := K) ?_ (HasDerivWithinAt.continuousOn hFDeriv) ?_
          (fun _ _ => mem_univ _) (HasDerivWithinAt.continuousOn hgDeriv) ?_
          (fun _ _ => mem_univ _) ?_
        · intro s hs
          exact ((ContinuousLinearMap.opNorm_le_iff_lipschitzWith (f := A s)).mp
            ((hM s ⟨hal.trans hs.1.le, hs.2.trans hrT⟩).trans (le_max_left _ _))).lipschitzOnWith
        · intro s hs
          exact (hFDeriv s (Ioc_subset_Icc_self hs)).mono_of_mem_nhdsWithin
            (Icc_mem_nhdsLE_of_mem hs)
        · intro s hs
          exact (hgDeriv s (Ioc_subset_Icc_self hs)).mono_of_mem_nhdsWithin
            (Icc_mem_nhdsLE_of_mem hs)
        · simp only [F, k, hα₀, S.gaugeExpElement_zero, mul_one, hk₀]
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

end YangMillsGlobal.YMHSetting
