/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Topology.MetricSpace.Lipschitz
public import YangMillsGlobal.Gauge.MatrixGaugeAction
public import YangMillsGlobal.Gauge.MatrixRepresentation
public import YangMillsGlobal.YMFlow.Gauge.ExpChart
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Sequences

/-! # Local logarithms for compact matrix gauge groups -/

public section

section LocalLogarithm

open Filter Set
open scoped Topology ContDiff Matrix.Norms.Operator NNReal

namespace YangMillsGlobal

/-- Approximating a fixed nonnegative time by an integer number of shrinking
positive steps preserves the limiting time. -/
theorem tendsto_nat_floor_mul_of_pos_tendsto_zero
    {s : ℕ → ℝ} (hs : ∀ k, 0 < s k) (hlim : Tendsto s atTop (𝓝 0))
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k => (⌊t / s k⌋₊ : ℝ) * s k) atTop (𝓝 t) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hsmall : ∀ᶠ k in atTop, s k < ε := hlim.eventually (Iio_mem_nhds hε)
  filter_upwards [hsmall] with k hk
  have hUpper : (⌊t / s k⌋₊ : ℝ) * s k ≤ t :=
    (le_div_iff₀ (hs k)).1 (Nat.floor_le (div_nonneg ht (hs k).le))
  have hLower : t < ((⌊t / s k⌋₊ : ℝ) + 1) * s k :=
    (div_lt_iff₀ (hs k)).1 (Nat.lt_floor_add_one _)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hUpper)]
  rw [add_mul, one_mul] at hLower
  linarith only [hLower, hk]

/-- Integer powers of small exponential steps converge to the exponential of
the limiting normalized direction at each nonnegative time. -/
theorem tendsto_pow_exp_normalized_of_tendsto
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {Y : ℕ → A} {Z : A} (hY : ∀ k, Y k ≠ 0)
    (h₀ : Tendsto Y atTop (𝓝 0))
    (hZ : Tendsto (fun k => ‖Y k‖⁻¹ • Y k) atTop (𝓝 Z))
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k => NormedSpace.exp (Y k) ^ ⌊t / ‖Y k‖⌋₊)
      atTop (𝓝 (NormedSpace.exp (t • Z))) := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  let s (k : ℕ) := ‖Y k‖
  let N (k : ℕ) := ⌊t / s k⌋₊
  have hs (k : ℕ) : 0 < s k := norm_pos_iff.2 (hY k)
  have hs₀ : Tendsto s atTop (𝓝 0) := by simpa only [s, norm_zero] using h₀.norm
  have hTime : Tendsto (fun k => (N k : ℝ) * s k) atTop (𝓝 t) :=
    tendsto_nat_floor_mul_of_pos_tendsto_zero hs hs₀ ht
  have hStep : Tendsto (fun k => (N k : ℝ) • Y k) atTop (𝓝 (t • Z)) := by
    apply (hTime.smul hZ).congr
    intro k
    change ((N k : ℝ) * s k) • ((s k)⁻¹ • Y k) = (N k : ℝ) • Y k
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hs k).ne', mul_one]
  have hexp : Continuous (NormedSpace.exp : A → A) :=
    continuousOn_univ.mp (show AnalyticOnNhd ℝ (NormedSpace.exp : A → A) univ from
      fun a _ => NormedSpace.exp_analytic a).continuousOn
  apply (hexp.continuousAt.tendsto.comp hStep).congr
  intro k
  change NormedSpace.exp ((N k : ℝ) • Y k) = NormedSpace.exp (Y k) ^ N k
  rw [Nat.cast_smul_eq_nsmul, NormedSpace.exp_nsmul]

namespace YMHSetting

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

noncomputable local instance gaugeLieAnalysisMatrixTopology {n : ℕ} :
    TopologicalSpace (GaugeMatrixSpace n) :=
  let m : MetricSpace (GaugeMatrixSpace n) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

private theorem isClosed_range_matrixOf : IsClosed (range S.matrixOf) := by
  have hG : IsClosed (Matrix.orthogonalGroup (Fin n) ℝ : Set (GaugeMatrixSpace n)) := by
    have h : (Matrix.orthogonalGroup (Fin n) ℝ : Set (GaugeMatrixSpace n)) =
        {A | A.transpose * A = 1} := by
      ext A
      exact Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ
    rw [h]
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
  exact hG.isClosedMap_subtype_val _ S.isClosed_G

private theorem matrixOf_pow (g : S.G) (m : ℕ) :
    S.matrixOf (g ^ m) = S.matrixOf g ^ m := by
  induction m with
  | zero => simp only [pow_zero, S.matrixOf_one]
  | succ m ih => rw [pow_succ, S.matrixOf_mul, ih, pow_succ]

/-- A limit of normalized infinitesimal matrix steps with exponentials in
the compact gauge group belongs to the embedded Lie algebra. -/
theorem mem_range_ι_of_exp_mem_of_normalized_limit
    {Y : ℕ → GaugeMatrixSpace n} {Z : GaugeMatrixSpace n}
    (hY : ∀ k, Y k ≠ 0) (h₀ : Tendsto Y atTop (𝓝 0))
    (hG : ∀ k, NormedSpace.exp (Y k) ∈ range S.matrixOf)
    (hZ : Tendsto (fun k => ‖Y k‖⁻¹ • Y k) atTop (𝓝 Z)) :
    Z ∈ LinearMap.range S.ι := by
  let : CompleteSpace (GaugeMatrixSpace n) := FiniteDimensional.complete ℝ _
  have hPos (t : ℝ) (ht : 0 ≤ t) : NormedSpace.exp (t • Z) ∈ range S.matrixOf := by
    apply (isClosed_range_matrixOf S).mem_of_tendsto
      (tendsto_pow_exp_normalized_of_tendsto hY h₀ hZ ht)
    filter_upwards with k
    obtain ⟨g, hg⟩ := hG k
    refine ⟨g ^ ⌊t / ‖Y k‖⌋₊, ?_⟩
    rw [matrixOf_pow S, hg]
  refine (S.mem_range_ι Z).2 fun t => ?_
  suffices ht : NormedSpace.exp (t • Z) ∈ range S.matrixOf by
    obtain ⟨g, hg⟩ := ht
    exact ⟨g.1, g.2, hg⟩
  by_cases ht : 0 ≤ t
  · exact hPos t ht
  · obtain ⟨g, hg⟩ := hPos (-t) (neg_nonneg.mpr (le_of_not_ge ht))
    refine ⟨g⁻¹, ?_⟩
    have hExp : NormedSpace.exp ((-t) • Z) * NormedSpace.exp (t • Z) = 1 := by
      rw [← NormedSpace.exp_add_of_commute ((Commute.refl Z).smul_left (-t) |>.smul_right t),
        ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
    calc
      S.matrixOf g⁻¹ = S.matrixOf g⁻¹ * 1 := (mul_one _).symm
      _ = S.matrixOf g⁻¹ * (NormedSpace.exp ((-t) • Z) * NormedSpace.exp (t • Z)) :=
        congrArg (S.matrixOf g⁻¹ * ·) hExp.symm
      _ = S.matrixOf (g⁻¹ * g) * NormedSpace.exp (t • Z) := by
        rw [← mul_assoc, ← hg, S.matrixOf_mul]
      _ = NormedSpace.exp (t • Z) := by rw [inv_mul_cancel, S.matrixOf_one, one_mul]

/-- No nonzero small matrix in the kernel of `iotaLeftInverse` has its
exponential in the gauge group. -/
theorem exists_radius_eq_zero_of_exp_mem_range_of_iotaLeftInverse_eq_zero :
    ∃ r > 0, ∀ Y : GaugeMatrixSpace n, ‖Y‖ < r → S.iotaLeftInverse Y = 0 →
      NormedSpace.exp Y ∈ range S.matrixOf → Y = 0 := by
  by_contra hcon
  push Not at hcon
  -- hcon : ∀ r > 0, ∃ Y, ‖Y‖ < r ∧ S.iotaLeftInverse Y = 0 ∧ exp Y ∈ range ∧ Y ≠ 0
  choose! Y hYn hYL hYG hY0 using hcon
  have hpos (k : ℕ) : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  let y : ℕ → GaugeMatrixSpace n := fun k => Y (1 / ((k : ℝ) + 1))
  have hne (k : ℕ) : y k ≠ 0 := hY0 _ (hpos k)
  have hnorm (k : ℕ) : ‖y k‖ < 1 / ((k : ℝ) + 1) := hYn _ (hpos k)
  let : ProperSpace (GaugeMatrixSpace n) := FiniteDimensional.proper_real _
  have hmem (k : ℕ) : ‖y k‖⁻¹ • y k ∈ Metric.sphere (0 : GaugeMatrixSpace n) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg (y k)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne k))]
  obtain ⟨Z, hZs, φ, hφ, hφlim⟩ :=
    (isCompact_sphere (0 : GaugeMatrixSpace n) 1).tendsto_subseq hmem
  have h0 : Tendsto (y ∘ φ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => (hnorm (φ k)).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hZι : Z ∈ LinearMap.range S.ι :=
    S.mem_range_ι_of_exp_mem_of_normalized_limit (Y := y ∘ φ)
      (fun k => hne (φ k)) h0 (fun k => hYG _ (hpos (φ k))) hφlim
  have hLZ : S.iotaLeftInverse Z = 0 := by
    refine tendsto_nhds_unique
      ((S.iotaLeftInverse.continuous.tendsto Z).comp hφlim) ?_
    refine tendsto_const_nhds.congr (fun k => ?_)
    change (0 : 𝔤) = S.iotaLeftInverse (‖y (φ k)‖⁻¹ • y (φ k))
    rw [map_smul, hYL _ (hpos (φ k)), smul_zero]
  have hZ0 : Z = 0 := by
    rw [← S.iota_iotaLeftInverse_of_mem_range hZι, hLZ, map_zero]
  rw [mem_sphere_zero_iff_norm, hZ0, norm_zero] at hZs
  exact zero_ne_one hZs

end YMHSetting

end YangMillsGlobal

namespace YangMillsGlobal.YMHSetting

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

noncomputable local instance gaugeLocalLogMatrixTopology {n : ℕ} :
    TopologicalSpace (GaugeMatrixSpace n) :=
  let m : MetricSpace (GaugeMatrixSpace n) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

@[expose] noncomputable def gaugeLieProjection : GaugeMatrixSpace n →L[ℝ] GaugeMatrixSpace n :=
  S.ι.toContinuousLinearMap.comp S.iotaLeftInverse

/-- Ambient chart separating the tangential and transverse matrix directions. -/
@[expose] noncomputable def gaugeSplitExp (A : GaugeMatrixSpace n) : GaugeMatrixSpace n :=
  NormedSpace.exp (S.gaugeLieProjection A) * NormedSpace.exp (A - S.gaugeLieProjection A)

theorem gaugeSplitExp_zero : S.gaugeSplitExp 0 = 1 := by
  simp [gaugeSplitExp, NormedSpace.exp_zero]

private theorem hasFDerivAt_gaugeSplitExp_zero :
    HasFDerivAt S.gaugeSplitExp (ContinuousLinearMap.id ℝ (GaugeMatrixSpace n)) 0 := by
  let M := GaugeMatrixSpace n
  let P := S.gaugeLieProjection
  let Q : M →L[ℝ] M := ContinuousLinearMap.id ℝ M - P
  have hExp (L : M →L[ℝ] M) :
      HasFDerivAt (fun A => NormedSpace.exp (L A)) L 0 := by
    have h : HasFDerivAt (NormedSpace.exp : M → M) (ContinuousLinearMap.id ℝ M) (L 0) := by
      rw [map_zero]
      exact hasFDerivAt_exp_zero
    simpa only [Function.comp_def, ContinuousLinearMap.id_comp] using h.comp 0 L.hasFDerivAt
  have h := (hExp P).mul' (hExp Q)
  apply h.congr_fderiv
  ext A
  simp [P, Q, NormedSpace.exp_zero]
  rfl

private theorem contDiff_gaugeSplitExp_analytic : ContDiff ℝ ω S.gaugeSplitExp := by
  apply AnalyticOnNhd.contDiff
  intro A _
  have hP : AnalyticAt ℝ S.gaugeLieProjection A := S.gaugeLieProjection.analyticAt _
  have hQ : AnalyticAt ℝ (fun X => X - S.gaugeLieProjection X) A := analyticAt_id.sub hP
  have hA : AnalyticAt ℝ (fun X => NormedSpace.exp (S.gaugeLieProjection X)) A :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) (S.gaugeLieProjection A)).comp hP
  have hB : AnalyticAt ℝ (fun X => NormedSpace.exp (X - S.gaugeLieProjection X)) A :=
    AnalyticAt.comp (f := fun X : GaugeMatrixSpace n => X - S.gaugeLieProjection X)
      (g := fun X : GaugeMatrixSpace n => NormedSpace.exp X)
      (NormedSpace.exp_analytic (𝕂 := ℝ) (A - S.gaugeLieProjection A)) hQ
  exact hA.mul hB

/-- The split exponential admits a local analytic inverse through the identity. -/
theorem exists_analyticAt_gaugeSplitExp_inverse :
    ∃ ψ : GaugeMatrixSpace n → GaugeMatrixSpace n, ContDiffAt ℝ ω ψ 1 ∧ ψ 1 = 0 ∧
      ∀ᶠ A in 𝓝 (1 : GaugeMatrixSpace n), S.gaugeSplitExp (ψ A) = A := by
  let M := GaugeMatrixSpace n
  let L := ContinuousLinearEquiv.refl ℝ M
  have hd : HasFDerivAt S.gaugeSplitExp (L : M →L[ℝ] M) 0 :=
    S.hasFDerivAt_gaugeSplitExp_zero
  have hc : ContDiffAt ℝ ω S.gaugeSplitExp (0 : M) :=
    S.contDiff_gaugeSplitExp_analytic.contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by norm_num
  let inv := hc.localInverse hd hn
  refine ⟨inv, ?_, ?_, ?_⟩
  · simpa only [S.gaugeSplitExp_zero] using hc.to_localInverse hd hn
  · simpa only [S.gaugeSplitExp_zero] using hc.localInverse_apply_image hd hn
  · simpa only [inv, ContDiffAt.localInverse, S.gaugeSplitExp_zero] using
      (hc.hasStrictFDerivAt' hd hn).eventually_right_inverse

/-- The Lie algebra logarithm on a matrix neighborhood of the identity,
once nonzero small transverse exponential steps have been excluded. -/
theorem exists_analytic_gaugeLocalLog_of_noSmallTransverse
    {δ : ℝ} (hδ : 0 < δ)
    (hTrans : ∀ Y : GaugeMatrixSpace n, ‖Y‖ < δ → S.iotaLeftInverse Y = 0 →
      NormedSpace.exp Y ∈ range S.matrixOf → Y = 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ L : ℝ≥0, ∃ log : GaugeMatrixSpace n → 𝔤,
      ContDiffOn ℝ ω log (Metric.ball 1 r) ∧ LipschitzOnWith L log (Metric.ball 1 r) ∧
        log 1 = 0 ∧ ∀ g : S.G, S.matrixOf g ∈ Metric.ball 1 r →
          S.gaugeExpMatrix (log (S.matrixOf g)) = S.matrixOf g := by
  obtain ⟨ψ, hψ, hψ₀, hInv⟩ := S.exists_analyticAt_gaugeSplitExp_inverse
  let P := S.gaugeLieProjection
  let Q (A : GaugeMatrixSpace n) := ψ A - P (ψ A)
  let log (A : GaugeMatrixSpace n) := S.iotaLeftInverse (ψ A)
  have hLog : ContDiffAt ℝ ω log 1 :=
    S.iotaLeftInverse.contDiff.contDiffAt.comp _ hψ
  have hLog₀ : log 1 = 0 := by simp only [log, hψ₀, map_zero]
  have hQ : ContinuousAt Q 1 :=
    hψ.continuousAt.sub (P.continuous.continuousAt.comp hψ.continuousAt)
  have hQ₀ : Q 1 = 0 := by simp only [Q, hψ₀, map_zero, sub_zero]
  have hBall : ∀ᶠ A in 𝓝 (1 : GaugeMatrixSpace n), ‖Q A‖ < δ := by
    have h := hQ.tendsto.eventually (Metric.ball_mem_nhds (Q 1) hδ)
    filter_upwards [h] with A hA
    simpa only [Metric.mem_ball, hQ₀, dist_zero_right] using hA
  have hDiff : ∀ᶠ A in 𝓝 (1 : GaugeMatrixSpace n), ContDiffAt ℝ ω log A :=
    hLog.eventually (by simp)
  obtain ⟨L, u, hu, hLip⟩ := (hLog.of_le (by simp : (1 : WithTop ℕ∞) ≤ ω)).exists_lipschitzOnWith
  have hAll : ∀ᶠ A in 𝓝 (1 : GaugeMatrixSpace n), A ∈ u ∧
      S.gaugeSplitExp (ψ A) = A ∧ ‖Q A‖ < δ ∧ ContDiffAt ℝ ω log A :=
    (show ∀ᶠ A in 𝓝 (1 : GaugeMatrixSpace n), A ∈ u from hu).and
      (hInv.and (hBall.and hDiff))
  obtain ⟨r, hr, hAll'⟩ := Metric.mem_nhds_iff.mp hAll
  refine ⟨r, hr, L, log, ?_, hLip.mono (fun A hA => (hAll' hA).1), hLog₀, ?_⟩
  · intro A hA
    exact (hAll' hA).2.2.2.contDiffWithinAt
  intro g hg
  let A := S.matrixOf g
  let k := S.gaugeExpElement (log A)
  have hK : S.matrixOf k = NormedSpace.exp (P (ψ A)) :=
    S.coe_gaugeExpElement (log A)
  have hA : S.matrixOf k * NormedSpace.exp (Q A) = A := by
    rw [hK]
    exact (hAll' hg).2.1
  have hQK : S.iotaLeftInverse (Q A) = 0 := by
    dsimp only [Q, P, gaugeLieProjection, ContinuousLinearMap.comp_apply]
    rw [map_sub]
    change S.iotaLeftInverse (ψ A) - S.iotaLeftInverse (S.ι (S.iotaLeftInverse (ψ A))) = 0
    rw [S.iotaLeftInverse_iota, sub_self]
  have hQG : NormedSpace.exp (Q A) ∈ range S.matrixOf := by
    refine ⟨k⁻¹ * g, ?_⟩
    have hinv : S.matrixOf k⁻¹ * S.matrixOf k = 1 := by
      rw [← S.matrixOf_mul, inv_mul_cancel, S.matrixOf_one]
    calc
      S.matrixOf (k⁻¹ * g) = S.matrixOf k⁻¹ * A := S.matrixOf_mul _ _
      _ = S.matrixOf k⁻¹ * (S.matrixOf k * NormedSpace.exp (Q A)) :=
        congrArg (fun X => S.matrixOf k⁻¹ * X) hA.symm
      _ = NormedSpace.exp (Q A) := by rw [← mul_assoc, hinv, one_mul]
  have hQzero := hTrans (Q A) (hAll' hg).2.2.1 hQK hQG
  rw [hQzero, NormedSpace.exp_zero, mul_one] at hA
  exact (S.coe_gaugeExpElement (log A)).symm.trans hA

/-- The closed compact matrix gauge group has a local Lie-algebra logarithm
near the identity in the matrix operator norm. -/
theorem exists_analytic_gaugeLocalLog :
    ∃ r : ℝ, 0 < r ∧ ∃ L : ℝ≥0, ∃ log : GaugeMatrixSpace n → 𝔤,
      ContDiffOn ℝ ω log (Metric.ball 1 r) ∧ LipschitzOnWith L log (Metric.ball 1 r) ∧
        log 1 = 0 ∧ ∀ g : S.G, S.matrixOf g ∈ Metric.ball 1 r →
          S.gaugeExpMatrix (log (S.matrixOf g)) = S.matrixOf g := by
  obtain ⟨δ, hδ, hTrans⟩ := S.exists_radius_eq_zero_of_exp_mem_range_of_iotaLeftInverse_eq_zero
  exact S.exists_analytic_gaugeLocalLog_of_noSmallTransverse hδ hTrans

/-- The local inverse of the split exponential is twice continuously differentiable. -/
theorem exists_contDiffAt_gaugeSplitExp_inverse :
    ∃ ψ : GaugeMatrixSpace n → GaugeMatrixSpace n, ContDiffAt ℝ 2 ψ 1 ∧ ψ 1 = 0 ∧
      ∀ᶠ A in 𝓝 (1 : GaugeMatrixSpace n), S.gaugeSplitExp (ψ A) = A := by
  obtain ⟨ψ, hψ, hzero, hInv⟩ := S.exists_analyticAt_gaugeSplitExp_inverse
  exact ⟨ψ, hψ.of_le (by simp), hzero, hInv⟩

/-- The local gauge logarithm is twice continuously differentiable under the
transverse-exponential condition. -/
theorem exists_gaugeLocalLog_of_noSmallTransverse
    {δ : ℝ} (hδ : 0 < δ)
    (hTrans : ∀ Y : GaugeMatrixSpace n, ‖Y‖ < δ → S.iotaLeftInverse Y = 0 →
      NormedSpace.exp Y ∈ range S.matrixOf → Y = 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ L : ℝ≥0, ∃ log : GaugeMatrixSpace n → 𝔤,
      ContDiffOn ℝ 2 log (Metric.ball 1 r) ∧ LipschitzOnWith L log (Metric.ball 1 r) ∧
        log 1 = 0 ∧ ∀ g : S.G, S.matrixOf g ∈ Metric.ball 1 r →
          S.gaugeExpMatrix (log (S.matrixOf g)) = S.matrixOf g := by
  obtain ⟨r, hr, L, log, hlog, hlip, hz, hExp⟩ :=
    S.exists_analytic_gaugeLocalLog_of_noSmallTransverse hδ hTrans
  exact ⟨r, hr, L, log, hlog.of_le (by simp), hlip, hz, hExp⟩

/-- The local gauge logarithm is twice continuously differentiable in the
operator-norm geometry. -/
theorem exists_gaugeLocalLog :
    ∃ r : ℝ, 0 < r ∧ ∃ L : ℝ≥0, ∃ log : GaugeMatrixSpace n → 𝔤,
      ContDiffOn ℝ 2 log (Metric.ball 1 r) ∧ LipschitzOnWith L log (Metric.ball 1 r) ∧
        log 1 = 0 ∧ ∀ g : S.G, S.matrixOf g ∈ Metric.ball 1 r →
          S.gaugeExpMatrix (log (S.matrixOf g)) = S.matrixOf g := by
  obtain ⟨r, hr, L, log, hlog, hlip, hz, hExp⟩ := S.exists_analytic_gaugeLocalLog
  exact ⟨r, hr, L, log, hlog.of_le (by simp), hlip, hz, hExp⟩

end YangMillsGlobal.YMHSetting

end LocalLogarithm

section MatrixNormComparison

namespace YangMillsGlobal

variable {n : ℕ}

section Operator
open scoped Matrix.Norms.Operator NNReal

/-- The matrix operator norm on `GaugeMatrixSpace n`, as a plain real function. -/
@[expose] noncomputable def gaugeOpNorm (X : GaugeMatrixSpace n) : ℝ := ‖X‖

theorem gaugeOpNorm_le_of_entry_bound (X : GaugeMatrixSpace n) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i j, ‖X i j‖ ≤ M) : gaugeOpNorm X ≤ n * M := by
  unfold gaugeOpNorm
  rw [Matrix.linfty_opNorm_def]
  have hle : (Finset.univ.sup fun i => ∑ j, ‖X i j‖₊) ≤ (n : ℝ≥0) * M.toNNReal := by
    refine Finset.sup_le fun i _ => ?_
    calc ∑ j, ‖X i j‖₊ ≤ ∑ _j : Fin n, M.toNNReal :=
          Finset.sum_le_sum fun j _ => by
            rw [← NNReal.coe_le_coe]
            simpa [Real.coe_toNNReal _ hM] using h i j
      _ = (n : ℝ≥0) * M.toNNReal := by simp
  calc _ ≤ (((n : ℝ≥0) * M.toNNReal : ℝ≥0) : ℝ) := NNReal.coe_le_coe.2 hle
    _ = n * M := by simp [Real.coe_toNNReal _ hM]

theorem ball_eq_gaugeOpNorm (r : ℝ) :
    Metric.ball (1 : GaugeMatrixSpace n) r = {A | gaugeOpNorm (A - 1) < r} := by
  ext A
  simp [Metric.mem_ball, dist_eq_norm, gaugeOpNorm]
end Operator

section Elementwise
open scoped Matrix.Norms.Elementwise

/-- Operator norm is bounded by a constant times the entrywise sup norm. -/
theorem exists_gaugeOpNorm_le_mul_norm :
    ∃ c : ℝ, 0 < c ∧ ∀ X : GaugeMatrixSpace n, gaugeOpNorm X ≤ c * ‖X‖ := by
  refine ⟨(n : ℝ) + 1, by positivity, fun X => ?_⟩
  have h := gaugeOpNorm_le_of_entry_bound X (norm_nonneg X)
    (fun i j => Matrix.norm_apply_le_norm X (i := i) (j := j))
  nlinarith [norm_nonneg X, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- Entrywise-norm balls around `A₀` sit inside operator-norm balls:
`‖A - A₀‖ < r / c → gaugeOpNorm (A - A₀) < r`. -/
theorem gaugeOpNorm_sub_lt_of_norm_sub_lt :
    ∃ c : ℝ, 0 < c ∧ ∀ (A₀ : GaugeMatrixSpace n) (r : ℝ), 0 < r →
      Metric.ball A₀ (r / c) ⊆ {A | gaugeOpNorm (A - A₀) < r} := by
  obtain ⟨c, hc, hX⟩ := exists_gaugeOpNorm_le_mul_norm (n := n)
  refine ⟨c, hc, fun A₀ r _ A hA => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, lt_div_iff₀ hc, mul_comm] at hA
  exact (hX (A - A₀)).trans_lt hA
end Elementwise

end YangMillsGlobal

end MatrixNormComparison


namespace YangMillsGlobal.YMHSetting

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

section OperatorLogCoordinates

open Set
open scoped Matrix.Norms.Operator NNReal ContDiff

noncomputable local instance gaugeLogCoordinateOperatorTopology {n : ℕ} :
    TopologicalSpace (GaugeMatrixSpace n) :=
  let m : MetricSpace (GaugeMatrixSpace n) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

private theorem exists_gaugeLocalLog_through_entries :
    ∃ r > (0 : ℝ), ∃ L : ℝ≥0, ∃ log : GaugeMatrixSpace n → 𝔤,
      ContDiffOn ℝ ω (fun A : Fin n → Fin n → ℝ => log (Matrix.of A))
        {A | gaugeOpNorm (Matrix.of A - 1) < r} ∧
      (∀ (A B : GaugeMatrixSpace n), gaugeOpNorm (A - 1) < r →
        gaugeOpNorm (B - 1) < r → ‖log A - log B‖ ≤ L * gaugeOpNorm (A - B)) ∧
      log 1 = 0 ∧ ∀ g : S.G, gaugeOpNorm (S.matrixOf g - 1) < r →
        S.gaugeExpMatrix (log (S.matrixOf g)) = S.matrixOf g := by
  obtain ⟨r, hr, L, log, hLog, hLip, hOne, hExp⟩ := S.exists_analytic_gaugeLocalLog
  let ofOp : (Fin n → Fin n → ℝ) →L[ℝ] GaugeMatrixSpace n :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have hBall (A : GaugeMatrixSpace n) (hA : gaugeOpNorm (A - 1) < r) :
      A ∈ Metric.ball (1 : GaugeMatrixSpace n) r := by
    rw [ball_eq_gaugeOpNorm]
    exact hA
  have hMaps : MapsTo ofOp {A | gaugeOpNorm (Matrix.of A - 1) < r}
      (Metric.ball (1 : GaugeMatrixSpace n) r) := by
    intro X hX
    change Matrix.of X ∈ Metric.ball (1 : GaugeMatrixSpace n) r
    exact hBall _ hX
  refine ⟨r, hr, L, log, hLog.comp ofOp.contDiff.contDiffOn hMaps, ?_, hOne, ?_⟩
  · intro A B hA hB
    simpa only [dist_eq_norm, gaugeOpNorm] using hLip.dist_le_mul A (hBall A hA) B (hBall B hB)
  · exact fun g hg => hExp g (hBall _ hg)

end OperatorLogCoordinates

section EntrywiseLogCoordinates

open Set
open scoped Matrix.Norms.Elementwise NNReal ContDiff

/-- The actual matrix gauge logarithm in the entrywise geometry used for Hölder
estimates, obtained from its operator-norm chart through the entry coordinates. -/
theorem exists_analytic_gaugeLocalLog_entrywise :
    ∃ r > (0 : ℝ), ∃ L : ℝ≥0, ∃ log : GaugeMatrixSpace n → 𝔤,
      ContDiffOn ℝ ω log (Metric.ball 1 r) ∧ LipschitzOnWith L log (Metric.ball 1 r) ∧
      log 1 = 0 ∧ ∀ g : S.G, S.matrixOf g ∈ Metric.ball 1 r →
        S.gaugeExpMatrix (log (S.matrixOf g)) = S.matrixOf g := by
  obtain ⟨r, hr, L, log, hC, hLip, hOne, hExp⟩ := S.exists_gaugeLocalLog_through_entries
  obtain ⟨c, hc, hCompare⟩ := exists_gaugeOpNorm_le_mul_norm (n := n)
  let toEntries : GaugeMatrixSpace n →L[ℝ] (Fin n → Fin n → ℝ) :=
    (Matrix.ofLinearEquiv ℝ).symm.toLinearMap.toContinuousLinearMap
  have hRound (A : GaugeMatrixSpace n) : Matrix.of (toEntries A) = A :=
    (Matrix.ofLinearEquiv ℝ : (Fin n → Fin n → ℝ) ≃ₗ[ℝ] GaugeMatrixSpace n).apply_symm_apply A
  have hIncl (A : GaugeMatrixSpace n) (hA : A ∈ Metric.ball (1 : GaugeMatrixSpace n) (r / c)) :
      gaugeOpNorm (A - 1) < r := by
    simp only [Metric.mem_ball, dist_eq_norm] at hA
    exact (hCompare (A - 1)).trans_lt
      ((mul_comm _ _).trans_lt ((lt_div_iff₀ hc).mp hA))
  have hMaps : MapsTo toEntries (Metric.ball (1 : GaugeMatrixSpace n) (r / c))
      {A | gaugeOpNorm (Matrix.of A - 1) < r} := by
    intro A hA
    change gaugeOpNorm (Matrix.of (toEntries A) - 1) < r
    rw [hRound]
    exact hIncl _ hA
  refine ⟨r / c, div_pos hr hc, L * c.toNNReal, log, ?_, ?_, hOne, ?_⟩
  · have hComp : (fun A => log (Matrix.of (toEntries A))) = log :=
      funext fun A => congrArg log (hRound A)
    have h := hC.comp toEntries.contDiff.contDiffOn hMaps
    change ContDiffOn ℝ ω (fun A => log (Matrix.of (toEntries A))) _ at h
    rw [hComp] at h
    exact h
  · refine LipschitzOnWith.of_dist_le_mul fun A hA B hB => ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mul, Real.coe_toNNReal _ hc.le]
    exact (hLip A B (hIncl A hA) (hIncl B hB)).trans
      ((mul_le_mul_of_nonneg_left (hCompare (A - B)) L.coe_nonneg).trans_eq (mul_assoc _ _ _).symm)
  · exact fun g hg => hExp g (hIncl _ hg)

end EntrywiseLogCoordinates

end YangMillsGlobal.YMHSetting

end
