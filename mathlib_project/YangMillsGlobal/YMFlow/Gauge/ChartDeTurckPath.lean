/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Gauge.MatrixGaugeAction
public import YangMillsGlobal.YMFlow.Gauge.ChartCovariance
public import YangMillsGlobal.YMFlow.Defs
public import YangMillsGlobal.Frozen.Setting.CovD
import YangMillsGlobal.Gauge.MatrixGaugeTangent
import YangMillsGlobal.InvNorm.GaugeInvariance
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.Heat.RoughCoefficientBounds
import YangMillsGlobal.YMFlow.TorusCalculus
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YangMillsGlobal.YMFlow.Gauge.ChartTrace
public import Mathlib.Topology.Order.ProjIcc
import YangMillsGlobal.YMFlow.Gauge.ChartSmoothBootstrap
import YangMillsGlobal.YMFlow.Gauge.ChartPointwiseForcing
import YangMillsGlobal.YMFlow.SlabCalculus
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The DeTurck path of a positive-time exponential chart

The time derivative of a gauge-transformed connection is the transformed
derivative minus the covariant gradient of the right Maurer–Cartan field.
The exponential chart heat equation then yields a DeTurck path with its
represented initial trace.
-/

public section

open Filter Set
open scoped Matrix.Norms.Elementwise ContDiff Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

noncomputable local instance chartDeTurckPathMatrixTopology {n : ℕ} :
    TopologicalSpace (GaugeMatrixSpace n) :=
  let m : MetricSpace (GaugeMatrixSpace n) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

namespace YMHSetting

variable (S : YMHSetting n 𝔤 V)

/-- Time right Maurer–Cartan field `W(t,x) = ι⁻¹((∂ₜg)g⁻¹)`: the logarithmic derivative of the
gauge in the time direction. -/
@[expose] noncomputable def gaugeTimeRightMaurerCartan (g : ℝ → Torus2 → S.G) (t : ℝ)
    (x : Torus2) : 𝔤 :=
  S.matrixRightLieOperator (gaugeMatrix S (g t)⁻¹ x) (deriv (fun r => gaugeMatrix S (g r) x) t)

private theorem hasDerivAt_timeCov_mul {F H : ℝ → GaugeMatrixSpace n}
    {F' H' : GaugeMatrixSpace n} {t : ℝ} (hF : HasDerivAt F F' t) (hH : HasDerivAt H H' t) :
    HasDerivAt (fun r => F r * H r) (F' * H t + F t * H') t := by
  simpa only [gaugeMatrixMulCLM_apply, Function.comp_def] using
    ((gaugeMatrixMulCLM (n := n)).hasFDerivAt.comp_hasDerivAt t hF).clm_apply hH

/-- Derivative of the inverse along any differentiable curve in `G`. -/
private theorem hasDerivAt_gaugeElement_inv (c : ℝ → S.G) {X : GaugeMatrixSpace n} {s : ℝ}
    (hc : HasDerivAt (fun r => ((c r).1 : GaugeMatrixSpace n)) X s) :
    HasDerivAt (fun r => (((c r)⁻¹).1 : GaugeMatrixSpace n))
      (-((((c s)⁻¹).1 : GaugeMatrixSpace n) * X * ((c s)⁻¹).1)) s := by
  let tr : GaugeMatrixSpace n →L[ℝ] GaugeMatrixSpace n :=
    (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap
  have hInv (r : ℝ) :
      (((c r)⁻¹).1 : GaugeMatrixSpace n) = ((c r).1 : GaugeMatrixSpace n).transpose :=
    S.gaugeMatrix_inv_eq_transpose (fun _ => c r) 0
  have hT : HasDerivAt (fun r => (((c r)⁻¹).1 : GaugeMatrixSpace n)) X.transpose s := by
    rw [show (fun r => (((c r)⁻¹).1 : GaugeMatrixSpace n)) =
      fun r => ((c r).1 : GaugeMatrixSpace n).transpose from funext hInv]
    exact tr.hasFDerivAt.comp_hasDerivAt s hc
  have hProd := hasDerivAt_timeCov_mul hT hc
  rw [show (fun r => (((c r)⁻¹).1 : GaugeMatrixSpace n) * ((c r).1 : GaugeMatrixSpace n)) =
      fun _ => 1 from funext fun r => congrArg Subtype.val (inv_mul_cancel (c r).1)] at hProd
  have hZero := hProd.unique (hasDerivAt_const s (1 : GaugeMatrixSpace n))
  have hMN : ((c s).1 : GaugeMatrixSpace n) * (((c s)⁻¹).1 : GaugeMatrixSpace n) = 1 :=
    congrArg Subtype.val (mul_inv_cancel (c s).1)
  refine hT.congr_deriv ?_
  calc X.transpose = X.transpose * (c s).1 * ((c s)⁻¹).1 := by rw [mul_assoc, hMN, mul_one]
    _ = (X.transpose * (c s).1 + ((c s)⁻¹).1 * X) * ((c s)⁻¹).1 -
          ((c s)⁻¹).1 * X * ((c s)⁻¹).1 := by rw [add_mul, add_sub_cancel_right]
    _ = _ := by rw [hZero, zero_mul, zero_sub]

private theorem differentiable_gaugeMatrix_inv_comp_of (k : Torus2 → S.G)
    (hk : Differentiable ℝ (gaugeMatrix S k ∘ torusProj)) :
    Differentiable ℝ (gaugeMatrix S k⁻¹ ∘ torusProj) := by
  rw [show gaugeMatrix S k⁻¹ ∘ torusProj = fun y => (gaugeMatrix S k (torusProj y)).transpose from
    funext fun y => S.gaugeMatrix_inv_eq_transpose k (torusProj y)]
  exact (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap
    |>.differentiable.comp hk

/-- Pointwise version of `torusPartial_gaugeMatrix_mul_inv_mem_range` (no `IsSmoothGauge`). -/
private theorem torusPartial_mul_inv_mem_range_of_differentiableAt (k : Torus2 → S.G)
    {y : Fin 2 → ℝ} (hd : DifferentiableAt ℝ (gaugeMatrix S k ∘ torusProj) y) (j : Fin 2) :
    torusPartial j (gaugeMatrix S k) (torusProj y) * gaugeMatrix S k⁻¹ (torusProj y) ∈
      LinearMap.range S.ι := by
  let c (s : ℝ) : S.G := k (torusProj (y + s • Pi.single j (1 : ℝ)))
  have hc : HasDerivAt (fun s => ((c s : Matrix.orthogonalGroup (Fin n) ℝ) :
      GaugeMatrixSpace n)) (torusPartial j (gaugeMatrix S k) (torusProj y)) 0 :=
    hasDerivAt_torusLine hd j
  simpa only [c, zero_smul, add_zero, gaugeMatrix, Pi.inv_apply] using
    S.mul_inv_mem_range_ι_of_hasDerivAt c hc

/-- A prescribed right logarithmic derivative identifies the Maurer–Cartan field. -/
theorem gaugeTimeRightMaurerCartan_eq_of_hasDerivAt {g : ℝ → Torus2 → S.G} {t : ℝ}
    {x : Torus2} {X : 𝔤}
    (h : HasDerivAt (fun r => gaugeMatrix S (g r) x) (S.ι X * gaugeMatrix S (g t) x) t) :
    S.gaugeTimeRightMaurerCartan g t x = X := by
  have hMN : gaugeMatrix S (g t) x * gaugeMatrix S (g t)⁻¹ x = 1 :=
    congrArg Subtype.val (mul_inv_cancel (g t x).1)
  rw [gaugeTimeRightMaurerCartan, h.deriv, matrixRightLieOperator_apply, mul_assoc, hMN,
    mul_one, iotaLeftInverse_iota]

/-- Time covariance of the matrix gauge action on connections. -/
theorem hasDerivAt_matrixGaugeActionConn_time {I : Set ℝ} {t : ℝ} (ht : t ∈ interior I)
    (g : ℝ → Torus2 → S.G)
    (hg : ContDiffOn ℝ 2
      (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1) (torusProj z.2)) (I ×ˢ univ))
    (U : ℝ → Torus2 → OneFormVal 𝔤) {x : Torus2} {U' : OneFormVal 𝔤}
    (hU : HasDerivAt (fun r => U r x) U' t) (j : Fin 2) :
    HasDerivAt (fun r => S.matrixGaugeActionConn (g r) (U r) x j)
      (S.matrixAdjointOperator (g t x) (U' j) -
        covD S.bracket (S.matrixGaugeActionConn (g t) (U t)) j
          (S.gaugeTimeRightMaurerCartan g t) x) t := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let f : ℝ × (Fin 2 → ℝ) → GaugeMatrixSpace n := fun z => gaugeMatrix S (g z.1) (torusProj z.2)
  have hfat (z : Fin 2 → ℝ) : ContDiffAt ℝ 2 f (t, z) :=
    (hg.mono (prod_mono interior_subset Subset.rfl)).contDiffAt
      ((isOpen_interior.prod isOpen_univ).mem_nhds ⟨ht, mem_univ z⟩)
  -- time velocity `v = ∂ₜG(t,·)` and its regularity
  let v : Torus2 → GaugeMatrixSpace n := fun x' => deriv (fun r => gaugeMatrix S (g r) x') t
  have htime (z : Fin 2 → ℝ) : HasDerivAt (fun r => gaugeMatrix S (g r) (torusProj z))
      (fderiv ℝ f (t, z) (1, 0)) t := by
    have hCurve : HasDerivAt (fun r : ℝ => (r, z)) ((1 : ℝ), (0 : Fin 2 → ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
    have hf : HasFDerivAt f (fderiv ℝ f (t, z)) (t, z) :=
      ((hfat z).differentiableAt (by norm_num)).hasFDerivAt
    change HasDerivAt (f ∘ fun r => (r, z)) (fderiv ℝ f (t, z) (1, 0)) t
    exact hf.comp_hasDerivAt t hCurve
  have hv : ∀ x', HasDerivAt (fun r => gaugeMatrix S (g r) x') (v x') t := by
    intro x'
    obtain ⟨z, rfl⟩ := torusProj_surjective x'
    exact (htime z).differentiableAt.hasDerivAt
  have hvdiff : Differentiable ℝ (v ∘ torusProj) := by
    rw [show v ∘ torusProj = fun z => fderiv ℝ f (t, z) (1, 0) from
      funext fun z => (htime z).deriv]
    intro z
    have hdf : DifferentiableAt ℝ (fderiv ℝ f) (t, z) :=
      ((hfat z).fderiv_right_succ (n := 1)).differentiableAt (by simp)
    exact (ContinuousLinearMap.apply ℝ (GaugeMatrixSpace n) ((1, 0) : ℝ × (Fin 2 → ℝ)))
      |>.differentiableAt.comp z
        (hdf.comp z (hasFDerivAt_prodMk_right (𝕜 := ℝ) t z).differentiableAt)
  -- spatial regularity of the slice `G(t,·)`
  have hGdiff : Differentiable ℝ (gaugeMatrix S (g t) ∘ torusProj) :=
    (contDiff_torus_slice (f := fun s => gaugeMatrix S (g s)) hg
      (interior_subset ht)).differentiable
      (by simp)
  have hNdiff := S.differentiable_gaugeMatrix_inv_comp_of (g t) hGdiff
  -- abbreviations at `(t, x)`
  set x := torusProj y with hx
  set M := gaugeMatrix S (g t) x
  set N := gaugeMatrix S (g t)⁻¹ x
  set P := torusPartial j (gaugeMatrix S (g t)) x
  set Q := torusPartial j v x
  have hNM : ∀ Z : GaugeMatrixSpace n, N * (M * Z) = Z := fun Z => by
    rw [← mul_assoc, show N * M = 1 from congrArg Subtype.val (inv_mul_cancel (g t x).1), one_mul]
  -- (1) the matrix form of the left side and its derivative
  have hUj : HasDerivAt (fun r => U r x j) (U' j) t :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).hasFDerivAt.comp_hasDerivAt t hU
  have hA : HasDerivAt (fun r => S.ι (U r x j)) (S.ι (U' j)) t :=
    S.ι.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hUj
  have hNt : HasDerivAt (fun r => gaugeMatrix S (g r)⁻¹ x) (-(N * v x * N)) t :=
    S.hasDerivAt_gaugeElement_inv (fun r => g r x) (hv x)
  have hP : HasDerivAt (fun r => torusPartial j (gaugeMatrix S (g r)) x) Q t :=
    hasDerivAt_torusPartial (u := fun s => gaugeMatrix S (g s)) ht hg hv x j
  have hD := (hasDerivAt_timeCov_mul (hasDerivAt_timeCov_mul (hv x) hA) hNt).sub
    (hasDerivAt_timeCov_mul hP hNt)
  have hfun : (fun r => S.matrixGaugeActionConn (g r) (U r) x j) = fun r =>
      S.iotaLeftInverse (gaugeMatrix S (g r) x * S.ι (U r x j) * gaugeMatrix S (g r)⁻¹ x -
        torusPartial j (gaugeMatrix S (g r)) x * gaugeMatrix S (g r)⁻¹ x) := by
    funext r
    simp only [matrixGaugeActionConn, PiLp.toLp_apply, map_sub]
    rfl
  rw [hfun]
  refine (S.iotaLeftInverse.hasFDerivAt.comp_hasDerivAt t hD).congr_deriv ?_
  -- (2) `∂_j W` through the coordinate line
  have hWdiff : Differentiable ℝ (S.gaugeTimeRightMaurerCartan g t ∘ torusProj) := fun z =>
    S.iotaLeftInverse.differentiableAt.comp z
      (((gaugeMatrixMulCLM (n := n)).differentiableAt.comp z (hvdiff z)).clm_apply (hNdiff z))
  let c (r : ℝ) : S.G := g t (torusProj (y + r • Pi.single j (1 : ℝ)))
  have hc : HasDerivAt (fun r => ((c r).1 : GaugeMatrixSpace n)) P 0 :=
    hasDerivAt_torusLine (hGdiff y) j
  have hNline := S.hasDerivAt_gaugeElement_inv c hc
  have hprod := hasDerivAt_timeCov_mul (hasDerivAt_torusLine (hvdiff y) j) hNline
  have hProduct : HasDerivAt (fun r : ℝ =>
      v (torusProj (y + r • Pi.single j 1)) *
        gaugeMatrix S (g t)⁻¹ (torusProj (y + r • Pi.single j 1)))
        (Q * N + v x * -(N * P * N)) 0 := by
    simpa only [c, Q, N, hx, zero_smul, add_zero, gaugeMatrix, Pi.inv_apply] using hprod
  have hdW : torusPartial j (S.gaugeTimeRightMaurerCartan g t) x =
      S.iotaLeftInverse (Q * N + v x * -(N * P * N)) := by
    have hWline := S.iotaLeftInverse.hasFDerivAt.comp_hasDerivAt 0 hProduct
    change HasDerivAt (fun r : ℝ =>
      S.gaugeTimeRightMaurerCartan g t (torusProj (y + r • Pi.single j 1))) _ 0 at hWline
    exact (hasDerivAt_torusLine (hWdiff y) j).unique hWline
  -- (3) ranges at the point and the ι-images
  have hιgU : S.ι (S.matrixGaugeActionConn (g t) (U t) x j) = M * S.ι (U t x j) * N - P * N := by
    simp only [matrixGaugeActionConn, PiLp.toLp_apply, map_sub, iota_matrixAdjointOperator,
      matrixRightLieOperator_apply]
    have hPN : P * N ∈ LinearMap.range S.ι :=
      S.torusPartial_mul_inv_mem_range_of_differentiableAt (g t) (hGdiff y) j
    change M * S.ι (U t x j) * N - S.ι (S.iotaLeftInverse (P * N)) = _
    rw [S.iota_iotaLeftInverse_of_mem_range hPN]
  have hιW : S.ι (S.gaugeTimeRightMaurerCartan g t x) = v x * N :=
    S.iota_iotaLeftInverse_of_mem_range
      (S.mul_inv_mem_range_ι_of_hasDerivAt (fun r => g r x) (hv x))
  have hbr : S.bracket (S.matrixGaugeActionConn (g t) (U t) x j)
      (S.gaugeTimeRightMaurerCartan g t x) =
      S.iotaLeftInverse ((M * S.ι (U t x j) * N - P * N) * (v x * N) -
        (v x * N) * (M * S.ι (U t x j) * N - P * N)) := by
    rw [← hιgU, ← hιW, ← S.ι_bracket, iotaLeftInverse_iota]
  have hAd : S.matrixAdjointOperator (g t x) (U' j) =
      S.iotaLeftInverse (M * S.ι (U' j) * N) := rfl
  -- (4) assemble: both sides are `ι⁻¹` of the same matrix
  rw [covD, hAd, hdW, hbr, ← map_add, ← map_sub]
  congr 1
  simp only [add_mul, mul_sub, sub_mul, mul_neg, mul_assoc, hNM]
  abel

end YMHSetting

namespace YMHSetting

variable (S : YMHSetting n 𝔤 V)

open scoped Matrix.Norms.Operator in
private theorem contDiff_gaugeExpMatrix_window_entry (i j : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : 𝔤 => S.gaugeExpMatrix u i j) :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff.comp S.contDiff_gaugeExpMatrix

omit [FiniteDimensional ℝ 𝔤] in
private theorem hasDerivAt_oneForm_of_components_window
    {f : ℝ → OneFormVal 𝔤} {f' : OneFormVal 𝔤} {r : ℝ}
    (hf : ∀ i : Fin 2, HasDerivAt (fun t => f t i) (f' i) r) :
    HasDerivAt f f' r := by
  have h : HasDerivAt (fun t i => f t i) (fun i => f' i) r := hasDerivAt_pi.mpr hf
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt r h

/-- A smooth exponential chart solving its heat equation sends the actual
Yang–Mills flow to a DeTurck flow on the same closed positive window. -/
theorem isDeTurckOn_of_gaugeExpChartHeat_window
    {a c : ℝ} (hac : a < c) {u : ℝ → Torus2 → 𝔤} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc a c) B)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      u z.1 (torusProj z.2)) (Icc a c ×ˢ univ))
    (hInv : ∀ t ∈ Ioo a c, ∀ x, (S.gaugeExpRightLogDifferential (u t x)).IsInvertible)
    (hHeat : ∀ t ∈ Ioo a c, ∀ x, HasDerivAt (fun s => u s x)
      (flatLap (u t) x + S.gaugeExpChartForcing (u t) (B t) x) t) :
    IsDeTurckOn S (Icc a c)
      (fun t => S.matrixGaugeActionConn (fun x => S.gaugeExpElement (u t x)) (B t)) := by
  let g (t : ℝ) (x : Torus2) := S.gaugeExpElement (u t x)
  let A (t : ℝ) := S.matrixGaugeActionConn (g t) (B t)
  have hSlice (t : ℝ) (ht : t ∈ Icc a c) : ContDiff ℝ (⊤ : ℕ∞) (u t ∘ torusProj) :=
    contDiff_torus_slice (f := u) hu ht
  have hA : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      A z.1 (torusProj z.2)) (Icc a c ×ˢ univ) := by
    refine (S.contDiffOn_gaugeExpChartConnection hac hu hB.1).congr ?_
    intro z hz
    rw [show A z.1 = S.gaugeExpChartConnection (u z.1) (B z.1) from
      S.matrixGaugeActionConn_gaugeExpElement_eq_chartConnection (hSlice z.1 hz.1) (B z.1)]
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      gaugeMatrix S (g z.1) (torusProj z.2)) (Icc a c ×ˢ univ) := by
    change ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      ((S.gaugeExpElement (u z.1 (torusProj z.2))).1 : GaugeMatrixSpace n)) (Icc a c ×ˢ univ)
    simp only [S.coe_gaugeExpElement]
    exact contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j =>
      (S.contDiff_gaugeExpMatrix_window_entry i j).comp_contDiffOn hu
  refine ⟨hA, ?_⟩
  intro t ht x
  have hti : t ∈ Ioo a c := by simpa only [interior_Icc] using ht
  have htc : t ∈ Icc a c := Ioo_subset_Icc_self hti
  have hBtime := hB.2 t ht x
  have hBs : ContDiff ℝ 2 (B t ∘ torusProj) :=
    (contDiff_torus_slice (f := B) hB.1 htc).of_le (by simp)
  have hgs : IsSmoothGauge S (g t) := S.isSmoothGauge_gaugeExpElement (hSlice t htc)
  have hW : S.gaugeTimeRightMaurerCartan g t = fun y => -divFlat (A t) y := by
    funext y
    exact S.gaugeTimeRightMaurerCartan_eq_of_hasDerivAt
      (S.hasDerivAt_gaugeExpElement_chartHeat_on hu hB.1 hInv hHeat t hti y)
  have hComponents (j : Fin 2) :
      HasDerivAt (fun s => A s x j) (deturckRhs S (A t) x j) t := by
    have h := S.hasDerivAt_matrixGaugeActionConn_time ht g (hg.of_le (by simp)) B hBtime j
    have hDiv := S.covDivCurvature_matrixGaugeActionConn (g t) hgs (B t) hBs x j
    have hNeg : covD S.bracket (A t) j (fun y => -divFlat (A t) y) x =
        -covD S.bracket (A t) j (divFlat (A t)) x := by
      simp only [covD, torusPartial, deriv.fun_neg, map_neg, neg_add]
    rw [hW, hNeg] at h
    refine h.congr_deriv ?_
    simp only [deturckRhs, PiLp.add_apply, PiLp.neg_apply, map_neg, sub_neg_eq_add]
    rw [hDiv]
  exact hasDerivAt_oneForm_of_components_window hComponents

/-- Smoothness and the DeTurck equation on positive closed windows pin down
the same DeTurck path on the full positive slab, including its terminal face. -/
theorem isDeTurckOn_Ioc_of_positive_closed_windows
    (S : YMHSetting n 𝔤 V) {T : ℝ} {A : ℝ → Torus2 → OneFormVal 𝔤}
    (hA : ∀ a : ℝ, 0 < a → a < T → IsDeTurckOn S (Icc a T) A) :
    IsDeTurckOn S (Ioc 0 T) A := by
  let P := Fin 2 → ℝ
  let U : Set (ℝ × P) := Ioc 0 T ×ˢ univ
  constructor
  · intro z hz
    let a := z.1 / 2
    have ha : 0 < a := half_pos hz.1.1
    have haz : a < z.1 := half_lt_self hz.1.1
    have haT : a < T := haz.trans_le hz.1.2
    have hNear : Icc a T ×ˢ (univ : Set P) ∈ 𝓝[U] z := by
      have htime : ∀ᶠ w : ℝ × P in 𝓝 z, a < w.1 :=
        continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds haz)
      filter_upwards [self_mem_nhdsWithin (s := U), htime.filter_mono nhdsWithin_le_nhds]
        with w hw hwa
      exact ⟨⟨hwa.le, hw.1.2⟩, mem_univ _⟩
    exact ((hA a ha haT).1 z ⟨⟨haz.le, hz.1.2⟩, mem_univ _⟩).mono_of_mem_nhdsWithin hNear
  · intro t ht x
    have ht' : t ∈ Ioo (0 : ℝ) T := by simpa only [interior_Ioc] using ht
    have ha : 0 < t / 2 := half_pos ht'.1
    have hat : t / 2 < t := half_lt_self ht'.1
    apply (hA (t / 2) ha (hat.trans ht'.2)).2 t _ x
    rw [interior_Icc]
    exact ⟨hat, ht'.2⟩


/-- The zero-start exponential chart yields a DeTurck path with the same
represented trace, a weighted value bound, and the forward gauge equation. -/
theorem exists_gaugeExpChartMild_deTurck_with_gaugeTrace
    {κ T : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hDF : ∃ C : ℝ, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ C)
    {W : ℝ → TestDual (OneFormVal 𝔤)} (hW : IsContNegHolderOn (-κ) (Icc 0 T) W)
    (hRep : ∀ t ∈ Ioc 0 T, IsRepresentedBy (W t) (B t)) :
    ∃ b ∈ Ioo κ (1 / 2), ∃ τ : Ioc (0 : ℝ) T,
      ∃ J : C(Icc (0 : ℝ) (τ : ℝ), torusC1Submodule 𝔤),
      ∃ f : C(Icc (0 : ℝ) (τ : ℝ), C(Torus2, 𝔤)),
      ∃ Z : ℝ → TestDual (OneFormVal 𝔤),
        J ⟨0, le_rfl, τ.property.1.le⟩ = 0 ∧ f ⟨0, le_rfl, τ.property.1.le⟩ = 0 ∧
        (∀ t : Icc (0 : ℝ) (τ : ℝ), J t = roughFlatJetDuhamel τ.property.1.le b f t) ∧
        IsContNegHolderOn (-κ) (Icc 0 (τ : ℝ)) Z ∧ Z 0 = W 0 ∧
        IsDeTurckOn S (Ioc 0 (τ : ℝ)) (fun t => S.matrixGaugeActionConn
          (fun x => S.gaugeExpElement
            ((J (projIcc (0 : ℝ) (τ : ℝ) τ.property.1.le t)).1.1 x)) (B t)) ∧
        (∀ t ∈ Ioc 0 (τ : ℝ), IsRepresentedBy (Z t) (S.matrixGaugeActionConn
          (fun x => S.gaugeExpElement
            ((J (projIcc (0 : ℝ) (τ : ℝ) τ.property.1.le t)).1.1 x)) (B t))) ∧
        (∀ t ∈ Ioc 0 (τ : ℝ), IsSmoothGauge S (fun x => S.gaugeExpElement
          ((J (projIcc (0 : ℝ) (τ : ℝ) τ.property.1.le t)).1.1 x))) ∧
        (∀ t ∈ Ioo 0 (τ : ℝ), ∀ x : Torus2, HasDerivAt
          (fun s => ((S.gaugeExpElement
            ((J (projIcc (0 : ℝ) (τ : ℝ) τ.property.1.le s)).1.1 x)).1 : GaugeMatrixSpace n))
          (S.ι (-divFlat (S.matrixGaugeActionConn (fun y => S.gaugeExpElement
              ((J (projIcc (0 : ℝ) (τ : ℝ) τ.property.1.le t)).1.1 y)) (B t)) x) *
            ((S.gaugeExpElement
              ((J (projIcc (0 : ℝ) (τ : ℝ) τ.property.1.le t)).1.1 x)).1 : GaugeMatrixSpace n)) t) ∧
        ∃ M₀ : ℝ, ∀ t ∈ Ioc 0 (τ : ℝ), ∀ x : Torus2, t ^ (κ / 2) *
          ‖S.matrixGaugeActionConn (fun y => S.gaugeExpElement
            ((J (projIcc (0 : ℝ) (τ : ℝ) τ.property.1.le t)).1.1 y)) (B t) x‖ ≤ M₀ := by
  obtain ⟨b, hb, τ, J, f, Z, hJ₀, hf₀, hJ, hZ, hZ₀, hAct⟩ :=
    S.exists_gaugeExpChartMild_with_gaugeTrace hκ hκ₁ hT hT₁ hB hDF hW hRep
  have hτ : (0 : ℝ) ≤ τ := τ.property.1.le
  have hτ₁ : (τ : ℝ) ≤ 1 := τ.property.2.trans hT₁
  have hb₁ : b < 1 := hb.2.trans (by norm_num)
  -- restrict the background to the chart's slab `Ioc 0 τ`
  have hsubτ : Ioc (0 : ℝ) τ ⊆ Ioc 0 T := Ioc_subset_Ioc_right τ.property.2
  have hBτ : IsYMFlowOn S (Ioc 0 (τ : ℝ)) B :=
    ⟨hB.1.mono (prod_mono hsubτ Subset.rfl), fun s hs x => hB.2 s (interior_mono hsubτ hs) x⟩
  have hForce : ∀ (t : Ioc (0 : ℝ) τ) x,
      let q : Icc (0 : ℝ) τ := ⟨t, t.2.1.le, t.2.2⟩
      (S.gaugeExpRightLogDifferential ((J q).1.1 x)).IsInvertible ∧
        roughHeatUnweight hτ b f t x = S.gaugeExpChartForcing (J q).1.1 (B t) x :=
    fun t x => (hAct t).2 x
  -- the restarted jet system and its first-jet partial paths
  have hSys := S.isPositiveJetMild_gaugeExpChartMild hτ hτ₁ hb₁ J f hJ hForce
  have hbg : HasTorusJetPaths 0
      (fun (t : Ioc (0 : ℝ) τ) x => (B t x, divFlat (B t) x)) :=
    hasTorusJetPaths_of_contDiffOn_Ioc (f := fun t x => (B t x, divFlat (B t) x)) 0
      (contDiffOn_gaugeChartBackground_Ioc hBτ.1)
  have hTow := IsPositiveJetMild.hasTorusJetPaths 0 S.isOpen_gaugeExpChartPointwiseForce_domain
    S.contDiffOn_gaugeExpChartPointwiseForce _ _ hbg hSys
  obtain ⟨-, hPart⟩ := hasTorusJetPaths_succ_iff.mp hTow
  have hex (i : Fin 2) := hasTorusJetPaths_zero_iff.mp (hPart i)
  choose Wp hWp using hex
  have hWv (i : Fin 2) (t : Ioc (0 : ℝ) τ) :
      (Wp i t).1.1 = torusFirstJetPartialCLM i (positiveSlabRestrict J t) := by
    ext x
    rw [torusFirstJetPartialCLM_apply]
    exact hWp i t x
  have hfun (j : Fin 2) (v : torusC1Submodule 𝔤) :
      ⇑(torusFirstJetPartialCLM j v) = torusPartial j ⇑v.1.1 :=
    funext (torusFirstJetPartialCLM_apply v j)
  -- every closed window `[a, τ]` with `0 < a` is DeTurck
  have hWin : ∀ a : ℝ, 0 < a → a < (τ : ℝ) → IsDeTurckOn S (Icc a (τ : ℝ)) (fun t =>
      S.matrixGaugeActionConn
        (fun x => S.gaugeExpElement ((J (projIcc (0 : ℝ) (τ : ℝ) hτ t)).1.1 x)) (B t)) ∧
      ∀ t ∈ Ioo a (τ : ℝ), ∀ x : Torus2, HasDerivAt
        (fun s => ((S.gaugeExpElement ((J (projIcc (0 : ℝ) (τ : ℝ) hτ s)).1.1 x)).1 :
          GaugeMatrixSpace n))
        (S.ι (-divFlat (S.matrixGaugeActionConn (fun y => S.gaugeExpElement
            ((J (projIcc (0 : ℝ) (τ : ℝ) hτ t)).1.1 y)) (B t)) x) *
          ((S.gaugeExpElement ((J (projIcc (0 : ℝ) (τ : ℝ) hτ t)).1.1 x)).1 :
            GaugeMatrixSpace n)) t := by
    intro a ha haτ
    have hsub : Icc a (τ : ℝ) ⊆ Ioc 0 T :=
      fun s hs => ⟨ha.trans_le hs.1, hs.2.trans τ.property.2⟩
    have hBwin : IsYMFlowOn S (Icc a (τ : ℝ)) B :=
      ⟨hB.1.mono (prod_mono hsub Subset.rfl), fun s hs x => hB.2 s (interior_mono hsub hs) x⟩
    have hSmooth := S.contDiffOn_infty_gaugeExpChartMild_positive_slab hτ hτ₁ hb₁ hBτ J f hJ
      hForce ha haτ le_rfl
    have hInv : ∀ t ∈ Ioo a (τ : ℝ), ∀ x,
        (S.gaugeExpRightLogDifferential
          ((J (projIcc (0 : ℝ) (τ : ℝ) hτ t)).1.1 x)).IsInvertible := by
      intro t ht x
      have htI : t ∈ Ioc (0 : ℝ) τ := ⟨ha.trans ht.1, ht.2.le⟩
      rw [projIcc_of_mem hτ (Ioc_subset_Icc_self htI)]
      exact ((hAct ⟨t, htI⟩).2 x).1
    -- time derivative of the clamped window path, valued in `C(Torus2, 𝔤)`
    have hlen : (τ : ℝ) - a ≤ 1 := by linarith
    obtain ⟨F, hF, hDer⟩ := hSys.exists_window_derivative Wp hWv ha haτ.le le_rfl hlen
    let e : Icc a (τ : ℝ) → Ioc (0 : ℝ) τ := fun s => ⟨s, ha.trans_le s.2.1, s.2.2.trans le_rfl⟩
    have hval (s : ℝ) (hs : s ∈ Icc a (τ : ℝ)) :
        positiveSlabRestrict J (e (projIcc a (τ : ℝ) haτ.le s)) =
          J (projIcc (0 : ℝ) (τ : ℝ) hτ s) :=
      congrArg J (Subtype.ext (by
        change (projIcc a (τ : ℝ) haτ.le s : ℝ) = (projIcc (0 : ℝ) (τ : ℝ) hτ s : ℝ)
        rw [projIcc_of_mem haτ.le hs, projIcc_of_mem hτ ⟨ha.le.trans hs.1, hs.2⟩]))
    -- compatibility with the chart heat identity, pointwise on the torus
    have hHeat : ∀ t ∈ Ioo a (τ : ℝ), ∀ x,
        HasDerivAt (fun s => (J (projIcc (0 : ℝ) (τ : ℝ) hτ s)).1.1 x)
        (flatLap ⇑(J (projIcc (0 : ℝ) (τ : ℝ) hτ t)).1.1 x +
          S.gaugeExpChartForcing ⇑(J (projIcc (0 : ℝ) (τ : ℝ) hτ t)).1.1 (B t) x) t := by
      intro t ht x
      have htτ : t ∈ Icc (0 : ℝ) τ := ⟨ha.le.trans ht.1.le, ht.2.le⟩
      let q : Icc a (τ : ℝ) := ⟨t, Ioo_subset_Icc_self ht⟩
      have hV := (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt t
        ((hDer q).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      have hq' : positiveSlabRestrict J (e q) = J (projIcc (0 : ℝ) (τ : ℝ) hτ t) :=
        congrArg J (Subtype.ext (by
          change t = (projIcc (0 : ℝ) (τ : ℝ) hτ t : ℝ)
          rw [projIcc_of_mem hτ htτ]))
      have hLapEq : (∑ j, torusFirstJetPartialCLM j (Wp j (e q))) x =
          flatLap ⇑(positiveSlabRestrict J (e q)).1.1 x := by
        simp only [ContinuousMap.sum_apply, torusFirstJetPartialCLM_apply, hWv, hfun, flatLap]
      have hFEq : F q x = S.gaugeExpChartForcing (positiveSlabRestrict J (e q)).1.1 (B t) x := by
        rw [hF q x]
        exact S.gaugeExpChartPointwiseForce_eq (positiveSlabRestrict J (e q)) (B t) x
      have hDval : (ContinuousMap.evalCLM ℝ x)
            ((∑ j, torusFirstJetPartialCLM j (Wp j (e q))) + F q) =
          flatLap ⇑(J (projIcc (0 : ℝ) (τ : ℝ) hτ t)).1.1 x +
            S.gaugeExpChartForcing ⇑(J (projIcc (0 : ℝ) (τ : ℝ) hτ t)).1.1 (B t) x := by
        rw [← hq', ContinuousMap.evalCLM_apply, ContinuousMap.add_apply, hLapEq, hFEq]
      refine (hV.congr_of_eventuallyEq ?_).congr_deriv hDval
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      exact congrArg (fun p : torusC1Submodule 𝔤 => p.1.1 x) (hval s hs).symm
    exact ⟨S.isDeTurckOn_of_gaugeExpChartHeat_window
        (u := fun t => ⇑(J (projIcc (0 : ℝ) (τ : ℝ) hτ t)).1.1) haτ hBwin hSmooth hInv hHeat,
      fun t ht x => S.hasDerivAt_gaugeExpElement_chartHeat_on
        (u := fun t => ⇑(J (projIcc (0 : ℝ) (τ : ℝ) hτ t)).1.1) hSmooth hBwin.1 hInv hHeat t ht x⟩
  have hSmoothGauge (t : ℝ) (ht : t ∈ Ioc 0 (τ : ℝ)) :
      IsSmoothGauge S (fun x => S.gaugeExpElement
        ((J (projIcc (0 : ℝ) (τ : ℝ) hτ t)).1.1 x)) := by
    rw [projIcc_of_mem hτ (Ioc_subset_Icc_self ht)]
    exact S.isSmoothGauge_gaugeExpElement
      (S.contDiff_infty_gaugeExpChartMild_positive hτ hτ₁ hb₁ hBτ J f hJ hForce ⟨t, ht⟩)
  -- the forward gauge equation on the open slab, from the window `[t/2, τ]`
  have hGauge := fun (t : ℝ) (ht : t ∈ Ioo 0 (τ : ℝ)) (x : Torus2) =>
    (hWin (t / 2) (half_pos ht.1) ((half_lt_self ht.1).trans ht.2)).2 t
      ⟨half_lt_self ht.1, ht.2⟩ x
  -- the value trace moves from the chart connection to the actual gauge action
  have hTrace : ∀ t ∈ Ioc 0 (τ : ℝ), IsRepresentedBy (Z t) (S.matrixGaugeActionConn
      (fun x => S.gaugeExpElement ((J (projIcc (0 : ℝ) (τ : ℝ) hτ t)).1.1 x)) (B t)) := by
    intro t ht
    have hq : projIcc 0 (τ : ℝ) hτ t = ⟨t, Ioc_subset_Icc_self ht⟩ :=
      projIcc_of_mem hτ (Ioc_subset_Icc_self ht)
    have hSlice : ContDiff ℝ ∞ ((J ⟨t, Ioc_subset_Icc_self ht⟩).1.1 ∘ torusProj) :=
      S.contDiff_infty_gaugeExpChartMild_positive hτ hτ₁ hb₁ hBτ J f hJ hForce ⟨t, ht⟩
    rw [hq, S.matrixGaugeActionConn_gaugeExpElement_eq_chartConnection hSlice (B t)]
    exact (hAct ⟨t, ht⟩).1
  -- weighted value bound: compactness of `J` plus the weighted bound on `B`
  have hValue : ∃ M₀ : ℝ, ∀ t ∈ Ioc 0 (τ : ℝ), ∀ x : Torus2, t ^ (κ / 2) *
      ‖S.matrixGaugeActionConn (fun y => S.gaugeExpElement
        ((J (projIcc (0 : ℝ) (τ : ℝ) hτ t)).1.1 y)) (B t) x‖ ≤ M₀ := by
    obtain ⟨MB, -, hVal⟩ := exists_weighted_norm_ymFlow hκ hT hB hDF
    let R := ‖J‖
    have hR : 0 ≤ R := norm_nonneg J
    let A := Metric.closedBall (0 : 𝔤) R
    have hA : IsCompact A := isCompact_closedBall _ _
    obtain ⟨P, hP⟩ := hA.exists_bound_of_continuousOn
      S.contDiff_gaugeExpAdjoint.continuous.continuousOn
    obtain ⟨K, hK⟩ := hA.exists_bound_of_continuousOn
      S.contDiff_gaugeExpRightLogDifferential.continuous.continuousOn
    let P₀ := max P 0
    let K₀ := max K 0
    have hP₀ : 0 ≤ P₀ := le_max_right _ _
    have hK₀ : 0 ≤ K₀ := le_max_right _ _
    refine ⟨2 * (P₀ * MB + K₀ * R), fun t ht x => ?_⟩
    have hq : projIcc 0 (τ : ℝ) hτ t = ⟨t, Ioc_subset_Icc_self ht⟩ :=
      projIcc_of_mem hτ (Ioc_subset_Icc_self ht)
    have hSlice : ContDiff ℝ ∞ ((J ⟨t, Ioc_subset_Icc_self ht⟩).1.1 ∘ torusProj) :=
      S.contDiff_infty_gaugeExpChartMild_positive hτ hτ₁ hb₁ hBτ J f hJ hForce ⟨t, ht⟩
    rw [hq, S.matrixGaugeActionConn_gaugeExpElement_eq_chartConnection hSlice (B t)]
    let q : Icc (0 : ℝ) τ := ⟨t, Ioc_subset_Icc_self ht⟩
    have hux : (J q).1.1 x ∈ A := by
      rw [show A = Metric.closedBall (0 : 𝔤) R from rfl, Metric.mem_closedBall, dist_zero_right]
      exact ((J q).1.1.norm_coe_le_norm x).trans ((le_max_left _ _).trans (J.norm_coe_le_norm q))
    have hJet (j : Fin 2) : ‖torusPartial j (J q).1.1 x‖ ≤ R := by
      rw [torusPartial_eq_torusC1Submodule_snd]
      have h := ((J q).1.2 x).le_opNorm (Pi.single j (1 : ℝ))
      simp only [Pi.norm_single, norm_one, mul_one] at h
      exact (h.trans (((J q).1.2.norm_coe_le_norm x).trans (le_max_right _ _))).trans
        (J.norm_coe_le_norm q)
    have hComponent (j : Fin 2) :
        ‖S.gaugeExpChartConnection (J q).1.1 (B t) x j‖ ≤ P₀ * ‖B t x‖ + K₀ * R := by
      change ‖S.gaugeExpAdjoint ((J q).1.1 x) (B t x j) -
        S.gaugeExpRightLogDifferential ((J q).1.1 x) (torusPartial j (J q).1.1 x)‖ ≤ _
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · exact ((S.gaugeExpAdjoint ((J q).1.1 x)).le_opNorm _).trans
          (mul_le_mul ((hP _ hux).trans (le_max_left _ _)) (PiLp.norm_apply_le (B t x) j)
            (norm_nonneg _) hP₀)
      · exact ((S.gaugeExpRightLogDifferential ((J q).1.1 x)).le_opNorm _).trans
          (mul_le_mul ((hK _ hux).trans (le_max_left _ _)) (hJet j) (norm_nonneg _) hK₀)
    have hA₂ : 0 ≤ P₀ * ‖B t x‖ + K₀ * R :=
      add_nonneg (mul_nonneg hP₀ (norm_nonneg _)) (mul_nonneg hK₀ hR)
    have hNorm : ‖S.gaugeExpChartConnection (J q).1.1 (B t) x‖ ≤
        2 * (P₀ * ‖B t x‖ + K₀ * R) := by
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two hA₂)).mp
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      have hsq (j : Fin 2) := pow_le_pow_left₀ (norm_nonneg _) (hComponent j) 2
      nlinarith only [hsq 0, hsq 1, sq_nonneg (P₀ * ‖B t x‖ + K₀ * R)]
    have hw₀ : 0 ≤ t ^ (κ / 2) := Real.rpow_nonneg ht.1.le _
    have hw : t ^ (κ / 2) ≤ 1 :=
      Real.rpow_le_one ht.1.le (ht.2.trans hτ₁) (div_nonneg hκ.le zero_le_two)
    have hBw : t ^ (κ / 2) * ‖B t x‖ ≤ MB := hVal t (hsubτ ht) x
    calc t ^ (κ / 2) * ‖S.gaugeExpChartConnection (J q).1.1 (B t) x‖
        ≤ t ^ (κ / 2) * (2 * (P₀ * ‖B t x‖ + K₀ * R)) := mul_le_mul_of_nonneg_left hNorm hw₀
      _ = 2 * (P₀ * (t ^ (κ / 2) * ‖B t x‖) + t ^ (κ / 2) * (K₀ * R)) := by ring
      _ ≤ 2 * (P₀ * MB + 1 * (K₀ * R)) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hBw hP₀)
          (mul_le_mul_of_nonneg_right hw (mul_nonneg hK₀ hR))) zero_le_two
      _ = 2 * (P₀ * MB + K₀ * R) := by ring
  exact ⟨b, hb, τ, J, f, Z, hJ₀, hf₀, hJ, hZ, hZ₀,
    S.isDeTurckOn_Ioc_of_positive_closed_windows fun a ha haτ => (hWin a ha haτ).1,
    hTrace, hSmoothGauge, hGauge, hValue⟩

end YMHSetting
end YangMillsGlobal

end
