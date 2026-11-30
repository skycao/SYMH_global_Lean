/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.Frozen.Analysis.NegHolderNorm
public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.Heat.IsPropagationFrom
public import YangMillsGlobal.Gauge.HiggsActionLimit
public import YangMillsGlobal.InvNorm.GaugeCovarianceHiggs
public import YangMillsGlobal.Heat.SourceDerivativeLpBound
public import YangMillsGlobal.YMFlow.RoughBackground
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Gauge.MatrixGaugeTangent
import YangMillsGlobal.Heat.CovariantDuhamelBounds
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.ScalarClosedSourceKernel
import YangMillsGlobal.Heat.SourceDerivativeDuhamelLpBound
import YangMillsGlobal.Heat.SourceDerivativeTimeWeight
import YangMillsGlobal.InvNorm.RelativeGaugeActionTrace
import YangMillsGlobal.InvNorm.RelativeGaugeChartInitial
import YangMillsGlobal.InvNorm.RelativeGaugeDeTurck
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.LocalTheory.CurvaturePointwise
import YangMillsGlobal.Prelim.CovariantCommutators
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Exponential
import YangMillsGlobal.InvNorm.GaugeLocalLog
import YangMillsGlobal.YMFlow.AdmissibleTimeScale
import YangMillsGlobal.YMFlow.Gauge.ExpChart
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantDuhamel
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel

/-!
# Gauge-paired scalar heat equation in the rough background

Internal helpers for `le:B-YMHFsmooth-heat-comparison` (`Yang-Mills_Global.tex` L6343–6365,
proof L6645–6698), first block `#absorb-and-differentiate`, L6646–6654. `B` is the smooth
background `Ā`, `u` the rough part `b`, `g` the recovery gauge with the witness's right equation
`∂ₜ g = g · ι(∇_B^j u_j)` (`eq:perturbed-YMHF-g-eqution`); the actual rough flow is
`S.matrixGaugeActionConn (g t) (B t + u t)`. None of these is a source-facing result.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace YangMillsGlobal.YMHSetting

section OperatorNorm

open scoped Matrix.Norms.Operator

private noncomputable local instance smoothHeatGaugeMatrixTopology {n : ℕ} :
    TopologicalSpace (GaugeMatrixSpace n) :=
  let m : MetricSpace (GaugeMatrixSpace n) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

/-- Entries of a matrix path differentiable in the operator-normed matrices, in the exact form
of the gauge equation exported by the actual witness. -/
theorem hasDerivAt_matrixEntry_of_gaugeDerivWithinAt {n : ℕ}
    {f : ℝ → GaugeMatrixSpace n} {v : GaugeMatrixSpace n} {J : Set ℝ} {t : ℝ}
    (h : @HasDerivWithinAt ℝ _ (GaugeMatrixSpace n)
      Matrix.linftyOpNormedAddCommGroup.toAddCommGroup Matrix.linftyOpNormedSpace.toModule
      (@UniformSpace.toTopologicalSpace _
        Matrix.linftyOpNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace) _
      f v J t)
    (hJ : J ∈ 𝓝 t) (i j : Fin n) :
    HasDerivAt (fun s => f s i j) (v i j) t := by
  let L : GaugeMatrixSpace n →L[ℝ] ℝ :=
    (Matrix.entryLinearMap ℝ ℝ i j).mkContinuous 1 fun A => by
      simpa only [Matrix.entryLinearMap_apply, one_mul] using
        Matrix.norm_apply_le_linfty_opNorm A i j
  exact L.hasFDerivAt.comp_hasDerivAt t (h.hasDerivAt hJ)

end OperatorNorm

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

/-- Internal (L6651–6652, `prelim:eq-linearization-5` in divergence form):
`Δ_{B+C} Ψ − (∇_B^j C_j) Ψ = Δ_B Ψ + 2∇_B^j(C_j Ψ) − 2(∇_B^j C_j) Ψ + C^j C_j Ψ`. -/
theorem covLap_add_sub_backgroundCovDivergence_eq_divergenceForm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {B C : Torus2 → OneFormVal 𝔤} (hB : ContDiff ℝ 1 (B ∘ torusProj))
    (hC : ContDiff ℝ 1 (C ∘ torusProj)) {Ψ : Torus2 → E} (hΨ : ContDiff ℝ 2 (Ψ ∘ torusProj))
    (x : Torus2) :
    covLap act (B + C) Ψ x - act (backgroundCovDivergence S B C x) (Ψ x) =
      covLap act B Ψ x + (2 : ℝ) • ∑ j : Fin 2, covD act B j (fun y => act (C y j) (Ψ y)) x
        - (2 : ℝ) • act (backgroundCovDivergence S B C x) (Ψ x)
        + ∑ j : Fin 2, act (C x j) (act (C x j) (Ψ x)) := by
  have hΨd : Differentiable ℝ (Ψ ∘ torusProj) := hΨ.differentiable (by norm_num)
  have hCj (j : Fin 2) : Differentiable ℝ ((fun y => C y j) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).differentiable.comp
      (hC.differentiable (by norm_num))
  have hL (j : Fin 2) : covD act B j (fun y => act (C y j) (Ψ y)) x =
      act (covD S.bracket B j (fun y => C y j) x) (Ψ x) + act (C x j) (covD act B j Ψ x) :=
    covD_act_apply S act hact B (hCj j) hΨd j x
  have hW : act (backgroundCovDivergence S B C x) (Ψ x) =
      ∑ j : Fin 2, act (covD S.bracket B j (fun y => C y j) x) (Ψ x) := by
    simp only [backgroundCovDivergence, map_sum, LinearMap.sum_apply]
  have hsum : (2 : ℝ) • ∑ j : Fin 2, covD act B j (fun y => act (C y j) (Ψ y)) x
      - (2 : ℝ) • act (backgroundCovDivergence S B C x) (Ψ x) =
        ∑ j : Fin 2, (2 : ℝ) • act (C x j) (covD act B j Ψ x) := by
    rw [hW, ← smul_sub, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hL j, add_sub_cancel_left]
  rw [covLap_add_connection_sub_act_backgroundCovDivergence S act hact hB hC hΨ x, ← hsum]
  abel

section GaugeDerivative

open scoped Matrix.Norms.Operator

private noncomputable local instance smoothHeatMatrixTopology {n : ℕ} :
    TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
  let m : MetricSpace (Matrix (Fin n) (Fin n) ℝ) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

private theorem hasDerivAt_matrix_of_entry_smoothHeat {f : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {f' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun s => f s i j) (f' i j) t) : HasDerivAt f f' t := by
  let φ : (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have hp : HasDerivAt (fun s => (fun i j => f s i j : Fin n → Fin n → ℝ))
      (fun i j => f' i j) t :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => h i j
  exact φ.hasFDerivAt.comp_hasDerivAt t hp

/-- Internal (L6647): `∂ₜ g = g · ι(W)` gives `∂ₜ ρ(g⁻¹) = −ρ_*(W) ρ(g⁻¹)`. -/
theorem hasDerivAt_representationOperator_gaugeInv {g : ℝ → Torus2 → S.G} {x : Torus2}
    {W : 𝔤} {J : Set ℝ} {t : ℝ} (hJ : J ∈ 𝓝 t)
    (hGauge : @HasDerivWithinAt ℝ _ (GaugeMatrixSpace n)
      Matrix.linftyOpNormedAddCommGroup.toAddCommGroup Matrix.linftyOpNormedSpace.toModule
      (@UniformSpace.toTopologicalSpace _
        Matrix.linftyOpNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace) _
      (fun s => S.matrixOf (g s x)) (S.matrixOf (g t x) * S.ι W) J t) :
    HasDerivAt (fun s => S.representationOperator (g s x)⁻¹)
      (-(S.ρStar W * S.representationOperator (g t x)⁻¹)) t := by
  have hG : ∀ i j, HasDerivAt (fun s => S.matrixOf (g s x) i j)
      ((S.matrixOf (g t x) * S.ι W) i j) t :=
    fun i j => hasDerivAt_matrixEntry_of_gaugeDerivWithinAt hGauge hJ i j
  have hR : HasDerivAt (fun s => S.representationOperator (g s x))
      (S.representationOperator (g t x) * S.ρStar W) t :=
    S.hasDerivAt_representationOperator_of_hasDerivAt (fun s => g s x) W
      (hasDerivAt_matrix_of_entry_smoothHeat (f := fun s => S.matrixOf (g s x))
        (f' := S.matrixOf (g t x) * S.ι W) hG)
  have hT : ∀ k : S.G, S.matrixOf k⁻¹ = (S.matrixOf k).transpose :=
    fun k => S.gaugeMatrix_inv_eq_transpose (fun _ => k) 0
  have hM : HasDerivAt (fun s => S.matrixOf (g s x)⁻¹)
      (S.matrixOf (g t x) * S.ι W).transpose t := by
    refine hasDerivAt_matrix_of_entry_smoothHeat (f := fun s => S.matrixOf (g s x)⁻¹)
      (f' := (S.matrixOf (g t x) * S.ι W).transpose) fun i j => ?_
    show HasDerivAt (fun s => S.matrixOf (g s x)⁻¹ i j)
      ((S.matrixOf (g t x) * S.ι W).transpose i j) t
    have hfun : (fun s => S.matrixOf (g s x)⁻¹ i j) = fun s => S.matrixOf (g s x) j i :=
      funext fun s => by rw [hT]; rfl
    rw [hfun, Matrix.transpose_apply]
    exact hG j i
  have hmem : (S.matrixOf (g t x) * S.ι W).transpose * S.matrixOf (g t x) ∈
      LinearMap.range S.ι := by
    have h0 := S.mul_inv_mem_range_ι_of_hasDerivAt (fun s => (g s x)⁻¹) hM
    simpa only [inv_inv, matrixOf] using h0
  obtain ⟨Y, hY⟩ := LinearMap.mem_range.mp hmem
  have hGM : S.matrixOf (g t x) * S.matrixOf (g t x)⁻¹ = 1 := by
    rw [← S.matrixOf_mul, mul_inv_cancel, S.matrixOf_one]
  have hMG : S.matrixOf (g t x)⁻¹ * S.matrixOf (g t x) = 1 := by
    rw [← S.matrixOf_mul, inv_mul_cancel, S.matrixOf_one]
  have hD : S.matrixOf (g t x)⁻¹ * S.ι (S.matrixAdjointOperator (g t x) Y) =
      (S.matrixOf (g t x) * S.ι W).transpose := by
    rw [S.iota_matrixAdjointOperator, hY]
    change S.matrixOf (g t x)⁻¹ * (S.matrixOf (g t x) *
        ((S.matrixOf (g t x) * S.ι W).transpose * S.matrixOf (g t x)) *
          S.matrixOf (g t x)⁻¹) = (S.matrixOf (g t x) * S.ι W).transpose
    rw [mul_assoc (S.matrixOf (g t x))
        ((S.matrixOf (g t x) * S.ι W).transpose * S.matrixOf (g t x)),
      mul_assoc ((S.matrixOf (g t x) * S.ι W).transpose), hGM, mul_one, ← mul_assoc, hMG,
      one_mul]
  have hMc : HasDerivAt (fun s => S.matrixOf (g s x)⁻¹)
      (S.matrixOf (g t x)⁻¹ * S.ι (S.matrixAdjointOperator (g t x) Y)) t :=
    hM.congr_deriv hD.symm
  have hRi : HasDerivAt (fun s => S.representationOperator (g s x)⁻¹)
      (S.representationOperator (g t x)⁻¹ * S.ρStar (S.matrixAdjointOperator (g t x) Y)) t :=
    S.hasDerivAt_representationOperator_of_hasDerivAt (fun s => (g s x)⁻¹)
      (S.matrixAdjointOperator (g t x) Y) hMc
  have hprod : HasDerivAt
      (fun s => S.representationOperator (g s x) * S.representationOperator (g s x)⁻¹)
      (S.representationOperator (g t x) * S.ρStar W * S.representationOperator (g t x)⁻¹ +
        S.representationOperator (g t x) *
          (S.representationOperator (g t x)⁻¹ *
            S.ρStar (S.matrixAdjointOperator (g t x) Y))) t :=
    hR.mul hRi
  have hconst : HasDerivAt
      (fun s => S.representationOperator (g s x) * S.representationOperator (g s x)⁻¹) 0 t := by
    have hfun : (fun s => S.representationOperator (g s x) *
        S.representationOperator (g s x)⁻¹) = fun _ => (1 : V →L[ℝ] V) :=
      funext fun s => by
        rw [← S.representationOperator_mul, mul_inv_cancel, S.representationOperator_one]
    rw [hfun]
    exact hasDerivAt_const t 1
  have h0 := hprod.unique hconst
  have hiR : S.representationOperator (g t x)⁻¹ * S.representationOperator (g t x) = 1 := by
    rw [← S.representationOperator_mul, inv_mul_cancel, S.representationOperator_one]
  have hb : S.representationOperator (g t x) *
      (S.representationOperator (g t x)⁻¹ * S.ρStar (S.matrixAdjointOperator (g t x) Y)) =
        -(S.representationOperator (g t x) * S.ρStar W *
          S.representationOperator (g t x)⁻¹) :=
    eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h0)
  refine hRi.congr_deriv ?_
  calc S.representationOperator (g t x)⁻¹ * S.ρStar (S.matrixAdjointOperator (g t x) Y)
      = (S.representationOperator (g t x)⁻¹ * S.representationOperator (g t x)) *
          (S.representationOperator (g t x)⁻¹ *
            S.ρStar (S.matrixAdjointOperator (g t x) Y)) := by rw [hiR, one_mul]
    _ = S.representationOperator (g t x)⁻¹ * (S.representationOperator (g t x) *
          (S.representationOperator (g t x)⁻¹ *
            S.ρStar (S.matrixAdjointOperator (g t x) Y))) := mul_assoc _ _ _
    _ = S.representationOperator (g t x)⁻¹ * -(S.representationOperator (g t x) *
          S.ρStar W * S.representationOperator (g t x)⁻¹) := by rw [hb]
    _ = -((S.representationOperator (g t x)⁻¹ * S.representationOperator (g t x)) *
          S.ρStar W * S.representationOperator (g t x)⁻¹) := by
        rw [mul_neg]; simp only [mul_assoc]
    _ = -(S.ρStar W * S.representationOperator (g t x)⁻¹) := by rw [hiR, one_mul]

/-- Internal (L6647): `∂ₜ (g⁻¹ • φ) = g⁻¹ • ∂ₜ φ − ρ_*(W)(g⁻¹ • φ)`. -/
theorem hasDerivAt_ρ_gaugeInv_apply {g : ℝ → Torus2 → S.G} {x : Torus2} {W : 𝔤}
    {J : Set ℝ} {t : ℝ} (hJ : J ∈ 𝓝 t)
    (hGauge : @HasDerivWithinAt ℝ _ (GaugeMatrixSpace n)
      Matrix.linftyOpNormedAddCommGroup.toAddCommGroup Matrix.linftyOpNormedSpace.toModule
      (@UniformSpace.toTopologicalSpace _
        Matrix.linftyOpNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace) _
      (fun s => S.matrixOf (g s x)) (S.matrixOf (g t x) * S.ι W) J t)
    {φ : ℝ → V} {v : V} (hφ : HasDerivAt φ v t) :
    HasDerivAt (fun s => S.ρ (g s x)⁻¹ (φ s))
      (S.ρ (g t x)⁻¹ v - S.ρStar W (S.ρ (g t x)⁻¹ (φ t))) t := by
  have h := (S.hasDerivAt_representationOperator_gaugeInv hJ hGauge).clm_apply hφ
  have h2 : HasDerivAt (fun s => S.representationOperator (g s x)⁻¹ (φ s))
      (S.ρ (g t x)⁻¹ v - S.ρStar W (S.ρ (g t x)⁻¹ (φ t))) t := by
    refine h.congr_deriv ?_
    simp only [neg_apply, mul_apply_eq_comp, representationOperator_apply]
    abel
  exact h2

end GaugeDerivative

/-- The inverse of a smooth gauge acting on a `C²` Higgs field has a `C²` lift. -/
theorem contDiff_ρ_gaugeInv_lift {k : Torus2 → S.G} (hk : IsSmoothGauge S k)
    {v : Torus2 → V} (hv : ContDiff ℝ 2 (v ∘ torusProj)) :
    ContDiff ℝ 2 ((fun y => S.ρ (k y)⁻¹ (v y)) ∘ torusProj) := by
  have hR := S.contDiff_representationOperator_of_isSmoothGauge (S.isSmoothGauge_inv hk)
  have h : ContDiff ℝ 2 (fun y => S.representationOperator (k⁻¹ (torusProj y))
      ((v ∘ torusProj) y)) := (hR.of_le (by simp)).clm_apply hv
  exact h

/-- Internal (L6646–6648): `φ̃ = g⁻¹ • φ` satisfies `∂ₜ φ̃ = Δ_{B+u} φ̃ − (∇_B^j u_j) φ̃`. -/
theorem hasDerivAt_gaugeInv_covHeat {B u : ℝ → Torus2 → OneFormVal 𝔤}
    {g : ℝ → Torus2 → S.G} {I J : Set ℝ} {φ : ℝ → Torus2 → V}
    (hφ : IsClassicalSolOn (fun s => covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
      (S.matrixGaugeActionConn (g s) (B s + u s))) I φ)
    {t : ℝ} (htI : t ∈ interior I) (hJ : J ∈ 𝓝 t) (hgt : IsSmoothGauge S (g t))
    (hBt : ContDiff ℝ 1 (B t ∘ torusProj)) (hut : ContDiff ℝ 1 (u t ∘ torusProj))
    (hGauge : ∀ x, @HasDerivWithinAt ℝ _ (GaugeMatrixSpace n)
      Matrix.linftyOpNormedAddCommGroup.toAddCommGroup Matrix.linftyOpNormedSpace.toModule
      (@UniformSpace.toTopologicalSpace _
        Matrix.linftyOpNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace) _
      (fun s => S.matrixOf (g s x))
      (S.matrixOf (g t x) * S.ι (backgroundCovDivergence S (B t) (u t) x)) J t)
    (x : Torus2) :
    HasDerivAt (fun s => S.ρ (g s x)⁻¹ (φ s x))
      (covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t + u t)
          (fun y => S.ρ (g t y)⁻¹ (φ t y)) x -
        S.ρStar (backgroundCovDivergence S (B t) (u t) x) (S.ρ (g t x)⁻¹ (φ t x))) t := by
  have hv : HasDerivAt (fun r => φ r x)
      (covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
        (S.matrixGaugeActionConn (g t) (B t + u t)) (φ t) x) t := hφ.2 t htI x
  have h := S.hasDerivAt_ρ_gaugeInv_apply hJ (hGauge x) hv
  have hφt : ContDiff ℝ 2 (φ t ∘ torusProj) :=
    (contDiff_torusLift_slice hφ.1 (interior_subset htI)).of_le (by simp)
  have hφ' := S.contDiff_ρ_gaugeInv_lift hgt hφt
  have hU : ContDiff ℝ 1 ((B t + u t) ∘ torusProj) := hBt.add hut
  have hcancel : (fun y => S.ρ (g t y) (S.ρ (g t y)⁻¹ (φ t y))) = φ t :=
    funext fun y => by
      change (S.ρ (g t y) * S.ρ (g t y)⁻¹) (φ t y) = φ t y
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
  have hc : covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
      (S.matrixGaugeActionConn (g t) (B t + u t)) (φ t) x =
        S.ρ (g t x) (covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t + u t)
          (fun y => S.ρ (g t y)⁻¹ (φ t y)) x) := by
    have h1 := S.covLap_ρStar_matrixGaugeActionConn (g t) hgt (B t + u t) hU hφ' x
    rwa [hcancel] at h1
  have hcov : S.ρ (g t x)⁻¹ (covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
      (S.matrixGaugeActionConn (g t) (B t + u t)) (φ t) x) =
        covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t + u t)
          (fun y => S.ρ (g t y)⁻¹ (φ t y)) x := by
    rw [hc]
    change (S.ρ (g t x)⁻¹ * S.ρ (g t x)) _ = _
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  exact h.congr_deriv (by rw [hcov])

/-- Internal (L6650–6654): `ψ = g⁻¹ • φ₁ − φ₂` solves the source's forced equation, the forcing
written in `φ̃₁ = ψ + φ₂`. -/
theorem hasDerivAt_gaugeInv_sub_background_forced {B u : ℝ → Torus2 → OneFormVal 𝔤}
    {g : ℝ → Torus2 → S.G} {I J : Set ℝ} {φ₁ φ₂ : ℝ → Torus2 → V}
    (hφ₁ : IsClassicalSolOn (fun s => covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
      (S.matrixGaugeActionConn (g s) (B s + u s))) I φ₁)
    (hφ₂ : IsClassicalSolOn (fun s => covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
      (B s)) I φ₂)
    {t : ℝ} (htI : t ∈ interior I) (hJ : J ∈ 𝓝 t) (hgt : IsSmoothGauge S (g t))
    (hBt : ContDiff ℝ 1 (B t ∘ torusProj)) (hut : ContDiff ℝ 1 (u t ∘ torusProj))
    (hGauge : ∀ x, @HasDerivWithinAt ℝ _ (GaugeMatrixSpace n)
      Matrix.linftyOpNormedAddCommGroup.toAddCommGroup Matrix.linftyOpNormedSpace.toModule
      (@UniformSpace.toTopologicalSpace _
        Matrix.linftyOpNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace) _
      (fun s => S.matrixOf (g s x))
      (S.matrixOf (g t x) * S.ι (backgroundCovDivergence S (B t) (u t) x)) J t)
    (x : Torus2) :
    HasDerivAt (fun s => S.ρ (g s x)⁻¹ (φ₁ s x) - φ₂ s x)
      (covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t)
          ((fun y => S.ρ (g t y)⁻¹ (φ₁ t y)) - φ₂ t) x
        + (2 : ℝ) • ∑ j : Fin 2, covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t) j
            (fun y => S.ρStar (u t y j) (S.ρ (g t y)⁻¹ (φ₁ t y))) x
        - (2 : ℝ) • S.ρStar (backgroundCovDivergence S (B t) (u t) x)
            (S.ρ (g t x)⁻¹ (φ₁ t x))
        + ∑ j : Fin 2, S.ρStar (u t x j) (S.ρStar (u t x j) (S.ρ (g t x)⁻¹ (φ₁ t x)))) t := by
  have h1 := S.hasDerivAt_gaugeInv_covHeat hφ₁ htI hJ hgt hBt hut hGauge x
  have h2 : HasDerivAt (fun s => φ₂ s x)
      (covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t) (φ₂ t) x) t :=
    hφ₂.2 t htI x
  have hφ₁t : ContDiff ℝ 2 (φ₁ t ∘ torusProj) :=
    (contDiff_torusLift_slice hφ₁.1 (interior_subset htI)).of_le (by simp)
  have hφ₂t : ContDiff ℝ 2 (φ₂ t ∘ torusProj) :=
    (contDiff_torusLift_slice hφ₂.1 (interior_subset htI)).of_le (by simp)
  have hφ' := S.contDiff_ρ_gaugeInv_lift hgt hφ₁t
  have hsub : covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t)
      ((fun y => S.ρ (g t y)⁻¹ (φ₁ t y)) - φ₂ t) x =
        covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t)
            (fun y => S.ρ (g t y)⁻¹ (φ₁ t y)) x -
          covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t) (φ₂ t) x :=
    congrFun (covLap_sub_of_contDiff ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
      hBt hφ' hφ₂t) x
  have hexp : covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t + u t)
      (fun y => S.ρ (g t y)⁻¹ (φ₁ t y)) x -
        S.ρStar (backgroundCovDivergence S (B t) (u t) x) (S.ρ (g t x)⁻¹ (φ₁ t x)) =
      covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t)
          (fun y => S.ρ (g t y)⁻¹ (φ₁ t y)) x
        + (2 : ℝ) • ∑ j : Fin 2, covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t) j
            (fun y => S.ρStar (u t y j) (S.ρ (g t y)⁻¹ (φ₁ t y))) x
        - (2 : ℝ) • S.ρStar (backgroundCovDivergence S (B t) (u t) x)
            (S.ρ (g t x)⁻¹ (φ₁ t x))
        + ∑ j : Fin 2, S.ρStar (u t x j) (S.ρStar (u t x j) (S.ρ (g t x)⁻¹ (φ₁ t x))) :=
    S.covLap_add_sub_backgroundCovDivergence_eq_divergenceForm
      ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) S.ρStar_act hBt hut hφ' x
  refine (h1.sub h2).congr_deriv ?_
  rw [hsub, hexp]
  abel

section RepresentationJoint

open scoped Matrix.Norms.Elementwise

private theorem representationOperator_gaugeExpElement_joint (Z : 𝔤) :
    S.representationOperator (S.gaugeExpElement Z) = NormedSpace.exp (S.ρStar Z) := by
  have h := S.ρ_exp Z 1 (S.gaugeExpElement Z)
    (by rw [one_smul]; exact S.coe_gaugeExpElement Z)
  rw [one_smul] at h
  exact h

/-- `ρ ∘ f` is smooth within `s` wherever the matrix field of `f` is. -/
theorem contDiffWithinAt_representationOperator_of_matrixOf
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → S.G} {s : Set E} {z₀ : E}
    (hf : ContDiffWithinAt ℝ (⊤ : ℕ∞) (fun z => S.matrixOf (f z)) s z₀) :
    ContDiffWithinAt ℝ (⊤ : ℕ∞) (fun z => S.representationOperator (f z)) s z₀ := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨r, hr, -, log, hlog, -, -, hExp⟩ := S.exists_analytic_gaugeLocalLog_entrywise
  have hexpV : ContDiff ℝ (⊤ : ℕ∞) (NormedSpace.exp : (V →L[ℝ] V) → (V →L[ℝ] V)) :=
    (show AnalyticOnNhd ℝ (NormedSpace.exp : (V →L[ℝ] V) → (V →L[ℝ] V)) Set.univ from
      fun x _ => NormedSpace.exp_analytic x).contDiff
  let k₀ : S.G := f z₀
  let M : E → GaugeMatrixSpace n := fun z => S.matrixOf (k₀⁻¹ * f z)
  have hM : ContDiffWithinAt ℝ (⊤ : ℕ∞) M s z₀ :=
    (LinearMap.mulLeft ℝ (S.matrixOf k₀⁻¹)).toContinuousLinearMap.contDiff.contDiffAt
      |>.comp_contDiffWithinAt z₀ hf
  have hM₀ : M z₀ = 1 := by
    change S.matrixOf (k₀⁻¹ * k₀) = 1
    rw [inv_mul_cancel, S.matrixOf_one]
  have hball : Metric.ball (1 : GaugeMatrixSpace n) r ∈ 𝓝 (M z₀) := by
    rw [hM₀]; exact Metric.ball_mem_nhds _ hr
  have hloc : ∀ z, M z ∈ Metric.ball (1 : GaugeMatrixSpace n) r →
      S.representationOperator (f z) =
        S.representationOperator k₀ * NormedSpace.exp (S.ρStar (log (M z))) := by
    intro z hz
    have hk : S.gaugeExpElement (log (M z)) = k₀⁻¹ * f z :=
      S.matrixOf_injective ((S.coe_gaugeExpElement _).trans (hExp (k₀⁻¹ * f z) hz))
    rw [← S.representationOperator_gaugeExpElement_joint, hk, ← S.representationOperator_mul,
      mul_inv_cancel_left]
  have heq : (fun z => S.representationOperator (f z)) =ᶠ[𝓝[s] z₀]
      fun z => S.representationOperator k₀ * NormedSpace.exp (S.ρStar (log (M z))) := by
    filter_upwards [hM.continuousWithinAt.preimage_mem_nhdsWithin hball] with z hz
    exact hloc z hz
  refine ContDiffWithinAt.congr_of_eventuallyEq ?_ heq
    (hloc z₀ (by rw [hM₀]; exact Metric.mem_ball_self hr))
  have hlogAt : ContDiffWithinAt ℝ (⊤ : ℕ∞) (fun z => log (M z)) s z₀ :=
    ((hlog.contDiffAt hball).of_le le_top).comp_contDiffWithinAt z₀ hM
  exact (contDiffWithinAt_const (c := S.representationOperator k₀)).mul
    (hexpV.contDiffAt.comp_contDiffWithinAt z₀
      (S.ρStar.toContinuousLinearMap.contDiff.contDiffAt.comp_contDiffWithinAt z₀ hlogAt))

theorem contDiffOn_representationOperator_of_matrixOf
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → S.G} {s : Set E}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S.matrixOf (f z)) s) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S.representationOperator (f z)) s :=
  fun z hz => S.contDiffWithinAt_representationOperator_of_matrixOf (hf z hz)

/-- Inverse = transpose, a continuous linear map of the matrix field. -/
theorem contDiffOn_matrixOf_inv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → S.G} {s : Set E}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S.matrixOf (f z)) s) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S.matrixOf (f z)⁻¹) s := by
  have hT : (fun z => S.matrixOf (f z)⁻¹) = fun z => (S.matrixOf (f z)).transpose :=
    funext fun z => S.gaugeMatrix_inv_eq_transpose (fun _ => f z) 0
  rw [hT]
  let tr : GaugeMatrixSpace n →L[ℝ] GaugeMatrixSpace n :=
    (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap
  exact tr.contDiff.comp_contDiffOn hf

/-- Joint smoothness of `ρ(g⁻¹)` on `I × ℝ²` from the witness's joint gauge smoothness. -/
theorem contDiffOn_representationOperator_gaugeInv_lift {g : ℝ → Torus2 → S.G} {I : Set ℝ}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1) (torusProj z.2))
      (I ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) =>
      S.representationOperator (g z.1 (torusProj z.2))⁻¹) (I ×ˢ univ) :=
  S.contDiffOn_representationOperator_of_matrixOf
    (f := fun z : ℝ × (Fin 2 → ℝ) => (g z.1 (torusProj z.2))⁻¹)
    (S.contDiffOn_matrixOf_inv (f := fun z : ℝ × (Fin 2 → ℝ) => g z.1 (torusProj z.2)) hg)

/-- Joint smoothness of `ρ(g⁻¹) φ` on `I × ℝ²`. -/
theorem contDiffOn_ρ_gaugeInv_apply_lift {g : ℝ → Torus2 → S.G} {I : Set ℝ}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1) (torusProj z.2))
      (I ×ˢ univ)) {φ : ℝ → Torus2 → V}
    (hφ : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) => φ q.1 (torusProj q.2)) (I ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) =>
      S.ρ (g q.1 (torusProj q.2))⁻¹ (φ q.1 (torusProj q.2))) (I ×ˢ univ) :=
  (S.contDiffOn_representationOperator_gaugeInv_lift hg).clm_apply hφ

/-- Pulling a Higgs field back by the moving gauge recovers the ungauged
initial datum in the negative Hölder topology (TeX L6650–6654). -/
theorem tendsto_negHolderNorm_gaugeInv_higgs_trace
    {ι : Type*} {l : Filter ι} {κ : ℝ} {g : Torus2 → S.G} {Φ Ψ : TestDual V}
    (hAct : IsGaugeActionHiggs S κ g Φ Ψ) (hΨ : Ψ ∈ negHolderSpace (-κ))
    (G : ι → Torus2 → S.G) (hGc : ∀ i,
      Continuous (fun x => S.representationOperator (G i x)⁻¹))
    (hG : Tendsto (fun i => holderNormLtOne (1 - κ) (gaugeMatrix S g - gaugeMatrix S (G i)))
      l (𝓝 0))
    (w : ι → C(Torus2, V)) (W : ι → TestDual V) (hW : ∀ i, IsRepresentedBy (W i) (w i))
    (hWlim : Tendsto (fun i => negHolderNorm (-κ) (W i - Ψ)) l (𝓝 0)) :
    Tendsto (fun i => negHolderNorm (-κ)
      (continuousFieldDual (mulContinuousField (fun x => S.representationOperator (G i x)⁻¹)
        (hGc i) (w i)) - Φ)) l (𝓝 0) := by
  have hκ : 0 < κ := by linarith [hAct.1.2.1]
  have hOne : IsHolderGauge S (1 - κ) (fun _ => 1) :=
    S.isHolderGauge_of_isSmoothGauge hAct.1.1 hAct.1.2.1 (by
      unfold IsSmoothGauge gaugeMatrix
      exact contDiff_const)
  have hOneAct := isGaugeActionHiggs_one S hOne hAct.2.1
  have hInv : IsGaugeActionHiggs S κ g⁻¹ Ψ Φ := by
    have hRel := S.isGaugeActionHiggs_relative hκ hAct hOneAct hΨ hAct.2.1
    change IsGaugeActionHiggs S κ (1 * g⁻¹) Ψ Φ at hRel
    rwa [one_mul] at hRel
  have hInvlim : Tendsto (fun i => holderNormLtOne (1 - κ)
      (gaugeMatrix S g⁻¹ - gaugeMatrix S (G i)⁻¹)) l (𝓝 0) := by
    refine hG.congr fun i => ?_
    have heq : gaugeMatrix S g⁻¹ - gaugeMatrix S (G i)⁻¹ =
        fun x => ((gaugeMatrix S g - gaugeMatrix S (G i)) x).transpose := by
      funext x
      simp only [Pi.sub_apply, S.gaugeMatrix_inv_eq_transpose, Matrix.transpose_sub]
    rw [heq, holderNormLtOne_matrix_transpose]
  exact tendsto_negHolderNorm_gaugeActionHiggs_of_tendsto S hInv (fun i => (G i)⁻¹) hGc hInvlim
    w W hW hWlim

/-- The two propagations with gauge-related initial values have a vanishing
negative Hölder difference after pulling the first one back by the moving
gauge. The witnesses retain the positive-time pointwise difference. -/
theorem exists_gaugeInv_higgs_difference_zeroTrace
    {κ T : ℝ} (hT : 0 < T) {g : ℝ → Torus2 → S.G} {Φ Ψ : TestDual V}
    (hAct : IsGaugeActionHiggs S κ (g 0) Φ Ψ)
    (hg : ∀ t ∈ Icc 0 T, IsHolderGauge S (1 - κ) (g t))
    (hG : Tendsto (fun t => holderNormLtOne (1 - κ)
      (gaugeMatrix S (g 0) - gaugeMatrix S (g t))) (𝓝[Icc 0 T] 0) (𝓝 0))
    {L₁ L₂ : ℝ → (Torus2 → V) → Torus2 → V} {φ₁ φ₂ : ℝ → Torus2 → V}
    (hφ₁ : IsPropagationFrom L₁ κ T Ψ φ₁) (hφ₂ : IsPropagationFrom L₂ κ T Φ φ₂) :
    ∃ u : ℝ → C(Torus2, V), ∃ U : ℝ → TestDual V,
      (∀ t ∈ Ioc 0 T, ∀ x, u t x = S.ρ (g t x)⁻¹ (φ₁ t x) - φ₂ t x) ∧
      (∀ t ∈ Ioc 0 T, IsRepresentedBy (U t) (u t)) ∧
      Tendsto (fun t => negHolderNorm (-κ) (U t)) (𝓝[>] 0) (𝓝 0) := by
  classical
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hκ : 0 < κ := by linarith [hAct.1.2.1]
  have hβ : 0 < 1 - κ := (by norm_num : (0 : ℝ) < 1 / 2).trans hAct.1.1
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  obtain ⟨W₁, hW₁, hW₁zero, hRep₁⟩ := hφ₁.2.1
  obtain ⟨W₂, hW₂, hW₂zero, hRep₂⟩ := hφ₂.2.1
  have hΨ : Ψ ∈ negHolderSpace (-κ) := hW₁zero ▸ hW₁.1 0 h0
  have hNear : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioc 0 T := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT)] with s hs hst
    exact ⟨hs, hst.le⟩
  have hFilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 T] 0 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (hNear.mono fun _ ht => Ioc_subset_Icc_self ht))
  let G (s : ℝ) := if s ∈ Ioc 0 T then g s else g 0
  have hGc (s : ℝ) : Continuous (fun x => S.representationOperator (G s x)⁻¹) := by
    have hGs : IsHolderGauge S (1 - κ) (G s) := by
      by_cases hs : s ∈ Ioc 0 T
      · simpa only [G, ite_eq_left hs] using hg s (Ioc_subset_Icc_self hs)
      · simpa only [G, ite_eq_right hs] using hg 0 h0
    obtain ⟨L, hL⟩ := S.exists_holderWith_representationOperator (S.isHolderGauge_inv hGs)
    exact hL.continuous (Real.toNNReal_pos.mpr hβ)
  have hGlim : Tendsto (fun s => holderNormLtOne (1 - κ)
      (gaugeMatrix S (g 0) - gaugeMatrix S (G s))) (𝓝[>] 0) (𝓝 0) := by
    apply (hG.mono_left hFilter).congr'
    filter_upwards [hNear] with s hs
    simp only [G, ite_eq_left hs]
  let f (φ : ℝ → Torus2 → V)
      (hφ : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => φ z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
      (s : ℝ) : C(Torus2, V) :=
    if hs : s ∈ Ioc 0 T then
      ⟨φ s, continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice hφ hs).continuous⟩
    else 0
  let w₁ := f φ₁ hφ₁.1.1
  let w₂ := f φ₂ hφ₂.1.1
  have hw₁ (s : ℝ) (hs : s ∈ Ioc 0 T) : ⇑(w₁ s) = φ₁ s := by
    simp only [w₁, f, dite_eq_left hs, ContinuousMap.coe_mk]
  have hw₂ (s : ℝ) (hs : s ∈ Ioc 0 T) : ⇑(w₂ s) = φ₂ s := by
    simp only [w₂, f, dite_eq_left hs, ContinuousMap.coe_mk]
  have hLim₁ : Tendsto (fun s => negHolderNorm (-κ) (continuousFieldDual (w₁ s) - Ψ))
      (𝓝[>] 0) (𝓝 0) := by
    have h := (hW₁.2 0 h0).mono_left hFilter
    rw [hW₁zero] at h
    apply h.congr'
    filter_upwards [hNear] with s hs
    have hRep : IsRepresentedBy (W₁ s) (w₁ s) := hw₁ s hs ▸ hRep₁ s hs
    rw [hRep.testDual_eq (isRepresentedBy_continuousFieldDual _)]
  have hLim₂ : Tendsto (fun s => negHolderNorm (-κ) (Φ - continuousFieldDual (w₂ s)))
      (𝓝[>] 0) (𝓝 0) := by
    have h := (hW₂.2 0 h0).mono_left hFilter
    rw [hW₂zero] at h
    apply h.congr'
    filter_upwards [hNear] with s hs
    have hRep : IsRepresentedBy (W₂ s) (w₂ s) := hw₂ s hs ▸ hRep₂ s hs
    rw [hRep.testDual_eq (isRepresentedBy_continuousFieldDual _),
      ← negHolderNorm_neg (-κ) (Φ - continuousFieldDual (w₂ s)), neg_sub]
  let v (s : ℝ) := mulContinuousField (fun x => S.representationOperator (G s x)⁻¹) (hGc s) (w₁ s)
  have hV : Tendsto (fun s => negHolderNorm (-κ) (continuousFieldDual (v s) - Φ))
      (𝓝[>] 0) (𝓝 0) :=
    S.tendsto_negHolderNorm_gaugeInv_higgs_trace hAct hΨ G hGc hGlim
      w₁ (fun s => continuousFieldDual (w₁ s)) (fun _ =>
        isRepresentedBy_continuousFieldDual _) hLim₁
  let u (s : ℝ) := v s - w₂ s
  refine ⟨u, fun s => continuousFieldDual (u s), ?_,
    fun s _ => isRepresentedBy_continuousFieldDual (u s), ?_⟩
  · intro s hs x
    change S.representationOperator (G s x)⁻¹ (w₁ s x) - w₂ s x = _
    rw [S.representationOperator_apply, show G s = g s by simp only [G, ite_eq_left hs],
      show w₁ s x = φ₁ s x from congrFun (hw₁ s hs) x,
      show w₂ s x = φ₂ s x from congrFun (hw₂ s hs) x]
  have hSum := hV.add hLim₂
  rw [zero_add] at hSum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum (fun _ => zero_le) ?_
  intro s
  have hSub : continuousFieldDual (u s) = continuousFieldDual (v s) - continuousFieldDual (w₂ s) :=
    (isRepresentedBy_continuousFieldDual (u s)).testDual_eq
      ((isRepresentedBy_continuousFieldDual (v s)).sub (isRepresentedBy_continuousFieldDual (w₂ s))
        (integrable_of_continuous_torus (v s).continuous) (integrable_of_continuous_torus
          (w₂ s).continuous))
  change negHolderNorm (-κ) (continuousFieldDual (u s)) ≤
    negHolderNorm (-κ) (continuousFieldDual (v s) - Φ) +
      negHolderNorm (-κ) (Φ - continuousFieldDual (w₂ s))
  rw [hSub]
  exact negHolderNorm_sub_triangle (neg_lt_zero.mpr hκ) (isDistribution_continuousFieldDual _)
    (isDistribution_continuousFieldDual _) hAct.2.1.1

end RepresentationJoint

open scoped Matrix.Norms.Elementwise in
/-- Internal (L6650–6654): `ψ = ρ(g⁻¹)φ₁ − φ₂` is a classical solution of the forced background
equation, forcing written in `ψ + φ₂`. -/
theorem isClassicalSolOn_gaugeInv_sub_background_forced
    {B u : ℝ → Torus2 → OneFormVal 𝔤} {g : ℝ → Torus2 → S.G} {I : Set ℝ}
    {φ₁ φ₂ : ℝ → Torus2 → V}
    (hφ₁ : IsClassicalSolOn (fun s => covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
      (S.matrixGaugeActionConn (g s) (B s + u s))) I φ₁)
    (hφ₂ : IsClassicalSolOn (fun s => covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
      (B s)) I φ₂)
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1) (torusProj z.2))
      (I ×ˢ univ))
    (hB : ∀ t ∈ interior I, ContDiff ℝ 1 (B t ∘ torusProj))
    (hu : ∀ t ∈ interior I, ContDiff ℝ 1 (u t ∘ torusProj))
    (hGauge : ∀ t ∈ interior I, ∀ x, @HasDerivWithinAt ℝ _ (GaugeMatrixSpace n)
      Matrix.linftyOpNormedAddCommGroup.toAddCommGroup Matrix.linftyOpNormedSpace.toModule
      (@UniformSpace.toTopologicalSpace _
        Matrix.linftyOpNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace) _
      (fun s => S.matrixOf (g s x))
      (S.matrixOf (g t x) * S.ι (backgroundCovDivergence S (B t) (u t) x)) I t) :
    IsClassicalSolOn (fun t w x =>
        covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t) w x
        + (2 : ℝ) • ∑ j : Fin 2, covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t) j
            (fun y => S.ρStar (u t y j) (w y + φ₂ t y)) x
        - (2 : ℝ) • S.ρStar (backgroundCovDivergence S (B t) (u t) x) (w x + φ₂ t x)
        + ∑ j : Fin 2, S.ρStar (u t x j) (S.ρStar (u t x j) (w x + φ₂ t x)))
      I (fun s => (fun y => S.ρ (g s y)⁻¹ (φ₁ s y)) - φ₂ s) := by
  refine ⟨(S.contDiffOn_ρ_gaugeInv_apply_lift hg hφ₁.1).sub hφ₂.1, fun t htI x => ?_⟩
  have hJ : I ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp htI
  have hgt : IsSmoothGauge S (g t) :=
    contDiff_torusLift_slice (f := fun s => gaugeMatrix S (g s)) hg (interior_subset htI)
  have h := S.hasDerivAt_gaugeInv_sub_background_forced hφ₁ hφ₂ htI hJ hgt
    (hB t htI) (hu t htI) (hGauge t htI) x
  refine h.congr_deriv ?_
  simp only [Pi.sub_apply, sub_add_cancel]

end YangMillsGlobal.YMHSetting

namespace YangMillsGlobal.Proofs

open MeasureTheory
open scoped ENNReal Interval

variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The scalar heat evolution from a vanishing negative Hölder trace on a
smooth background has a zero initial term in variation of constants. The
forcing may be singular at zero when its kernel integral is time-integrable. -/
theorem eq_scalarDuhamel_of_zero_negHolderTrace (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {κ b T : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2) (hb : 0 < b) (hbT : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {u : ℝ → C(Torus2, E)} {f : ℝ → Torus2 → E}
    (hu : IsClassicalSolOn (fun s φ y => covLap act (B s) φ y + f s y) (Ioc 0 b)
      (fun s x => u s x))
    (hf : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2))
      (Ioc 0 b ×ˢ univ))
    (U : ℝ → TestDual E) (hRep : ∀ s ∈ Ioc 0 b, IsRepresentedBy (U s) (u s))
    (hU : Tendsto (fun s => negHolderNorm (-κ) (U s)) (𝓝[>] 0) (𝓝 0))
    (x : Torus2) (hInt : IntervalIntegrable (fun s => ∫ y, p s y b x (f s y)) volume 0 b) :
    u b x = ∫ s in 0..b, ∫ y, p s y b x (f s y) := by
  let a := b / 2
  have ha : 0 < a := half_pos hb
  have hab : a < b := half_lt_self hb
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  obtain ⟨K, hK, hKp, _⟩ := exists_covHeatKernel_closed_source_joint act hskew ha hab hbT
    (hB.1.mono (prod_mono_left (Icc_subset_Icc_right hbT))) hp
  have hKx : ContDiffOn ℝ ∞
      (fun z : ℝ × (Fin 2 → ℝ) => K z.1 (torusProj z.2) (torusProj ξ))
      (Icc 0 a ×ˢ univ) :=
    hK.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      (fun z hz => ⟨hz.1, mem_univ _⟩)
  have hInitial := tendsto_integral_apply_of_negHolderTrace hκ hκ₂ ha
    (fun s y => K s y (torusProj ξ)) hKx u U
    (fun s hs => hRep s ⟨hs.1, hs.2.trans hab.le⟩) hU
  have hNear : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo 0 a := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)]
      with s hs hsa
    exact ⟨hs, hsa⟩
  have hZero : Tendsto (fun s => ∫ y, p s y b (torusProj ξ) (u s y)) (𝓝[>] 0) (𝓝 0) := by
    apply hInitial.congr'
    filter_upwards [hNear] with s hs
    exact integral_congr_ae (Eventually.of_forall fun y =>
      congrArg (fun A : E →L[ℝ] E => A (u s y)) (hKp s (Ioo_subset_Ioc_self hs) y (torusProj ξ)))
  have hTail : Tendsto (fun r => ∫ s in r..b, ∫ y, p s y b (torusProj ξ) (f s y))
      (𝓝[>] 0) (𝓝 (∫ s in 0..b, ∫ y, p s y b (torusProj ξ) (f s y))) := by
    have hPrim : ContinuousOn (fun r => ∫ s in r..b, ∫ y, p s y b (torusProj ξ) (f s y))
        (Icc 0 b) := by
      rw [← uIcc_of_le hb.le]
      apply intervalIntegral.continuousOn_primitive_interval_left
      rw [uIcc_of_le hb.le, IntegrableOn, ← restrict_Ioc_eq_restrict_Icc]
      exact hInt.1
    exact (hPrim 0 ⟨le_rfl, hb.le⟩).mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
        (hNear.mono fun s hs => ⟨hs.1.le, hs.2.le.trans hab.le⟩)))
  have hBpos : IsYMFlowOn S (Ioc 0 T) B := ⟨hB.1.mono (prod_mono_left Ioc_subset_Icc_self),
    fun t ht => hB.2 t (interior_mono Ioc_subset_Icc_self ht)⟩
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
    (by simpa only [zero_add] using hZero.add hTail) ?_
  filter_upwards [hNear] with r hr
  have hrb : r < b := hr.2.trans hab
  have hsub : Icc r b ⊆ Ioc 0 b := fun _ hs => ⟨hr.1.trans_le hs.1, hs.2⟩
  have hfc : ContinuousOn (fun z : ℝ × Torus2 => f z.1 z.2) (Icc r b ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let v (z : (Icc r b ×ˢ (univ : Set Torus2) : Set (ℝ × Torus2))) : Icc r b × Torus2 :=
      (⟨z.val.1, z.property.1⟩, z.val.2)
    have hv : Continuous v :=
      ((continuous_fst.comp continuous_subtype_val).subtype_mk fun z => z.property.1).prodMk
        (continuous_snd.comp continuous_subtype_val)
    exact (continuous_torusLift_slab (hf.mono (prod_mono_left hsub))).comp
      hv
  exact eq_integral_isCovHeatKernel_add_duhamel_of_isClassicalSolOn_act S act hskew
    hBpos hp hr.1 hrb hbT hfc
    ⟨hu.1.mono (prod_mono_left hsub), fun s hs => hu.2 s (interior_mono hsub hs)⟩ (torusProj ξ)

/-- The zeroth-order part of the scalar Higgs forcing is linear in the
perturbation's covariant gradient and quadratic in the perturbation itself
(TeX L6652–6668). -/
theorem norm_scalarHeat_background_forcing_le (S : YMHSetting n 𝔤 V)
    (B u : Torus2 → OneFormVal 𝔤) (x : Torus2) (w : V) {U D : ℝ}
    (hU : ‖u x‖ ≤ U) (hD : ∀ j : Fin 2, ‖covD S.bracket B j (fun y => u y j) x‖ ≤ D) :
    let R := ‖S.ρStar.toContinuousLinearMap‖
    ‖(-2 : ℝ) • S.ρStar (backgroundCovDivergence S B u x) w +
      ∑ j : Fin 2, S.ρStar (u x j) (S.ρStar (u x j) w)‖ ≤
      (4 * R * D + 2 * (R * U) ^ 2) * ‖w‖ := by
  let R := ‖S.ρStar.toContinuousLinearMap‖
  change _ ≤ (4 * R * D + 2 * (R * U) ^ 2) * ‖w‖
  have hR : 0 ≤ R := norm_nonneg _
  have hU₀ : 0 ≤ U := (norm_nonneg _).trans hU
  have hAct (X : 𝔤) (v : V) : ‖S.ρStar X v‖ ≤ (R * ‖X‖) * ‖v‖ :=
    ((S.ρStar X).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (S.ρStar.toContinuousLinearMap.le_opNorm X) (norm_nonneg _))
  have hDiv : ‖backgroundCovDivergence S B u x‖ ≤ 2 * D := by
    unfold backgroundCovDivergence
    calc
      _ ≤ ∑ j : Fin 2, ‖covD S.bracket B j (fun y => u y j) x‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 2, D := Finset.sum_le_sum fun j _ => hD j
      _ = _ := by simp [two_mul]
  have hLinear : ‖(-2 : ℝ) • S.ρStar (backgroundCovDivergence S B u x) w‖ ≤
      (4 * R * D) * ‖w‖ := by
    have hDivAct := (hAct (backgroundCovDivergence S B u x) w).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDiv hR) (norm_nonneg _))
    rw [norm_smul, Real.norm_eq_abs, show |(-2 : ℝ)| = 2 by norm_num]
    calc
      _ ≤ 2 * ((R * (2 * D)) * ‖w‖) := mul_le_mul_of_nonneg_left hDivAct (by norm_num)
      _ = _ := by ring
  have hAction (j : Fin 2) (v : V) : ‖S.ρStar (u x j) v‖ ≤ (R * U) * ‖v‖ :=
    (hAct (u x j) v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le (u x) j).trans hU) hR) (norm_nonneg _))
  have hSquare (j : Fin 2) : ‖S.ρStar (u x j) (S.ρStar (u x j) w)‖ ≤ (R * U) ^ 2 * ‖w‖ := by
    calc
      _ ≤ (R * U) * ‖S.ρStar (u x j) w‖ := hAction j _
      _ ≤ (R * U) * ((R * U) * ‖w‖) :=
        mul_le_mul_of_nonneg_left (hAction j w) (mul_nonneg hR hU₀)
      _ = _ := by ring
  have hQuadratic : ‖∑ j : Fin 2, S.ρStar (u x j) (S.ρStar (u x j) w)‖ ≤
      2 * ((R * U) ^ 2 * ‖w‖) := by
    calc
      _ ≤ ∑ j : Fin 2, ‖S.ρStar (u x j) (S.ρStar (u x j) w)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 2, (R * U) ^ 2 * ‖w‖ := Finset.sum_le_sum fun j _ => hSquare j
      _ = _ := by simp [two_mul]
  exact (norm_add_le _ _).trans ((add_le_add hLinear hQuadratic).trans_eq (by ring))

/-- The zeroth-order part of the pulled-back Higgs forcing in TeX L6652–6654. -/
@[expose] noncomputable def scalarHeat_lowerOrderForcing (S : YMHSetting n 𝔤 V)
    (B u : ℝ → Torus2 → OneFormVal 𝔤) (w : ℝ → Torus2 → V) (s : ℝ) (x : Torus2) : V :=
  (-2 : ℝ) • S.ρStar (backgroundCovDivergence S (B s) (u s) x) (w s x) +
    ∑ j : Fin 2, S.ρStar (u s x j) (S.ρStar (u s x j) (w s x))

/-- Time integration of the linear and quadratic terms in the pulled-back
Higgs forcing gives the two powers of the perturbation size in TeX L6656–6668. -/
theorem exists_norm_scalarHeat_lowerOrderDuhamel_le (S : YMHSetting n 𝔤 V)
    {α κ : ℝ} (hκ : κ < 1) (hακ : α + κ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
      IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
      0 < t → t ≤ T → ∀ {u : ℝ → Torus2 → OneFormVal 𝔤} {w : ℝ → Torus2 → V} {K M : ℝ},
      0 ≤ K → 0 ≤ M →
      (∀ s ∈ Ioo 0 t, ∀ y, ‖u s y‖ ≤ K * s ^ (-(κ / 2))) →
      (∀ s ∈ Ioo 0 t, ∀ y (j : Fin 2),
        ‖covD S.bracket (B s) j (fun z => u s z j) y‖ ≤ K * s ^ (-((1 + κ) / 2))) →
      (∀ s ∈ Ioo 0 t, ∀ y, ‖w s y‖ ≤ M * s ^ (-(α / 2))) →
      ContinuousOn (fun z : ℝ × Torus2 => scalarHeat_lowerOrderForcing S B u w z.1 z.2)
        (Ioo 0 t ×ˢ univ) →
      ∀ x : Torus2,
        IntervalIntegrable (fun s => ∫ y, p s y t x (scalarHeat_lowerOrderForcing S B u w s y))
          volume 0 t ∧
        t ^ (α / 2) * ‖∫ s in 0..t, ∫ y, p s y t x (scalarHeat_lowerOrderForcing S B u w s y)‖ ≤
          C * M * (K * t ^ ((1 - κ) / 2) + (K * t ^ ((1 - κ) / 2)) ^ 2) := by
  let P := (1 + κ + α) / 2
  let Q := κ + α / 2
  have hP : P < 1 := by dsimp [P]; linarith
  have hQ : Q < 1 := by dsimp [Q]; linarith
  obtain ⟨A, hA, hAt⟩ := exists_volterraPower_integral (a := 0) (b := P) (by norm_num) hP
  obtain ⟨D, hD, hDt⟩ := exists_volterraPower_integral (a := 0) (b := Q) (by norm_num) hQ
  let R := ‖S.ρStar.toContinuousLinearMap‖
  have hR : 0 ≤ R := norm_nonneg _
  let C := 1 + 4 * R * A + 2 * R ^ 2 * D
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro t T B hB p hp ht htT u w K M hK hM hU hDU hW hF x
  have ⟨hPA, hPVal⟩ := hAt t ht
  have ⟨hQD, hQVal⟩ := hDt t ht
  simp only [neg_zero, Real.rpow_zero, mul_one] at hPA hPVal hQD hQVal
  let major (s : ℝ) := (4 * R * K * M) * s ^ (-P) + (2 * R ^ 2 * K ^ 2 * M) * s ^ (-Q)
  have hMajor : IntervalIntegrable major volume 0 t :=
    (hPA.const_mul (4 * R * K * M)).add (hQD.const_mul (2 * R ^ 2 * K ^ 2 * M))
  have hPoint (s : ℝ) (hs : s ∈ Ioo 0 t) (y : Torus2) :
      ‖scalarHeat_lowerOrderForcing S B u w s y‖ ≤ major s := by
    have hp' : s ^ (-((1 + κ) / 2)) * s ^ (-(α / 2)) = s ^ (-P) := by
      rw [← Real.rpow_add hs.1]
      congr 1
      dsimp [P]
      ring
    have hq' : (s ^ (-(κ / 2))) ^ 2 * s ^ (-(α / 2)) = s ^ (-Q) := by
      rw [pow_two, ← Real.rpow_add hs.1, ← Real.rpow_add hs.1]
      congr 1
      dsimp [Q]
      ring
    have h0 := norm_scalarHeat_background_forcing_le S (B s) (u s) y (w s y)
      (hU s hs y) (hDU s hs y)
    change ‖scalarHeat_lowerOrderForcing S B u w s y‖ ≤
      (4 * R * (K * s ^ (-((1 + κ) / 2))) + 2 * (R * (K * s ^ (-(κ / 2)))) ^ 2) *
        ‖w s y‖ at h0
    calc
      _ ≤ _ := h0
      _ ≤ (4 * R * (K * s ^ (-((1 + κ) / 2))) + 2 * (R * (K * s ^ (-(κ / 2)))) ^ 2) *
          (M * s ^ (-(α / 2))) := by
        have hs₀ : 0 ≤ s := hs.1.le
        exact mul_le_mul_of_nonneg_left (hW s hs y) (by positivity)
      _ = (4 * R * K * M) * (s ^ (-((1 + κ) / 2)) * s ^ (-(α / 2))) +
          (2 * R ^ 2 * K ^ 2 * M) * ((s ^ (-(κ / 2))) ^ 2 * s ^ (-(α / 2))) := by ring
      _ = _ := by rw [hp', hq']
  obtain ⟨hInt, hNorm⟩ := intervalIntegrable_and_norm_intervalIntegral_scalarDuhamel_le S
    ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) S.inner_rhoStar_left hB hp ht.le htT hF
    hMajor hPoint x
  refine ⟨hInt, (mul_le_mul_of_nonneg_left hNorm (Real.rpow_nonneg ht.le _)).trans ?_⟩
  let z := t ^ ((1 - κ) / 2)
  have hz : 0 ≤ z := Real.rpow_nonneg ht.le _
  have hPowerP : t ^ (α / 2) * t ^ (1 - 0 - P) = z := by
    rw [← Real.rpow_add ht]
    dsimp [z, P]
    congr 1
    ring
  have hPowerQ : t ^ (α / 2) * t ^ (1 - 0 - Q) = z ^ 2 := by
    dsimp [z, Q]
    rw [← Real.rpow_add ht, pow_two, ← Real.rpow_add ht]
    congr 1
    ring
  have hRate : t ^ (α / 2) * (∫ s in 0..t, major s) =
      (4 * R * A) * M * (K * z) + (2 * R ^ 2 * D) * M * (K * z) ^ 2 := by
    dsimp only [major]
    rw [intervalIntegral.integral_add (hPA.const_mul _) (hQD.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hPVal, hQVal]
    rw [show t ^ (α / 2) * ((4 * R * K * M) * (A * t ^ (1 - 0 - P)) +
        (2 * R ^ 2 * K ^ 2 * M) * (D * t ^ (1 - 0 - Q))) =
        (4 * R * A) * M * (K * (t ^ (α / 2) * t ^ (1 - 0 - P))) +
          (2 * R ^ 2 * D) * M * (K ^ 2 * (t ^ (α / 2) * t ^ (1 - 0 - Q))) by ring,
      hPowerP, hPowerQ, mul_pow]
  have hRA : 0 ≤ 4 * R * A := by positivity
  have hRD : 0 ≤ 2 * R ^ 2 * D := by positivity
  have hCA : 4 * R * A ≤ C := by dsimp [C]; linarith
  have hCD : 2 * R ^ 2 * D ≤ C := by dsimp [C]; linarith
  rw [hRate]
  change _ ≤ C * M * (K * z + (K * z) ^ 2)
  rw [mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCA hM) (mul_nonneg hK hz))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCD hM) (sq_nonneg _))

/-- The real curvature factor of the derivative forcing on a closed smooth
background, as in TeX L6656–6668. -/
theorem sqrt_one_add_sourceCovariantGradientControlSq_le_curvNorm (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Icc 0 T) B → 0 < s → s < t → t ≤ T →
      Real.sqrt (1 + sourceCovariantGradientControlSq S act B s t) ≤
        C * (1 + (curvNorm S B (fun r => curvature S (B r)) 0 t 1).toReal) := by
  obtain ⟨C, hC, hctrl⟩ := schauderSourceGradientControl_le_curvNorm S act
  refine ⟨C, hC, ?_⟩
  intro T s t B hB hs hst htT
  have hBt : IsYMFlowOn S (Icc 0 t) B :=
    ⟨hB.1.mono (prod_mono_left (Icc_subset_Icc_right htT)),
      fun r hr => hB.2 r (interior_mono (Icc_subset_Icc_right htT) hr)⟩
  have hBpos : IsYMFlowOn S (Ioc 0 t) B :=
    ⟨hBt.1.mono (prod_mono_left Ioc_subset_Icc_self),
      fun r hr => hBt.2 r (interior_mono Ioc_subset_Icc_self hr)⟩
  let X := curvNorm S B (fun r => curvature S (B r)) 0 t 1
  have hX : X ≠ ⊤ :=
    ne_top_of_le_ne_top (curvNorm_ne_top_of_isYMFlowOn S (hs.trans hst) hBt)
      (curvNorm_mono_k S B (fun r => curvature S (B r)) 0 t (by decide : (1 : ℕ) ≤ 2))
  have hR : ENNReal.ofReal C * (1 + X) = ENNReal.ofReal (C * (1 + X.toReal)) := by
    rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,
      ENNReal.ofReal_one, ENNReal.ofReal_toReal hX]
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hC.le (add_nonneg zero_le_one ENNReal.toReal_nonneg))).mp
    ((hctrl hBpos hs hst le_rfl).trans_eq hR)

/-- Heat-kernel bound for the covariant divergence in the source variable.
Each direction uses the same positive-gap derivative estimate
(TeX L6652–6668). -/
theorem exists_eLpNorm_sum_sourceDerivative_integral_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ {h : Fin 2 → Torus2 → E},
      (∀ j, ContDiff ℝ 1 (h j ∘ torusProj)) → ∀ {q : ℝ≥0∞}, 1 ≤ q →
      eLpNorm (fun x => ∫ y, p s y t x (∑ j, covD act (B s) j (h j) y)) q volume ≤
        ENNReal.ofReal (C * Real.sqrt (1 + sourceCovariantGradientControlSq S act B s t) /
          Real.sqrt (min s (t - s))) * ∑ j, eLpNorm (h j) q volume := by
  obtain ⟨C, hC, hOne⟩ := exists_eLpNorm_sourceDerivative_integral_le
    (n := n) (𝔤 := 𝔤) (E := E) (V := V)
  refine ⟨C, hC, ?_⟩
  intro S act hact hskew s t T B hB p hp hs hst ht hone h hh q hq
  have hF : IsFundamentalSolOn (fun r => covLap act (B r)) T p := hp
  have hpair := continuous_fundamentalSol_spatial_pair_lp hF hs hst ht
  have hA : ContDiff ℝ 1 (B s ∘ torusProj) :=
    contDiff_torusLift_slice (hB.1.of_le (by simp)) ⟨hs, hst.le.trans ht⟩
  have hBc := continuous_of_continuous_comp_torusProj hA.continuous
  have hcov (j : Fin 2) : Continuous (covD act (B s) j (h j)) := by
    have huc := continuous_of_continuous_comp_torusProj (hh j).continuous
    have hAj := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).continuous.comp hBc
    have hEq : covD act (B s) j (h j) = fun x => torusPartial j (h j) x +
        act.toContinuousBilinearMap (B s x j) (h j x) := by
      funext x
      rw [covD, LinearMap.toContinuousBilinearMap_apply]
    rw [hEq]
    exact (continuous_torusPartial (hh j) j).add
      ((act.toContinuousBilinearMap.continuous.comp hAj).clm_apply huc)
  have hsplit : (fun x => ∫ y, p s y t x (∑ j, covD act (B s) j (h j) y)) =
      ∑ j, fun x => ∫ y, p s y t x (covD act (B s) j (h j) y) := by
    funext x
    rw [Finset.sum_apply]
    simp_rw [map_sum]
    exact integral_finsetSum _ fun j _ =>
      ((hpair.comp (continuous_id.prodMk continuous_const)).clm_apply (hcov j))
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [hsplit, Finset.mul_sum]
  exact (eLpNorm_sum_le hq).trans (Finset.sum_le_sum fun j _ =>
    hOne S act hact hskew hB hp hs hst ht hone j (hh j) hq)

private theorem norm_le_of_eLpNorm_top_le {f : Torus2 → E} (hf : Continuous f)
    {M : ℝ} (hM : 0 ≤ M) (hNorm : eLpNorm f ⊤ volume ≤ ENNReal.ofReal M) (x : Torus2) :
    ‖f x‖ ≤ M := by
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at hNorm
  have hClosed : IsClosed {y : Torus2 | ‖f y‖ ≤ M} := isClosed_le hf.norm continuous_const
  have hAE : {y : Torus2 | ‖f y‖ ≤ M} =ᵐ[(volume : Measure Torus2)] univ := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with y hy
    have h := hy.trans hNorm
    rw [← ofReal_norm] at h
    exact propext (iff_true_intro ((ENNReal.ofReal_le_ofReal_iff hM).mp h))
  have hy : x ∈ ({y : Torus2 | ‖f y‖ ≤ M} : Set Torus2) := by
    rw [(hClosed.ae_eq_univ_iff_eq).mp hAE]
    exact mem_univ _
  exact hy

/-- Time integration of one source covariant derivative in the scalar
comparison, with the time weights of TeX L6656–6668. -/
theorem exists_norm_scalarHeat_sourceDerivativeDuhamel_le {α κ : ℝ} (hακ : α + κ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 < t → t ≤ T → t ≤ 1 → ∀ (j : Fin 2) {u : ℝ → Torus2 → E} {M D : ℝ},
      0 ≤ M → 0 ≤ D →
      ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2)) (Ioc 0 t ×ˢ univ) →
      (∀ s ∈ Ioo 0 t, ∀ y, ‖u s y‖ ≤ M * s ^ (-((α + κ) / 2))) →
      (∀ s ∈ Ioo 0 t, sourceCovariantGradientControlSq S act B s t ≤ D) →
      ∀ x : Torus2,
        IntervalIntegrable (fun s => ∫ y, p s y t x (covD act (B s) j (u s) y)) volume 0 t ∧
        t ^ (α / 2) * ‖∫ s in 0..t, ∫ y, p s y t x (covD act (B s) j (u s) y)‖ ≤
          C * M * Real.sqrt (1 + D) * t ^ ((1 - κ) / 2) := by
  obtain ⟨C, hC, hSlice⟩ := exists_eLpNorm_sourceDerivative_integral_le
    (n := n) (𝔤 := 𝔤) (E := E) (V := V)
  obtain ⟨K, hK, hTime⟩ := exists_sourceTimeWeight_integral_le_mul hακ
  refine ⟨C * K, mul_pos hC hK, ?_⟩
  intro S act hLie hskew t T B hB p hp ht htT ht₁ j u M D hM hD hu hU hLoss x
  let F (s : ℝ) (z : Torus2) := ∫ y, p s y t z (covD act (B s) j (u s) y)
  let weight (s : ℝ) := s ^ (-((α + κ) / 2)) / Real.sqrt (min s (t - s))
  let factor := C * M * Real.sqrt (1 + D)
  have hfactor : 0 ≤ factor := by dsimp [factor]; positivity
  have hrows (a : ℝ) (ha : 0 < a) (hat : a < t) :
      Continuous (fun z : Ioo a t × Torus2 => F z.1 z.2) := by
    have hSlab : Icc a t ⊆ Ioc (0 : ℝ) T := fun _ hs => ⟨ha.trans_le hs.1, hs.2.trans htT⟩
    have hSmallSlab : Icc a t ⊆ Ioc (0 : ℝ) t := fun _ hs => ⟨ha.trans_le hs.1, hs.2⟩
    exact (continuous_and_bounded_integral_covHeatKernel_sourceDerivative act hskew ha.le hat htT
      (hB.1.mono (prod_mono_left hSlab)) (hu.mono (prod_mono_left hSmallSlab)) hp j).1
  have hFcont : ContinuousOn (fun s => F s x) (Ioo 0 t) := by
    apply continuousOn_of_locally_continuousOn
    intro s hs
    let a := s / 2
    have has : a < s := half_lt_self hs.1
    refine ⟨Ioo a t, isOpen_Ioo, ⟨has, hs.2⟩, ?_⟩
    suffices h : ContinuousOn (fun r => F r x) (Ioo a t) from h.mono inter_subset_right
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hrows a (half_pos hs.1) (has.trans hs.2)).comp (continuous_id.prodMk continuous_const)
  have hPoint (s : ℝ) (hs : s ∈ Ioo 0 t) : ‖F s x‖ ≤ factor * weight s := by
    let a := s / 2
    have has : a < s := half_lt_self hs.1
    have hFs : Continuous (F s) :=
      (hrows a (half_pos hs.1) (has.trans hs.2)).comp
        (continuous_const.prodMk continuous_id : Continuous (fun z : Torus2 =>
          ((⟨s, has, hs.2⟩ : Ioo a t), z)))
    have huSlice := contDiff_torusLift_slice hu (Ioo_subset_Ioc_self hs)
    have hUp : eLpNorm (u s) ⊤ volume ≤ ENNReal.ofReal (M * s ^ (-((α + κ) / 2))) := by
      have huc := continuous_of_continuous_comp_torusProj huSlice.continuous
      rw [eLpNorm_exponent_top huc.aestronglyMeasurable]
      refine eLpNormEssSup_le_of_ae_enorm_bound (ae_of_all _ fun y => ?_)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hU s hs y)
    have hBound := hSlice S act hLie hskew hB hp hs.1 hs.2 htT
      ((sub_le_self _ hs.1.le).trans ht₁) j huSlice (q := ⊤) le_top
    have hCoeff : 0 ≤ C * Real.sqrt (1 + sourceCovariantGradientControlSq S act B s t) /
        Real.sqrt (min s (t - s)) := by positivity
    have hLp : eLpNorm (F s) ⊤ volume ≤ ENNReal.ofReal (factor * weight s) := by
      refine hBound.trans ((mul_le_mul' le_rfl hUp).trans ?_)
      rw [← ENNReal.ofReal_mul hCoeff]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ C * Real.sqrt (1 + D) / Real.sqrt (min s (t - s)) *
            (M * s ^ (-((α + κ) / 2))) := by
          gcongr <;> first
          | exact hLoss s hs
          | exact mul_nonneg hM (Real.rpow_nonneg hs.1.le _)
        _ = _ := by dsimp [factor, weight]; ring
    exact norm_le_of_eLpNorm_top_le hFs
      (mul_nonneg hfactor (div_nonneg (Real.rpow_nonneg hs.1.le _) (Real.sqrt_nonneg _))) hLp x
  obtain ⟨hI, hW⟩ := hTime t ht
  change IntervalIntegrable weight volume 0 t at hI
  change t ^ (α / 2) * (∫ s in 0..t, weight s) ≤ K * t ^ ((1 - κ) / 2) at hW
  have hMajor := hI.const_mul factor
  have hAE : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc 0 t → ‖F s x‖ ≤ factor * weight s := by
    filter_upwards [Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)) (a := 0) (b := t)] with s hs hmem
    exact hPoint s ((Iff.of_eq hs).mpr hmem)
  have hFint : IntervalIntegrable (fun s => F s x) volume 0 t := by
    refine hMajor.mono_fun' ?_ ?_
    · rw [uIoc_of_le ht.le]
      rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))]
      exact hFcont.aestronglyMeasurable measurableSet_Ioo
    · rw [uIoc_of_le ht.le]
      exact (ae_restrict_iff' measurableSet_Ioc).2 hAE
  refine ⟨hFint, ?_⟩
  change t ^ (α / 2) * ‖∫ s in 0..t, F s x‖ ≤ _
  calc
    _ ≤ t ^ (α / 2) * (∫ s in 0..t, factor * weight s) :=
      mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le ht.le hAE hMajor)
        (Real.rpow_nonneg ht.le _)
    _ = factor * (t ^ (α / 2) * ∫ s in 0..t, weight s) := by
      rw [intervalIntegral.integral_const_mul, mul_left_comm]
    _ ≤ factor * (K * t ^ ((1 - κ) / 2)) := mul_le_mul_of_nonneg_left hW hfactor
    _ = _ := by dsimp [factor]; ring

end YangMillsGlobal.Proofs

end
