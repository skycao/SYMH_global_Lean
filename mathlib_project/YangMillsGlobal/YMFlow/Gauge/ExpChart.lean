/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Gauge.MatrixGaugeAction
import YangMillsGlobal.Gauge.MatrixGaugeTangent
import YangMillsGlobal.Gauge.MatrixRepresentation
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# The right logarithmic differential of the exponential gauge chart

The chart used for the identity-trace DeTurck gauge in TeX L6600–6617.
-/

public section

open scoped Matrix.Norms.Operator

namespace YangMillsGlobal.YMHSetting

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

/-- The exponential chart in the ambient matrix algebra. -/
@[expose] noncomputable def gaugeExpMatrix (Z : 𝔤) : GaugeMatrixSpace n :=
  NormedSpace.exp (S.ι Z)

private theorem existsUnique_gaugeExpMatrix (Z : 𝔤) :
    ∃! g : S.G, (g.1 : GaugeMatrixSpace n) = S.gaugeExpMatrix Z := by
  obtain ⟨g, hg, he⟩ := (S.mem_range_ι (S.ι Z)).mp ⟨Z, rfl⟩ 1
  refine ⟨⟨g, hg⟩, ?_, fun h hh => ?_⟩
  · simpa only [gaugeExpMatrix, one_smul] using he
  · apply Subtype.ext
    apply Subtype.ext
    exact hh.trans (by simpa only [gaugeExpMatrix, one_smul] using he.symm)

/-- The unique gauge element represented by the exponential chart matrix. -/
noncomputable def gaugeExpElement (Z : 𝔤) : S.G :=
  Classical.choose (S.existsUnique_gaugeExpMatrix Z).exists

theorem coe_gaugeExpElement (Z : 𝔤) :
    ((S.gaugeExpElement Z).1 : GaugeMatrixSpace n) = S.gaugeExpMatrix Z :=
  Classical.choose_spec (S.existsUnique_gaugeExpMatrix Z).exists

theorem gaugeExpElement_zero : S.gaugeExpElement 0 = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  exact (S.coe_gaugeExpElement 0).trans (by
    rw [gaugeExpMatrix, map_zero, NormedSpace.exp_zero]
    change (1 : GaugeMatrixSpace n) = S.matrixOf 1
    rw [S.matrixOf_one])

noncomputable local instance {n : ℕ} : TopologicalSpace (GaugeMatrixSpace n) :=
  let m : MetricSpace (GaugeMatrixSpace n) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

theorem coe_inv_gaugeExpElement (Z : 𝔤) :
    (((S.gaugeExpElement Z)⁻¹).1 : GaugeMatrixSpace n) = (S.gaugeExpMatrix Z).transpose := by
  calc
    _ = ((S.gaugeExpElement Z).1 : GaugeMatrixSpace n).transpose :=
      S.gaugeMatrix_inv_eq_transpose (fun _ => S.gaugeExpElement Z) 0
    _ = (S.gaugeExpMatrix Z).transpose := congrArg Matrix.transpose (S.coe_gaugeExpElement Z)

theorem contDiff_gaugeExpMatrix : ContDiff ℝ (⊤ : ℕ∞) S.gaugeExpMatrix := by
  have he : ContDiff ℝ (⊤ : ℕ∞) (NormedSpace.exp : GaugeMatrixSpace n → GaugeMatrixSpace n) :=
    (show AnalyticOnNhd ℝ (NormedSpace.exp : GaugeMatrixSpace n → GaugeMatrixSpace n) Set.univ from
      fun x _ => NormedSpace.exp_analytic x).contDiff
  exact he.comp S.ι.toContinuousLinearMap.contDiff

/-- Right logarithmic differential of the chart, expressed in the Lie algebra. -/
@[expose] noncomputable def gaugeExpRightLogDifferential (Z : 𝔤) : 𝔤 →L[ℝ] 𝔤 :=
  S.iotaLeftInverse.toLinearMap.toContinuousLinearMap.comp
    (((LinearMap.mul ℝ (GaugeMatrixSpace n)).toContinuousBilinearMap.flip
      (S.gaugeExpMatrix Z).transpose).comp
      (fderiv ℝ S.gaugeExpMatrix Z))

theorem contDiff_gaugeExpRightLogDifferential :
    ContDiff ℝ (⊤ : ℕ∞) S.gaugeExpRightLogDifferential := by
  let tr : GaugeMatrixSpace n →L[ℝ] GaugeMatrixSpace n :=
    (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap
  have hInv : ContDiff ℝ (⊤ : ℕ∞) (fun Z : 𝔤 => (S.gaugeExpMatrix Z).transpose) :=
    tr.contDiff.comp S.contDiff_gaugeExpMatrix
  have hD : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ S.gaugeExpMatrix) :=
    S.contDiff_gaugeExpMatrix.fderiv_right (by simp)
  exact contDiff_const.clm_comp
    ((((LinearMap.mul ℝ (GaugeMatrixSpace n)).toContinuousBilinearMap.flip).contDiff.comp
      hInv).clm_comp hD)

theorem iota_gaugeExpRightLogDifferential (Z Y : 𝔤) :
    S.ι (S.gaugeExpRightLogDifferential Z Y) =
      fderiv ℝ S.gaugeExpMatrix Z Y * (S.gaugeExpMatrix Z).transpose := by
  have hline : HasDerivAt (fun r : ℝ => Z + r • Y) Y 0 := by
    simpa only [id, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const Y).const_add Z
  have hc : HasDerivAt (fun r : ℝ => ((S.gaugeExpElement (Z + r • Y)).1 : GaugeMatrixSpace n))
      (fderiv ℝ S.gaugeExpMatrix Z Y) 0 := by
    have hd : HasFDerivAt S.gaugeExpMatrix (fderiv ℝ S.gaugeExpMatrix Z) (Z + (0 : ℝ) • Y) := by
      rw [zero_smul, add_zero]
      exact (S.contDiff_gaugeExpMatrix.differentiable (by simp) Z).hasFDerivAt
    simpa only [S.coe_gaugeExpElement, Function.comp_def] using hd.comp_hasDerivAt 0 hline
  have hRange := S.mul_inv_mem_range_ι_of_hasDerivAt (fun r => S.gaugeExpElement (Z + r • Y)) hc
  rw [zero_smul, add_zero, S.coe_inv_gaugeExpElement] at hRange
  exact S.iota_iotaLeftInverse_of_mem_range hRange

theorem gaugeExpRightLogDifferential_zero :
    S.gaugeExpRightLogDifferential 0 = ContinuousLinearMap.id ℝ 𝔤 := by
  ext Y
  apply S.ι_injective
  have hexp : HasFDerivAt (NormedSpace.exp : GaugeMatrixSpace n → GaugeMatrixSpace n)
      (1 : GaugeMatrixSpace n →L[ℝ] GaugeMatrixSpace n) (S.ι 0) := by
    simpa only [map_zero] using
      (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := GaugeMatrixSpace n))
  have h0 : HasFDerivAt S.gaugeExpMatrix S.ι.toContinuousLinearMap 0 := by
    convert hexp.comp 0 S.ι.toContinuousLinearMap.hasFDerivAt using 1
    · rfl
    · ext X
      rfl
  rw [S.iota_gaugeExpRightLogDifferential, h0.fderiv, gaugeExpMatrix, map_zero,
    NormedSpace.exp_zero, Matrix.transpose_one, mul_one]
  rfl

theorem eventually_isInvertible_gaugeExpRightLogDifferential :
    ∀ᶠ Z in nhds (0 : 𝔤), (S.gaugeExpRightLogDifferential Z).IsInvertible := by
  have hId : (ContinuousLinearMap.id ℝ 𝔤).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ 𝔤, rfl⟩
  have ht := S.contDiff_gaugeExpRightLogDifferential.continuous.tendsto (0 : 𝔤)
  rw [S.gaugeExpRightLogDifferential_zero] at ht
  exact ht.eventually hId.eventually_nhds

theorem contDiffOn_gaugeExpRightLogDifferential_inverse :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun Z => (S.gaugeExpRightLogDifferential Z).inverse)
      {Z | (S.gaugeExpRightLogDifferential Z).IsInvertible} := by
  intro Z hZ
  exact (hZ.contDiffAt_map_inverse.comp Z
    S.contDiff_gaugeExpRightLogDifferential.contDiffAt).contDiffWithinAt

/-- Adjoint action of the actual gauge element given by the exponential chart. -/
@[expose] noncomputable def gaugeExpAdjoint (Z : 𝔤) : 𝔤 →L[ℝ] 𝔤 :=
  S.matrixAdjointOperator (S.gaugeExpElement Z)

theorem gaugeExpAdjoint_eq (Z : 𝔤) :
    S.gaugeExpAdjoint Z = S.matrixAdjointOperator (S.gaugeExpElement Z) := rfl

theorem contDiff_gaugeExpAdjoint : ContDiff ℝ (⊤ : ℕ∞) S.gaugeExpAdjoint := by
  let mul : GaugeMatrixSpace n →L[ℝ] GaugeMatrixSpace n →L[ℝ] GaugeMatrixSpace n :=
    (LinearMap.mul ℝ (GaugeMatrixSpace n)).toContinuousBilinearMap
  let tr : GaugeMatrixSpace n →L[ℝ] GaugeMatrixSpace n :=
    (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap
  let L : GaugeMatrixSpace n →L[ℝ] 𝔤 := S.iotaLeftInverse.toLinearMap.toContinuousLinearMap
  let M (Z : 𝔤) : 𝔤 →L[ℝ] 𝔤 :=
    L.comp ((mul.flip ((S.gaugeExpMatrix Z).transpose)).comp
      ((mul (S.gaugeExpMatrix Z)).comp S.ι.toContinuousLinearMap))
  have hEq : S.gaugeExpAdjoint = M := by
    funext Z
    ext Y
    have hM := S.iota_matrixAdjointOperator (S.gaugeExpElement Z) Y
    rw [S.coe_gaugeExpElement, S.coe_inv_gaugeExpElement] at hM
    change S.matrixAdjointOperator (S.gaugeExpElement Z) Y =
      S.iotaLeftInverse (S.gaugeExpMatrix Z * S.ι Y * (S.gaugeExpMatrix Z).transpose)
    rw [← hM, S.iotaLeftInverse_iota]
  rw [hEq]
  have hLeft : ContDiff ℝ (⊤ : ℕ∞) (fun Z => mul (S.gaugeExpMatrix Z)) :=
    mul.contDiff.comp S.contDiff_gaugeExpMatrix
  have hRight : ContDiff ℝ (⊤ : ℕ∞) (fun Z => mul.flip ((S.gaugeExpMatrix Z).transpose)) :=
    mul.flip.contDiff.comp (tr.contDiff.comp S.contDiff_gaugeExpMatrix)
  exact contDiff_const.clm_comp (hRight.clm_comp (hLeft.clm_comp contDiff_const))

end YangMillsGlobal.YMHSetting
