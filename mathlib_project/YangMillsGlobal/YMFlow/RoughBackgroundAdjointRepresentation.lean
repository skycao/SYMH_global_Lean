/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.RoughBackgroundAdjointCovariance
public import YangMillsGlobal.YMFlow.RoughBackgroundComponentRepresentation
public import YangMillsGlobal.Frozen.Section5.WeightedDerivativeMixedNorm

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.NoncommRing
import YangMillsGlobal.InvNorm.RelativeGaugeDeTurck
import YangMillsGlobal.YMFlow.RoughBackgroundRepresentationCurvedComparison

/-!
# The orthogonal adjoint representation

Internal specialization of the representation-valued curved comparison to the adjoint action.
-/

public section

open Filter Set
open scoped ENNReal

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable (S : YMHSetting n 𝔤 V)

private theorem matrixAdjointOperator_one_apply (Y : 𝔤) :
    S.matrixAdjointOperator 1 Y = Y := by
  apply S.ι_injective
  rw [S.iota_matrixAdjointOperator]
  change S.matrixOf 1 * S.ι Y * S.matrixOf (1 : S.G)⁻¹ = S.ι Y
  rw [inv_one, S.matrixOf_one, one_mul, mul_one]

/-- Internal. The orthogonal adjoint representation on the Lie algebra. -/
@[expose] noncomputable def adjointRepresentation : S.G →* (𝔤 ≃ₗᵢ[ℝ] 𝔤) where
  toFun g :=
    { toLinearEquiv := LinearEquiv.ofLinearMap (S.matrixAdjointOperator g).toLinearMap
        (S.matrixAdjointOperator g⁻¹).toLinearMap
        (by
          ext Y
          change S.matrixAdjointOperator g (S.matrixAdjointOperator g⁻¹ Y) = Y
          rw [← S.matrixAdjointOperator_mul, mul_inv_cancel, matrixAdjointOperator_one_apply])
        (by
          ext Y
          change S.matrixAdjointOperator g⁻¹ (S.matrixAdjointOperator g Y) = Y
          rw [← S.matrixAdjointOperator_mul, inv_mul_cancel, matrixAdjointOperator_one_apply])
      norm_map' := by exact S.norm_matrixAdjointOperator_apply g }
  map_one' := by exact LinearIsometryEquiv.ext (matrixAdjointOperator_one_apply S)
  map_mul' g h := by exact LinearIsometryEquiv.ext (S.matrixAdjointOperator_mul g h)

/-- Internal. The embedded adjoint representation acts by matrix conjugation. -/
theorem iota_adjointRepresentation (g : S.G) (Y : 𝔤) :
    S.ι (adjointRepresentation S g Y) = S.matrixOf g * S.ι Y * S.matrixOf g⁻¹ :=
  S.iota_matrixAdjointOperator g Y

open scoped Matrix.Norms.Elementwise in
/-- Internal. The adjoint representation is continuous in the operator norm. -/
theorem continuous_adjointRepresentation :
    Continuous fun g : S.G => ((adjointRepresentation S g : 𝔤 ≃ₗᵢ[ℝ] 𝔤) : 𝔤 →L[ℝ] 𝔤) := by
  change Continuous (fun g : S.G => S.matrixAdjointOperator g)
  have hMatrix : Continuous S.matrixOf := S.isInducing_matrixOf.continuous
  obtain ⟨C, -, hC⟩ := S.exists_lipschitz_matrixAdjointOperator
  rw [continuous_iff_continuousAt]
  intro g
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun h => hC h g) ?_)
  have hBound : Continuous fun h => C * ‖S.matrixOf h - S.matrixOf g‖ :=
    continuous_const.mul ((hMatrix.sub continuous_const).norm)
  simpa only [YMHSetting.matrixOf, sub_self, norm_zero, mul_zero] using hBound.tendsto g

/-- Internal. The infinitesimal adjoint action is the Lie bracket as a continuous operator. -/
@[expose] noncomputable def adjointRepresentationDeriv : 𝔤 →ₗ[ℝ] 𝔤 →L[ℝ] 𝔤 :=
  LinearMap.toContinuousLinearMap.toLinearMap.comp S.bracket

/-- Internal. Application of the infinitesimal adjoint action is the Lie bracket. -/
theorem adjointRepresentationDeriv_apply (X Y : 𝔤) :
    adjointRepresentationDeriv S X Y = S.bracket X Y := rfl

section Exponential

open scoped Matrix.Norms.Operator

noncomputable local instance adjointRepresentationMatrixTopology :
    TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
  let m : MetricSpace (Matrix (Fin n) (Fin n) ℝ) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

/-- Internal. The orthogonal adjoint representation intertwines the matrix and bracket
exponentials. -/
theorem adjointRepresentation_exp (X : 𝔤) (t : ℝ) (g : S.G)
    (hg : ((g : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      NormedSpace.exp (t • S.ι X)) :
    ((adjointRepresentation S g : 𝔤 ≃ₗᵢ[ℝ] 𝔤) : 𝔤 →L[ℝ] 𝔤) =
      NormedSpace.exp (t • adjointRepresentationDeriv S X) := by
  ext Y
  apply S.ι_injective
  let A := S.ι X
  let D := adjointRepresentationDeriv S X
  let E (s : ℝ) := NormedSpace.exp (s • A)
  let EInv (s : ℝ) := NormedSpace.exp (s • -A)
  let Z (s : ℝ) := (NormedSpace.exp (s • D)) Y
  let F (s : ℝ) := EInv s * S.ι (Z s) * E s
  have : CompleteSpace (Matrix (Fin n) (Fin n) ℝ) := FiniteDimensional.complete ℝ _
  have : CompleteSpace 𝔤 := FiniteDimensional.complete ℝ 𝔤
  have hF (s : ℝ) : HasDerivAt F 0 s := by
    have hE : HasDerivAt E (A * E s) s := hasDerivAt_exp_smul_const' A s
    have hEInv : HasDerivAt EInv (EInv s * -A) s := hasDerivAt_exp_smul_const (-A) s
    have hZ : HasDerivAt Z (D (Z s)) s := by
      simpa only [Z, mul_apply_eq_comp, ContinuousLinearMap.map_zero, add_zero]
        using (hasDerivAt_exp_smul_const' D s).clm_apply (hasDerivAt_const s Y)
    have hMiddle : HasDerivAt (fun r => S.ι (Z r)) (A * S.ι (Z s) - S.ι (Z s) * A) s := by
      simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap', D,
        adjointRepresentationDeriv_apply, S.ι_bracket, A] using
        S.ι.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hZ
    refine ((hEInv.mul hMiddle).mul hE).congr_deriv ?_
    simp only [Pi.mul_apply]
    noncomm_ring
  have hConst : F t = S.ι Y := by
    have h := is_const_of_deriv_eq_zero (fun s => (hF s).differentiableAt)
      (fun s => (hF s).deriv) t 0
    simpa only [F, E, EInv, Z, zero_smul, NormedSpace.exp_zero, one_mul, mul_one,
      one_apply_eq_self] using h
  have hProd : E t * EInv t = 1 := by
    have hComm : Commute (t • A) (t • -A) := ((Commute.refl A).neg_right.smul_left t).smul_right t
    change NormedSpace.exp (t • A) * NormedSpace.exp (t • -A) = 1
    rw [← NormedSpace.exp_add_of_commute hComm, smul_neg, add_neg_cancel, NormedSpace.exp_zero]
  have hg' : S.matrixOf g = E t := hg
  have hgInv : S.matrixOf g⁻¹ = EInv t := by
    calc S.matrixOf g⁻¹ = S.matrixOf g⁻¹ * (S.matrixOf g * EInv t) := by
          rw [hg', hProd, mul_one]
      _ = EInv t := by
        rw [← mul_assoc, ← S.matrixOf_mul, inv_mul_cancel, S.matrixOf_one, one_mul]
  change S.ι (adjointRepresentation S g Y) = S.ι (Z t)
  rw [iota_adjointRepresentation, hg', hgInv, ← hConst]
  change E t * (EInv t * S.ι (Z t) * E t) * EInv t = S.ι (Z t)
  calc
    _ = (E t * EInv t) * S.ι (Z t) * (E t * EInv t) := by simp only [mul_assoc]
    _ = _ := by rw [hProd, one_mul, mul_one]

end Exponential

/-- Internal. The componentwise rough Higgs action for the adjoint representation is the rough
adjoint one-form action. -/
theorem isGaugeActionHiggs_componentSetting_adjointRepresentation_iff (κ : ℝ)
    (g₀ : Torus2 → S.G) (v₀ w₀ : TestDual (OneFormVal 𝔤)) :
    IsGaugeActionHiggs
      (componentSetting (S.withRepresentation (adjointRepresentation S)
        (continuous_adjointRepresentation S) (adjointRepresentationDeriv S)
        (adjointRepresentation_exp S))) κ g₀ v₀ w₀ ↔
      IsRoughAdjointOneFormAction S κ g₀ v₀ w₀ :=
  Iff.rfl

/-- Internal. The arbitrary-representation curved comparison specializes to the adjoint
comparison on every positive prefix. -/
theorem eventually_exists_roughCurvedSameGaugeComparison_of_adjointRepresentation :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {κ : ℝ}, 0 < κ → κ < 1 / 2 → ∀ {C : ℝ}, 0 ≤ C →
    ∃ c₀ ∈ Ioc (0 : ℝ) 1, ∃ C' : ℝ, 0 < C' ∧
      ∀ {T : ℝ}, T ∈ Ioc (0 : ℝ) 1 →
      ∀ {Bs : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) Bs →
      ∀ {K : ℝ}, 1 ≤ K →
      gronwallPertLoss S C₀ T Bs 2 * ENNReal.ofReal (T ^ ((1 - κ) / 2) * K) ≤
        ENNReal.ofReal c₀ →
      ∀ {u₀ : TestDual (OneFormVal 𝔤)},
      covariantHeatJetOrderTwoNormCurv S κ (-κ) T Bs u₀ ≤ ENNReal.ofReal K →
      ∀ {B U L : ℝ → Torus2 → OneFormVal 𝔤} {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G},
      RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀ →
      ∀ t₀ ∈ Ioc (0 : ℝ) T, ∀ α ∈ Icc (0 : ℝ) (1 / 2), ∀ p : ℝ≥0∞, 1 ≤ p →
      ∀ {v₀ w₀ : TestDual (OneFormVal 𝔤)} {v w : ℝ → Torus2 → OneFormVal 𝔤},
      IsRoughAdjointOneFormAction S κ g₀ v₀ w₀ →
      IsCovHeatPropagationCurv S S.bracket κ t₀ Bs v₀ v →
      IsCovHeatPropagationCurv S S.bracket κ t₀ B w₀ w →
      let N := fun f => weightedDerivativeMixedNorm (oneFormAct S.bracket) B t₀ ⊤ p
        (fun s => s ^ (α / 2)) f 0
      let pull := fun s x => adjointOneFormOperator S (g s x)⁻¹ (w s x)
      N (pull - v) ≤ ENNReal.ofReal C' * gronwallPertLoss S C₀ T Bs 1 *
        ENNReal.ofReal (t₀ ^ ((1 - κ) / 2) * K) * N v :=
  eventually_exists_roughRepresentationCurvedSameGaugeComparison S
    (adjointRepresentation S) (continuous_adjointRepresentation S) (adjointRepresentationDeriv S)
    (adjointRepresentation_exp S)

end YangMillsGlobal.Proofs

end
