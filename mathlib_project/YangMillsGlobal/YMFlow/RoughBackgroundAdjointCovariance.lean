module

public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.Frozen.Analysis.NegHolderSpace
public import YangMillsGlobal.Frozen.Gauge.IsHolderGauge
public import YangMillsGlobal.Frozen.Heat.CovLapCurv
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Section5.BackgroundCovDivergence
public import YangMillsGlobal.Gauge.MatrixGaugeAction
public import YangMillsGlobal.Gauge.MatrixRepresentation

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.NoncommRing
import YangMillsGlobal.Gauge.HolderMultiplierExtension
import YangMillsGlobal.Heat.CurvatureKernelWordEvolution
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.InvNorm.RelativeGaugeChartInitial
import YangMillsGlobal.InvNorm.RelativeGaugeDeTurck
import YangMillsGlobal.YMFlow.RoughBackgroundSmoothHeatComparison

/-!
# Adjoint one-form action and heat operator covariance

Internal pointwise covariance and initial data for the comparisons in
`Yang-Mills_Global.tex` L2530, L6343–6365, L6646–6654 and L7220–7225.
-/

public section

open Filter Set
open scoped ContDiff ENNReal NNReal Topology Matrix.Norms.Elementwise

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal. The homogeneous rough adjoint action on one-form data. -/
@[expose] def IsRoughAdjointOneFormAction (S : YMHSetting n 𝔤 V) (κ : ℝ)
    (k : Torus2 → S.G) (U W : TestDual (OneFormVal 𝔤)) : Prop :=
  IsHolderGauge S (1 - κ) k ∧ U ∈ negHolderSpace (-κ) ∧
    ∀ (ks : ℕ → Torus2 → S.G) (us : ℕ → Torus2 → OneFormVal 𝔤)
      (u w : ℕ → TestDual (OneFormVal 𝔤)),
      (∀ j, IsSmoothGauge S (ks j) ∧ ContDiff ℝ ∞ (us j ∘ torusProj) ∧
        IsRepresentedBy (u j) (us j) ∧
        IsRepresentedBy (w j) (fun x => WithLp.toLp 2
          (fun i => S.matrixAdjointOperator (ks j x) (us j x i)))) →
      Tendsto (fun j => holderNormLtOne (1 - κ) (gaugeMatrix S k - gaugeMatrix S (ks j)))
        atTop (𝓝 0) →
      Tendsto (fun j => negHolderNorm (-κ) (U - u j)) atTop (𝓝 0) →
      Tendsto (fun j => negHolderNorm (-κ) (W - w j)) atTop (𝓝 0)

variable (S : YMHSetting n 𝔤 V)

/-- Internal. The componentwise adjoint action as a continuous linear operator on one-forms. -/
@[expose] noncomputable def adjointOneFormOperator (k : S.G) :
    OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i =>
      (S.matrixAdjointOperator k).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ => 𝔤) i)))

/-- Internal. Evaluation of the one-form adjoint action in a component. -/
@[simp] theorem adjointOneFormOperator_apply (k : S.G) (u : OneFormVal 𝔤) (i : Fin 2) :
    adjointOneFormOperator S k u i = S.matrixAdjointOperator k (u i) :=
  rfl

/-- Internal. The componentwise adjoint action preserves the one-form norm. -/
theorem adjointOneFormOperator_norm_eq (k : S.G) (u : OneFormVal 𝔤) :
    ‖adjointOneFormOperator S k u‖ = ‖u‖ := by
  simp only [PiLp.norm_eq_of_L2, adjointOneFormOperator_apply, S.norm_matrixAdjointOperator_apply]

private theorem adjointOneFormOperator_inv_apply (k : S.G) (u : OneFormVal 𝔤) :
    adjointOneFormOperator S k⁻¹ (adjointOneFormOperator S k u) = u := by
  apply PiLp.ext
  intro i
  simp only [adjointOneFormOperator_apply, ← S.matrixAdjointOperator_mul, inv_mul_cancel]
  apply S.ι_injective
  rw [S.iota_matrixAdjointOperator, inv_one]
  change S.matrixOf 1 * S.ι (u i) * S.matrixOf 1 = _
  rw [S.matrixOf_one, one_mul, mul_one]

section MatrixTopology

private noncomputable local instance adjointCovarianceMatrixTopology {n : ℕ} :
    TopologicalSpace (GaugeMatrixSpace n) :=
  let m : MetricSpace (GaugeMatrixSpace n) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

private theorem contDiffOn_adjointOneForm_apply_of_matrixOf
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → S.G} {u : E → OneFormVal 𝔤}
    {D : Set E} {m : ℕ∞ω} (hf : ContDiffOn ℝ m (fun y => S.matrixOf (f y)) D) :
    ContDiffOn ℝ m u D →
      ContDiffOn ℝ m (fun y => adjointOneFormOperator S (f y) (u y)) D := by
  intro hu
  let tr : GaugeMatrixSpace n →L[ℝ] GaugeMatrixSpace n :=
    (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap
  have hInv : ContDiffOn ℝ m (fun y => S.matrixOf (f y)⁻¹) D := by
    rw [show (fun y => S.matrixOf (f y)⁻¹) = fun y => tr (S.matrixOf (f y)) from
      funext fun y => S.gaugeMatrix_inv_eq_transpose (fun _ => f y) 0]
    exact tr.contDiff.comp_contDiffOn hf
  have hAd := (S.matrixRightLieOperatorCLM.contDiff.comp_contDiffOn hInv).clm_comp
    ((gaugeMatrixMulCLM.contDiff.comp_contDiffOn hf).clm_comp
      (contDiffOn_const (c := S.ι.toContinuousLinearMap)))
  apply (contDiffOn_piLp 2).2
  intro i
  exact hAd.clm_apply ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp_contDiffOn hu)

/-- Internal. A joint lifted adjoint action is smooth on the slab of its two inputs. -/
theorem contDiffOn_adjointOneForm_lift
    {g : ℝ → Torus2 → S.G} {w : ℝ → Torus2 → OneFormVal 𝔤} {I : Set ℝ} {m : ℕ∞ω}
    (hg : ContDiffOn ℝ m
      (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1) (torusProj z.2)) (I ×ˢ univ))
    (hw : ContDiffOn ℝ m
      (fun z : ℝ × (Fin 2 → ℝ) => w z.1 (torusProj z.2)) (I ×ˢ univ)) :
    ContDiffOn ℝ m (fun z : ℝ × (Fin 2 → ℝ) =>
      adjointOneFormOperator S (g z.1 (torusProj z.2)) (w z.1 (torusProj z.2))) (I ×ˢ univ) :=
  contDiffOn_adjointOneForm_apply_of_matrixOf S
    (f := fun z : ℝ × (Fin 2 → ℝ) => g z.1 (torusProj z.2)) hg hw

private theorem contDiff_adjointOneForm_comp {k : Torus2 → S.G}
    (hk : IsSmoothGauge S k) {w : Torus2 → OneFormVal 𝔤} {m : ℕ∞}
    (hw : ContDiff ℝ m (w ∘ torusProj)) :
    ContDiff ℝ m ((fun x => adjointOneFormOperator S (k x) (w x)) ∘ torusProj) :=
  contDiffOn_univ.mp <| contDiffOn_adjointOneForm_apply_of_matrixOf S
    (f := k ∘ torusProj) (hk.of_le (by simp : (m : ℕ∞ω) ≤ (↑(⊤ : ℕ∞) : ℕ∞ω))).contDiffOn
    hw.contDiffOn

private theorem eq_matrixGaugeActionConn_of_action {k : Torus2 → S.G}
    {A A' : Torus2 → OneFormVal 𝔤} (hk : IsSmoothGaugeActionConn S k A A') :
    A' = S.matrixGaugeActionConn k A := by
  funext x
  refine PiLp.ext fun i => S.ι_injective ?_
  exact (hk.2 x i).trans ((S.isSmoothGaugeActionConn_matrixGaugeActionConn k hk.1 A).2 x i).symm

private theorem covD_adjointOneForm_component
    (A : Torus2 → OneFormVal 𝔤) {w : Torus2 → OneFormVal 𝔤}
    (hw : Differentiable ℝ (w ∘ torusProj)) (j i : Fin 2) (x : Torus2) :
    covD (oneFormAct S.bracket) A j w x i =
      covD S.bracket A j (fun y => w y i) x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  have h := P.hasFDerivAt.comp y (hw y).hasFDerivAt
  change HasFDerivAt ((fun z => w z i) ∘ torusProj) _ y at h
  change torusPartial j w (torusProj y) i + _ =
    torusPartial j (fun z => w z i) (torusProj y) + _
  rw [torusPartial_torusProj (hw y), torusPartial_torusProj h.differentiableAt, h.fderiv]
  rfl

/-- Internal. A smooth gauge transports the first adjoint covariant derivative. -/
theorem covD_adjointOneForm_of_smoothGaugeAction {k : Torus2 → S.G}
    {A A' w : Torus2 → OneFormVal 𝔤} (hk : IsSmoothGaugeActionConn S k A A')
    (hw : ContDiff ℝ 1 (w ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    covD (oneFormAct S.bracket) A' j (fun y => adjointOneFormOperator S (k y) (w y)) x =
      adjointOneFormOperator S (k x) (covD (oneFormAct S.bracket) A j w x) := by
  have hw' := contDiff_adjointOneForm_comp S hk.1 hw
  apply PiLp.ext
  intro i
  rw [covD_adjointOneForm_component S A' (hw'.differentiable (by simp)),
    adjointOneFormOperator_apply, covD_adjointOneForm_component S A (hw.differentiable (by simp))]
  simp only [adjointOneFormOperator_apply]
  rw [eq_matrixGaugeActionConn_of_action S hk]
  exact S.covD_matrixGaugeActionConn k hk.1 A
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).differentiable.comp
      (hw.differentiable (by simp))) j x

/-- Internal. A smooth gauge transports the curvature-free adjoint one-form generator. -/
theorem covLap_adjointOneForm_of_smoothGaugeAction {k : Torus2 → S.G}
    {A A' w : Torus2 → OneFormVal 𝔤} (hk : IsSmoothGaugeActionConn S k A A')
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hw : ContDiff ℝ 2 (w ∘ torusProj)) (x : Torus2) :
    covLap (oneFormAct S.bracket) A' (fun y => adjointOneFormOperator S (k y) (w y)) x =
      adjointOneFormOperator S (k x) (covLap (oneFormAct S.bracket) A w x) := by
  rw [covLap, covLap, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [funext (covD_adjointOneForm_of_smoothGaugeAction S hk (hw.of_le (by simp)) j)]
  exact covD_adjointOneForm_of_smoothGaugeAction S hk
    (contDiff_covD_comp_torusProj _ hA (by simpa only [one_add_one_eq_two] using hw) j) j x

/-- Internal. A smooth gauge transports the adjoint one-form generator with curvature. -/
theorem covLapCurv_adjointOneForm_of_smoothGaugeAction {k : Torus2 → S.G}
    {A A' w : Torus2 → OneFormVal 𝔤} (hk : IsSmoothGaugeActionConn S k A A')
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hA' : ContDiff ℝ 1 (A' ∘ torusProj))
    (hw : ContDiff ℝ 2 (w ∘ torusProj)) (x : Torus2) :
    covLapCurv S S.bracket A' (fun y => adjointOneFormOperator S (k y) (w y)) x =
      adjointOneFormOperator S (k x) (covLapCurv S S.bracket A w x) := by
  have hw' := contDiff_adjointOneForm_comp S hk.1 hw
  simp only [covLapCurv, ← covLap_oneFormAct_eq_covLapOneForm _ hA' hw',
    ← covLap_oneFormAct_eq_covLapOneForm _ hA hw, map_add, map_smul,
    covLap_adjointOneForm_of_smoothGaugeAction S hk hA hw]
  congr 2
  apply PiLp.ext
  intro i
  simp only [curvAct, adjointOneFormOperator_apply, PiLp.toLp_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eq_matrixGaugeActionConn_of_action S hk,
    S.curvature_matrixGaugeActionConn k hk.1 A (hA.differentiable (by simp)),
    ← S.matrixAdjointOperator_bracket]

private theorem hasDerivAt_elementwiseMatrix {f : ℝ → GaugeMatrixSpace n}
    {v : GaugeMatrixSpace n} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun s => f s i j) (v i j) t) : HasDerivAt f v t := by
  let L : (Fin n → Fin n → ℝ) →L[ℝ] GaugeMatrixSpace n :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => h i j)

private theorem hasDerivAt_inverseMatrix_of_gaugeODE {g : ℝ → S.G} {t : ℝ} {Z : 𝔤}
    (hg : HasDerivAt (fun s => S.matrixOf (g s)) (S.matrixOf (g t) * S.ι Z) t) :
    HasDerivAt (fun s => S.matrixOf (g s)⁻¹) (-(S.ι Z * S.matrixOf (g t)⁻¹)) t := by
  let tr : GaugeMatrixSpace n →L[ℝ] GaugeMatrixSpace n :=
    (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap
  have hInv (s : ℝ) : S.matrixOf (g s)⁻¹ = tr (S.matrixOf (g s)) :=
    S.gaugeMatrix_inv_eq_transpose (fun _ => g s) 0
  have hn : HasDerivAt (fun s => S.matrixOf (g s)⁻¹) (tr (S.matrixOf (g t) * S.ι Z)) t := by
    rw [funext hInv]
    exact tr.hasFDerivAt.comp_hasDerivAt t hg
  have hUnit (s : ℝ) : S.matrixOf (g s)⁻¹ * S.matrixOf (g s) = 1 := by
    rw [← S.matrixOf_mul, inv_mul_cancel, S.matrixOf_one]
  have hZero := (gaugeMatrixMulCLM.hasDerivAt_of_bilinear (fun _ => hn) (fun _ => hg)).unique
    (show HasDerivAt (fun s => S.matrixOf (g s)⁻¹ * S.matrixOf (g s)) 0 t by
      rw [funext hUnit]
      exact hasDerivAt_const t _)
  simp only [gaugeMatrixMulCLM_apply, ← mul_assoc, hUnit, one_mul] at hZero
  have hNeg : tr (S.matrixOf (g t) * S.ι Z) * S.matrixOf (g t) = -S.ι Z :=
    eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hZero)
  have hUnit' : S.matrixOf (g t) * S.matrixOf (g t)⁻¹ = 1 := by
    rw [← S.matrixOf_mul, mul_inv_cancel, S.matrixOf_one]
  refine hn.congr_deriv ?_
  calc
    tr (S.matrixOf (g t) * S.ι Z) =
        (tr (S.matrixOf (g t) * S.ι Z) * S.matrixOf (g t)) * S.matrixOf (g t)⁻¹ := by
      rw [mul_assoc, hUnit', mul_one]
    _ = (-S.ι Z) * S.matrixOf (g t)⁻¹ := congrArg (· * S.matrixOf (g t)⁻¹) hNeg
    _ = _ := neg_mul _ _

private theorem hasDerivAt_adjoint_gaugeInv {g : ℝ → S.G} {t : ℝ} {Z v : 𝔤} {w : ℝ → 𝔤}
    (hg : HasDerivAt (fun s => S.matrixOf (g s)) (S.matrixOf (g t) * S.ι Z) t)
    (hw : HasDerivAt w v t) :
    HasDerivAt (fun s => S.matrixAdjointOperator (g s)⁻¹ (w s))
      (S.matrixAdjointOperator (g t)⁻¹ v -
        S.bracket Z (S.matrixAdjointOperator (g t)⁻¹ (w t))) t := by
  have hn := hasDerivAt_inverseMatrix_of_gaugeODE S hg
  have hι := S.ι.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hw
  have hNι := gaugeMatrixMulCLM.hasDerivAt_of_bilinear (fun _ => hn) (fun _ => hι)
  have h := gaugeMatrixMulCLM.hasDerivAt_of_bilinear (fun _ => hNι) (fun _ => hg)
  have h' := S.iotaLeftInverse.hasFDerivAt.comp_hasDerivAt t h
  refine (h'.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · change _ = S.iotaLeftInverse (S.matrixOf (g s)⁻¹ * S.ι (w s) * S.matrixOf (g s))
    have hEq := S.iota_matrixAdjointOperator (g s)⁻¹ (w s)
    rw [inv_inv] at hEq
    change _ = S.matrixOf (g s)⁻¹ * S.ι (w s) * S.matrixOf (g s) at hEq
    rw [← hEq, S.iotaLeftInverse_iota]
  · simp only [gaugeMatrixMulCLM_apply, Function.comp_apply]
    rw [← S.iotaLeftInverse_iota
      (S.matrixAdjointOperator (g t)⁻¹ v - S.bracket Z (S.matrixAdjointOperator (g t)⁻¹ (w t)))]
    apply congrArg S.iotaLeftInverse
    rw [map_sub, S.ι_bracket]
    simp only [S.iota_matrixAdjointOperator, inv_inv]
    let M := S.matrixOf (g t)
    let N := S.matrixOf (g t)⁻¹
    let z := S.ι Z
    let a := S.ι (w t)
    let b := S.ι v
    change N * a * (M * z) + (N * b + -(z * N) * a) * M =
      N * b * M - (z * (N * a * M) - (N * a * M) * z)
    noncomm_ring

local notation "GaugeMatrixDerivWithinAt" =>
  @HasDerivWithinAt ℝ _ (GaugeMatrixSpace _)
    Matrix.linftyOpNormedAddCommGroup.toAddCommGroup Matrix.linftyOpNormedSpace.toModule
    (@UniformSpace.toTopologicalSpace _
      Matrix.linftyOpNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace) _

/-- Internal. The gauge ODE differentiates the inverse adjoint action on a time slice. -/
theorem hasDerivAt_adjointOneForm_gaugeInv {g : ℝ → S.G} {J : Set ℝ} {t : ℝ} {Z : 𝔤}
    {w : ℝ → OneFormVal 𝔤} {v : OneFormVal 𝔤} (hJ : J ∈ 𝓝 t)
    (hg : GaugeMatrixDerivWithinAt (fun s => S.matrixOf (g s))
      (S.matrixOf (g t) * S.ι Z) J t) (hw : HasDerivAt w v t) :
    HasDerivAt (fun s => adjointOneFormOperator S (g s)⁻¹ (w s))
      (adjointOneFormOperator S (g t)⁻¹ v -
        oneFormAct S.bracket Z (adjointOneFormOperator S (g t)⁻¹ (w t))) t := by
  have hG := hasDerivAt_elementwiseMatrix
    (fun i j => YMHSetting.hasDerivAt_matrixEntry_of_gaugeDerivWithinAt hg hJ i j)
  let P := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)
  apply P.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
  apply hasDerivAt_pi.mpr
  intro i
  exact hasDerivAt_adjoint_gaugeInv S hG
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).hasFDerivAt.comp_hasDerivAt t hw)

/-- Internal. Pulling back the curvature-free Ad heat residual adds the gauge ODE term. -/
theorem hasDerivAt_adjointOneForm_gaugeInv_covLap
    {B Bs U w : ℝ → Torus2 → OneFormVal 𝔤} {g : ℝ → Torus2 → S.G}
    {J : Set ℝ} {t : ℝ} (hJ : J ∈ 𝓝 t)
    (hg : IsSmoothGaugeActionConn S (g t)⁻¹ (B t) (Bs t + U t))
    (hB : ContDiff ℝ 1 (B t ∘ torusProj)) (hw : ContDiff ℝ 2 (w t ∘ torusProj))
    (x : Torus2)
    (hODE : GaugeMatrixDerivWithinAt (fun s => S.matrixOf (g s x))
      (S.matrixOf (g t x) * S.ι (backgroundCovDivergence S (Bs t) (U t) x)) J t)
    {d : OneFormVal 𝔤} (hd : HasDerivAt (fun s => w s x) d t) :
    let pull := fun s y => adjointOneFormOperator S (g s y)⁻¹ (w s y)
    HasDerivAt (fun s => pull s x)
      (covLap (oneFormAct S.bracket) (Bs t + U t) (pull t) x +
        adjointOneFormOperator S (g t x)⁻¹ (d - covLap (oneFormAct S.bracket) (B t) (w t) x) -
        oneFormAct S.bracket (backgroundCovDivergence S (Bs t) (U t) x) (pull t x)) t := by
  dsimp only
  refine (hasDerivAt_adjointOneForm_gaugeInv S hJ hODE hd).congr_deriv ?_
  have hLap := covLap_adjointOneForm_of_smoothGaugeAction S hg hB hw x
  simp only [Pi.inv_apply] at hLap
  rw [hLap, map_sub]
  abel

/-- Internal. Pulling back the curved Ad heat residual adds the same gauge ODE term. -/
theorem hasDerivAt_adjointOneForm_gaugeInv_covLapCurv
    {B Bs U w : ℝ → Torus2 → OneFormVal 𝔤} {g : ℝ → Torus2 → S.G}
    {J : Set ℝ} {t : ℝ} (hJ : J ∈ 𝓝 t)
    (hg : IsSmoothGaugeActionConn S (g t)⁻¹ (B t) (Bs t + U t))
    (hB : ContDiff ℝ 1 (B t ∘ torusProj)) (hC : ContDiff ℝ 1 ((Bs t + U t) ∘ torusProj))
    (hw : ContDiff ℝ 2 (w t ∘ torusProj)) (x : Torus2)
    (hODE : GaugeMatrixDerivWithinAt (fun s => S.matrixOf (g s x))
      (S.matrixOf (g t x) * S.ι (backgroundCovDivergence S (Bs t) (U t) x)) J t)
    {d : OneFormVal 𝔤} (hd : HasDerivAt (fun s => w s x) d t) :
    let pull := fun s y => adjointOneFormOperator S (g s y)⁻¹ (w s y)
    HasDerivAt (fun s => pull s x)
      (covLapCurv S S.bracket (Bs t + U t) (pull t) x +
        adjointOneFormOperator S (g t x)⁻¹ (d - covLapCurv S S.bracket (B t) (w t) x) -
        oneFormAct S.bracket (backgroundCovDivergence S (Bs t) (U t) x) (pull t x)) t := by
  dsimp only
  refine (hasDerivAt_adjointOneForm_gaugeInv S hJ hODE hd).congr_deriv ?_
  have hLap := covLapCurv_adjointOneForm_of_smoothGaugeAction S hg hB hC hw x
  simp only [Pi.inv_apply] at hLap
  rw [hLap, map_sub]
  abel

section Trace

private noncomputable local instance adjointOneFormOperatorTopology :
    TopologicalSpace (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
  let m : MetricSpace (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

private theorem exists_lipschitz_adjointOneFormOperator :
    ∃ L : ℝ≥0, ∀ k l : S.G,
      ‖adjointOneFormOperator S k - adjointOneFormOperator S l‖ ≤
        (L : ℝ) * ‖S.matrixOf k - S.matrixOf l‖ := by
  obtain ⟨L, hL, hLip⟩ := S.exists_lipschitz_matrixAdjointOperator
  refine ⟨⟨L, hL⟩, fun k l => ?_⟩
  let R := S.matrixAdjointOperator k - S.matrixAdjointOperator l
  refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg R) fun u => ?_).trans (hLip k l)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg R) (norm_nonneg u))).mp
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg R) (norm_nonneg (u i)))).mpr
    (R.le_opNorm (u i))

private theorem adjointOneFormOperator_holder_bounds
    {ι : Type*} {l : Filter ι} {α : ℝ} {k : Torus2 → S.G} (hk : IsHolderGauge S α k)
    (G : ι → Torus2 → S.G)
    (hG : Tendsto (fun j => holderNormLtOne α (gaugeMatrix S k - gaugeMatrix S (G j))) l (𝓝 0)) :
    ∃ L : ℝ≥0, HolderWith L α.toNNReal (fun x => adjointOneFormOperator S (k x)) ∧
      ∀ᶠ j in l, (∀ x, ‖adjointOneFormOperator S (G j x)‖ ≤ 1) ∧
        HolderWith L α.toNNReal (fun x => adjointOneFormOperator S (G j x)) := by
  have hα : 0 < α := by linarith [hk.1]
  have hfin := hk.2.2.1.ne
  rw [holderNormLtOne, ite_eq_left ⟨hα, hk.2.1⟩] at hfin
  have hMatrix := eHolderNorm_ne_top.mp (ENNReal.add_ne_top.mp hfin).2
  let C := nnHolderNorm α.toNNReal (gaugeMatrix S k)
  obtain ⟨L, hL⟩ := exists_lipschitz_adjointOneFormOperator S
  have hLift {K : Torus2 → S.G} {D : ℝ≥0} (hK : HolderWith D α.toNNReal (gaugeMatrix S K)) :
      HolderWith (L * D) α.toNNReal (fun x => adjointOneFormOperator S (K x)) := by
    intro x y
    rw [ENNReal.coe_mul, mul_assoc]
    refine le_trans ?_ (mul_le_mul' le_rfl (hK x y))
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
    simpa only [ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      gaugeMatrix, YMHSetting.matrixOf] using ENNReal.ofReal_le_ofReal (hL (K x) (K y))
  refine ⟨L * (C + 1), hLift (hMatrix.holderWith.mono (le_add_of_nonneg_right zero_le_one)), ?_⟩
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hG 1 one_pos] with i hi
  refine ⟨fun x => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_, ?_⟩
  · rw [adjointOneFormOperator_norm_eq, one_mul]
  · rw [holderNormLtOne, ite_eq_left ⟨hα, hk.2.1⟩] at hi
    let D := gaugeMatrix S k - gaugeMatrix S (G i)
    have hD : eHolderNorm α.toNNReal D ≤ 1 := (le_add_of_nonneg_left zero_le).trans hi
    have hDH := eHolderNorm_ne_top.mp (ne_top_of_le_ne_top ENNReal.one_ne_top hD)
    have hD₁ : HolderWith 1 α.toNNReal D := hDH.holderWith.mono (by
      rw [← ENNReal.coe_le_coe, hDH.coe_nnHolderNorm_eq_eHolderNorm, ENNReal.coe_one]
      exact hD)
    have hDneg : HolderWith 1 α.toNNReal (-D) := by simpa using hD₁.smul (-1 : ℝ)
    have hEq : gaugeMatrix S (G i) = gaugeMatrix S k + -D := by
      dsimp only [D]
      abel
    apply hLift
    rw [hEq]
    exact hMatrix.holderWith.add hDneg

private theorem continuous_adjointOneFormOperator_of_isSmoothGauge {k : Torus2 → S.G}
    (hk : IsSmoothGauge S k) : Continuous (fun x => adjointOneFormOperator S (k x)) := by
  have hk' := S.isHolderGauge_of_isSmoothGauge (α := 3 / 4) (by norm_num) (by norm_num) hk
  obtain ⟨ks, _, hlim⟩ := hk'.2.2.2
  obtain ⟨_, hHold, _⟩ := adjointOneFormOperator_holder_bounds S hk' ks hlim
  exact hHold.continuous (Real.toNNReal_pos.mpr (by norm_num))

private theorem tendsto_adjointOneFormOperator_field
    {ι : Type*} {l : Filter ι} {α : ℝ} {k : Torus2 → S.G} (hα : 0 < α) (hα₁ : α < 1)
    (G : ι → Torus2 → S.G)
    (hkC : Continuous (fun x => adjointOneFormOperator S (k x)))
    (hGC : ∀ j, Continuous (fun x => adjointOneFormOperator S (G j x)))
    (hG : Tendsto (fun j => holderNormLtOne α (gaugeMatrix S k - gaugeMatrix S (G j))) l (𝓝 0)) :
    Tendsto
      (fun j => (⟨_, hGC j⟩ : C(Torus2, OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤))) l
      (𝓝 (⟨_, hkC⟩ : C(Torus2, OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤))) := by
  obtain ⟨L, hLip⟩ := exists_lipschitz_adjointOneFormOperator S
  let M (j : ι) : C(Torus2, OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) := ⟨_, hGC j⟩
  let M₀ : C(Torus2, OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) := ⟨_, hkC⟩
  change Tendsto M l (𝓝 M₀)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / ((L : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδε : (L : ℝ) * δ < ε := by
    dsimp only [δ]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < (L : ℝ) + 1)]
    linarith
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hG _ (ENNReal.ofReal_pos.mpr hδ)] with j hj
  rw [holderNormLtOne, ite_eq_left ⟨hα, hα₁⟩] at hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (mul_nonneg L.coe_nonneg hδ.le)).mpr ?_) hδε
  intro x
  have hx : ‖gaugeMatrix S k x - gaugeMatrix S (G j) x‖ₑ ≤ ENNReal.ofReal δ :=
    (le_iSup (fun y : Torus2 => ‖gaugeMatrix S k y - gaugeMatrix S (G j) y‖ₑ) x)
      |>.trans (le_add_of_nonneg_right zero_le) |>.trans hj
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hδ.le] at hx
  exact (hLip (G j x) (k x)).trans <| mul_le_mul_of_nonneg_left
    (by simpa only [norm_sub_rev, gaugeMatrix, YMHSetting.matrixOf] using hx) L.coe_nonneg

omit [FiniteDimensional ℝ 𝔤] in
private theorem adjoint_tendsto_negHolderNorm_reverse
    {ι : Type*} {l : Filter ι} {α : ℝ} {u : TestDual (OneFormVal 𝔤)}
    {v : ι → TestDual (OneFormVal 𝔤)} (h : Tendsto (fun j => negHolderNorm α (u - v j)) l (𝓝 0)) :
    Tendsto (fun j => negHolderNorm α (v j - u)) l (𝓝 0) :=
  h.congr fun j => by rw [← negHolderNorm_neg α (u - v j), neg_sub]

private theorem adjointGauge_holderNorm_sub_self {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (k : Torus2 → S.G) : holderNormLtOne α (gaugeMatrix S k - gaugeMatrix S k) = 0 := by
  simp [holderNormLtOne, hα, hα₁]

private theorem tendsto_negHolderNorm_adjointOneFormAction_const_gauge
    {κ : ℝ} {k : Torus2 → S.G} {U W : TestDual (OneFormVal 𝔤)} (hk : IsSmoothGauge S k)
    (hAct : IsRoughAdjointOneFormAction S κ k U W)
    (f : ℕ → Torus2 → OneFormVal 𝔤) (u w : ℕ → TestDual (OneFormVal 𝔤))
    (hf : ∀ j, ContDiff ℝ ∞ (f j ∘ torusProj) ∧ IsRepresentedBy (u j) (f j))
    (hw : ∀ j, IsRepresentedBy (w j) (fun x => WithLp.toLp 2
      (fun i => S.matrixAdjointOperator (k x) (f j x i))))
    (hu : Tendsto (fun j => negHolderNorm (-κ) (U - u j)) atTop (𝓝 0)) :
    Tendsto (fun j => negHolderNorm (-κ) (W - w j)) atTop (𝓝 0) := by
  have hβ : 0 < 1 - κ := by linarith [hAct.1.1]
  refine hAct.2.2 (fun _ => k) f u w (fun j => ⟨hk, (hf j).1, (hf j).2, hw j⟩) ?_ hu
  rw [adjointGauge_holderNorm_sub_self S hβ hAct.1.2.1]
  exact tendsto_const_nhds

private theorem tendsto_adjointOneForm_products
    {ι : Type*} {l : Filter ι} {κ : ℝ} {k : Torus2 → S.G}
    {U W : TestDual (OneFormVal 𝔤)} (hk : IsHolderGauge S (1 - κ) k)
    (hU : IsDistribution U) (hW : IsDistribution W)
    (hkC : Continuous (fun x => adjointOneFormOperator S (k x)))
    (f : ℕ → C(Torus2, OneFormVal 𝔤)) (u : ℕ → TestDual (OneFormVal 𝔤))
    (hf : ∀ j, IsRepresentedBy (u j) (f j))
    (hu : Tendsto (fun j => negHolderNorm (-κ) (u j - U)) atTop (𝓝 0))
    (hWlim : Tendsto (fun j => negHolderNorm (-κ)
      (continuousFieldDual (mulContinuousField _ hkC (f j)) - W)) atTop (𝓝 0))
    (G : ι → Torus2 → S.G) (hGC : ∀ j, Continuous (fun x => adjointOneFormOperator S (G j x)))
    (hG : Tendsto (fun j => holderNormLtOne (1 - κ) (gaugeMatrix S k - gaugeMatrix S (G j)))
      l (𝓝 0)) (q : ι → C(Torus2, OneFormVal 𝔤)) (v : ι → TestDual (OneFormVal 𝔤))
    (hq : ∀ j, IsRepresentedBy (v j) (q j))
    (hv : Tendsto (fun j => negHolderNorm (-κ) (v j - U)) l (𝓝 0)) :
    Tendsto (fun j => negHolderNorm (-κ)
      (continuousFieldDual (mulContinuousField _ (hGC j) (q j)) - W)) l (𝓝 0) := by
  let : CompleteSpace 𝔤 := FiniteDimensional.complete ℝ 𝔤
  have hκ : 0 < κ := by linarith [hk.2.1]
  have hβ : 0 < 1 - κ := by linarith [hk.1]
  have hβcast := Real.coe_toNNReal _ hβ.le
  have hκβ : κ < (1 - κ).toNNReal := by rw [hβcast]; linarith [hk.1]
  have hβ₁ : ((1 - κ).toNNReal : ℝ) < 1 := by rw [hβcast]; exact hk.2.1
  obtain ⟨L, _, hBounds⟩ := adjointOneFormOperator_holder_bounds S hk G hG
  exact tendsto_negHolderNorm_mulContinuousField_of_approximation_filter hκ hκβ hβ₁
    ⟨_, hkC⟩ (fun j => ⟨_, hGC j⟩)
    (tendsto_adjointOneFormOperator_field S hβ hk.2.1 G hkC hGC hG)
    (B := 1) (L := L) hBounds f q u v hU hW hf hq hu hv hWlim

private theorem represented_adjointOneForm_product
    {k : Torus2 → S.G} {f : C(Torus2, OneFormVal 𝔤)} {v : TestDual (OneFormVal 𝔤)}
    (hkC : Continuous (fun x => adjointOneFormOperator S (k x))) :
    IsRepresentedBy v (mulContinuousField _ hkC f) ↔
      IsRepresentedBy v (fun x => WithLp.toLp 2
        (fun i => S.matrixAdjointOperator (k x) (f x i))) := by
  have hEq : ⇑(mulContinuousField _ hkC f) = fun x =>
      WithLp.toLp 2 (fun i => S.matrixAdjointOperator (k x) (f x i)) := by
    funext x
    apply PiLp.ext
    intro i
    exact adjointOneFormOperator_apply S (k x) (f x) i
  rw [hEq]

private theorem tendsto_represented_adjointOneForm_products
    {ι : Type*} {l : Filter ι} {κ : ℝ} {k : Torus2 → S.G}
    {U W : TestDual (OneFormVal 𝔤)} (hk : IsHolderGauge S (1 - κ) k)
    (hU : IsDistribution U) (hW : IsDistribution W)
    (hkC : Continuous (fun x => adjointOneFormOperator S (k x)))
    (f : ℕ → C(Torus2, OneFormVal 𝔤)) (u : ℕ → TestDual (OneFormVal 𝔤))
    (hf : ∀ j, IsRepresentedBy (u j) (f j))
    (hu : Tendsto (fun j => negHolderNorm (-κ) (u j - U)) atTop (𝓝 0))
    (hWlim : Tendsto (fun j => negHolderNorm (-κ)
      (continuousFieldDual (mulContinuousField _ hkC (f j)) - W)) atTop (𝓝 0))
    (ks : ι → Torus2 → S.G) (hks : ∀ j, IsSmoothGauge S (ks j))
    (hG : Tendsto (fun j => holderNormLtOne (1 - κ) (gaugeMatrix S k - gaugeMatrix S (ks j)))
      l (𝓝 0)) (q : ι → C(Torus2, OneFormVal 𝔤)) (v w : ι → TestDual (OneFormVal 𝔤))
    (hvRep : ∀ j, IsRepresentedBy (v j) (q j))
    (hwRep : ∀ j, IsRepresentedBy (w j) (fun x => WithLp.toLp 2
      (fun i => S.matrixAdjointOperator (ks j x) (q j x i))))
    (hv : Tendsto (fun j => negHolderNorm (-κ) (U - v j)) l (𝓝 0)) :
    Tendsto (fun j => negHolderNorm (-κ) (W - w j)) l (𝓝 0) := by
  have hGC (j : ι) : Continuous (fun x => adjointOneFormOperator S (ks j x)) :=
    continuous_adjointOneFormOperator_of_isSmoothGauge S (hks j)
  have h := tendsto_adjointOneForm_products S hk hU hW hkC f u hf hu hWlim ks hGC hG q v
    hvRep (adjoint_tendsto_negHolderNorm_reverse hv)
  refine h.congr fun j => ?_
  let P := mulContinuousField _ (hGC j) (q j)
  have hEq : continuousFieldDual P = w j :=
    (isRepresentedBy_continuousFieldDual P).testDual_eq
      ((represented_adjointOneForm_product S (f := q j) (hGC j)).2 (hwRep j))
  change negHolderNorm (-κ) (continuousFieldDual P - W) = negHolderNorm (-κ) (W - w j)
  rw [hEq, ← negHolderNorm_neg (-κ) (w j - W), neg_sub]

private theorem isRoughAdjointOneFormAction_of_limit
    {κ : ℝ} {k : Torus2 → S.G} {U W : TestDual (OneFormVal 𝔤)}
    (hk : IsHolderGauge S (1 - κ) k) (hU : U ∈ negHolderSpace (-κ)) (hW : IsDistribution W)
    (hkC : Continuous (fun x => adjointOneFormOperator S (k x)))
    (f : ℕ → C(Torus2, OneFormVal 𝔤)) (u : ℕ → TestDual (OneFormVal 𝔤))
    (hf : ∀ j, IsRepresentedBy (u j) (f j))
    (hu : Tendsto (fun j => negHolderNorm (-κ) (u j - U)) atTop (𝓝 0))
    (hWlim : Tendsto (fun j => negHolderNorm (-κ)
      (continuousFieldDual (mulContinuousField _ hkC (f j)) - W)) atTop (𝓝 0)) :
    IsRoughAdjointOneFormAction S κ k U W := by
  unfold IsRoughAdjointOneFormAction
  refine ⟨hk, hU, ?_⟩
  intro ks vs v w hrep hG hv
  let q (j : ℕ) : C(Torus2, OneFormVal 𝔤) :=
    ⟨vs j, continuous_of_continuous_comp_torusProj (hrep j).2.1.continuous⟩
  exact tendsto_represented_adjointOneForm_products S hk hU.1 hW hkC f u hf hu hWlim
    ks (fun j => (hrep j).1) hG q v w (fun j => (hrep j).2.2.1)
    (fun j => (hrep j).2.2.2) hv

/-- Internal. A smooth gauge on represented smooth data acts by the componentwise matrix Ad. -/
theorem isRoughAdjointOneFormAction_of_smooth_represented {κ : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) {k : Torus2 → S.G} (hk : IsSmoothGauge S k)
    {u : Torus2 → OneFormVal 𝔤} (hu : ContDiff ℝ ∞ (u ∘ torusProj))
    {U W : TestDual (OneFormVal 𝔤)} (hU : IsRepresentedBy U u)
    (hW : IsRepresentedBy W (fun x => WithLp.toLp 2
      (fun i => S.matrixAdjointOperator (k x) (u x i)))) :
    IsRoughAdjointOneFormAction S κ k U W := by
  let : CompleteSpace 𝔤 := FiniteDimensional.complete ℝ 𝔤
  have hkH := S.isHolderGauge_of_isSmoothGauge (by linarith : 1 / 2 < 1 - κ)
    (by linarith) hk
  let f : C(Torus2, OneFormVal 𝔤) := ⟨u, continuous_of_continuous_comp_torusProj hu.continuous⟩
  have hkC := continuous_adjointOneFormOperator_of_isSmoothGauge S hk
  let q := mulContinuousField _ hkC f
  have hU' : IsRepresentedBy U f := hU
  have hW' : IsRepresentedBy W q := (represented_adjointOneForm_product S hkC).2 hW
  have hα := neg_lt_zero.mpr hκ
  have hUm := hU'.mem_negHolderSpace hα f
  have hWd := hW'.isDistribution (integrable_of_continuous_torus q.continuous)
  have hzero : negHolderNorm (-κ) (0 : TestDual (OneFormVal 𝔤)) = 0 := by
    have hRep : IsRepresentedBy (0 : TestDual (OneFormVal 𝔤)) (0 : C(Torus2, OneFormVal 𝔤)) :=
      fun φ => by simp
    exact le_antisymm (by simpa using hRep.negHolderNorm_le hα 0) zero_le
  refine isRoughAdjointOneFormAction_of_limit S hkH hUm hWd hkC (fun _ => f)
    (fun _ => U) (fun _ => hU') ?_ ?_
  · simpa only [sub_self, hzero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
  · rw [← hW'.testDual_eq (isRepresentedBy_continuousFieldDual q)]
    simpa only [sub_self, hzero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))

/-- Internal. A smooth gauge has a unique rough adjoint action on little negative Hölder data. -/
theorem existsUnique_isRoughAdjointOneFormAction_of_smooth {κ : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) {k : Torus2 → S.G} (hk : IsSmoothGauge S k)
    {U : TestDual (OneFormVal 𝔤)} (hU : U ∈ negHolderSpace (-κ)) :
    ∃! W : TestDual (OneFormVal 𝔤), IsRoughAdjointOneFormAction S κ k U W ∧
      W ∈ negHolderSpace (-κ) := by
  let : CompleteSpace 𝔤 := FiniteDimensional.complete ℝ 𝔤
  have hβ : 0 < 1 - κ := by linarith
  have hβ₁ : 1 - κ < 1 := by linarith
  have hkH := S.isHolderGauge_of_isSmoothGauge (by linarith : 1 / 2 < 1 - κ) hβ₁ hk
  have hGauge : Tendsto
      (fun _ : ℕ => holderNormLtOne (1 - κ) (gaugeMatrix S k - gaugeMatrix S k)) atTop (𝓝 0) := by
    rw [adjointGauge_holderNorm_sub_self S hβ hβ₁]
    exact tendsto_const_nhds
  obtain ⟨L, hHolder, _⟩ := adjointOneFormOperator_holder_bounds S hkH (fun _ : ℕ => k) hGauge
  have hβcast := Real.coe_toNNReal _ hβ.le
  have hκβ : κ < (1 - κ).toNNReal := by rw [hβcast]; linarith
  have hβ₁' : ((1 - κ).toNNReal : ℝ) < 1 := by rwa [hβcast]
  have hkC := hHolder.continuous (NNReal.coe_pos.mp (hβcast.symm ▸ hβ))
  obtain ⟨hUd, fs, u, hf, hu⟩ := hU
  let f (j : ℕ) : C(Torus2, OneFormVal 𝔤) :=
    ⟨fs j, continuous_of_continuous_comp_torusProj (hf j).1.continuous⟩
  have huF := adjoint_tendsto_negHolderNorm_reverse hu
  obtain ⟨W, hW, hLim⟩ := exists_negHolderSpace_mulContinuousField_limit
    hκ hκβ hβ₁' hkC (B := 1)
    (fun x => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [adjointOneFormOperator_norm_eq, one_mul]) hHolder
    hUd f u (fun j => (hf j).2) huF
  refine ⟨W, ⟨isRoughAdjointOneFormAction_of_limit S hkH ⟨hUd, fs, u, hf, hu⟩ hW.1
    hkC f u (fun j => (hf j).2) huF hLim, hW⟩, fun W' hW' => ?_⟩
  let w (j : ℕ) := continuousFieldDual (mulContinuousField _ hkC (f j))
  have hLim' := hW'.1.2.2 (fun _ => k) fs u w
    (fun j => ⟨hk, (hf j).1, (hf j).2, isRepresentedBy_continuousFieldDual _⟩) hGauge hu
  exact eq_of_tendsto_negHolderNorm (neg_lt_zero.mpr hκ)
    (fun _ => isDistribution_continuousFieldDual _) hW'.2.1 hW.1
    (adjoint_tendsto_negHolderNorm_reverse hLim') hLim

/-- Internal. A smooth initial adjoint action transports negative Hölder traces of smooth gauges
converging to the initial gauge and continuous fields converging to the initial datum. -/
theorem tendsto_negHolderNorm_of_smooth_adjointOneFormAction
    {ι : Type*} {l : Filter ι} {κ : ℝ} {k : Torus2 → S.G}
    {U W : TestDual (OneFormVal 𝔤)} (hk : IsSmoothGauge S k)
    (hAct : IsRoughAdjointOneFormAction S κ k U W) (hW : W ∈ negHolderSpace (-κ))
    (G : ι → Torus2 → S.G) (hGs : ∀ j, IsSmoothGauge S (G j))
    (hG : Tendsto (fun j => holderNormLtOne (1 - κ) (gaugeMatrix S k - gaugeMatrix S (G j)))
      l (𝓝 0)) (q : ι → C(Torus2, OneFormVal 𝔤)) (v w : ι → TestDual (OneFormVal 𝔤))
    (hv : ∀ j, IsRepresentedBy (v j) (q j))
    (hw : ∀ j, IsRepresentedBy (w j) (fun x => WithLp.toLp 2
      (fun i => S.matrixAdjointOperator (G j x) (q j x i))))
    (hvlim : Tendsto (fun j => negHolderNorm (-κ) (U - v j)) l (𝓝 0)) :
    Tendsto (fun j => negHolderNorm (-κ) (W - w j)) l (𝓝 0) := by
  obtain ⟨hUd, fs, u, hf, hu⟩ := hAct.2.1
  let f (j : ℕ) : C(Torus2, OneFormVal 𝔤) :=
    ⟨fs j, continuous_of_continuous_comp_torusProj (hf j).1.continuous⟩
  have hkC := continuous_adjointOneFormOperator_of_isSmoothGauge S hk
  let w₀ (j : ℕ) := continuousFieldDual (mulContinuousField _ hkC (f j))
  have hw₀ (j : ℕ) : IsRepresentedBy (w₀ j) (fun x => WithLp.toLp 2
      (fun i => S.matrixAdjointOperator (k x) (fs j x i))) :=
    (represented_adjointOneForm_product S (f := f j) hkC).1
      (isRepresentedBy_continuousFieldDual _)
  have hWlim := tendsto_negHolderNorm_adjointOneFormAction_const_gauge S hk hAct fs u w₀ hf hw₀ hu
  exact tendsto_represented_adjointOneForm_products S hAct.1 hUd hW.1 hkC f u
    (fun j => (hf j).2) (adjoint_tendsto_negHolderNorm_reverse hu)
    (adjoint_tendsto_negHolderNorm_reverse hWlim) G hGs hG q v w hv hw hvlim

/-- Internal. Inverting a smooth gauge reverses its rough adjoint action. -/
theorem isRoughAdjointOneFormAction_inv_of_smooth
    {κ : ℝ} {k : Torus2 → S.G} {U W : TestDual (OneFormVal 𝔤)} (hk : IsSmoothGauge S k)
    (hAct : IsRoughAdjointOneFormAction S κ k U W) (hW : W ∈ negHolderSpace (-κ)) :
    IsRoughAdjointOneFormAction S κ k⁻¹ W U := by
  let : CompleteSpace 𝔤 := FiniteDimensional.complete ℝ 𝔤
  have hκ : 0 < κ := by linarith [hAct.1.2.1]
  have hκ' : κ < 1 / 2 := by linarith [hAct.1.1]
  have hkInv := S.isSmoothGauge_inv hk
  obtain ⟨U', ⟨hInv, hU'⟩, _⟩ :=
    existsUnique_isRoughAdjointOneFormAction_of_smooth S hκ hκ' hkInv hW
  obtain ⟨hUd, fs, u, hf, hu⟩ := hAct.2.1
  let f (j : ℕ) : C(Torus2, OneFormVal 𝔤) :=
    ⟨fs j, continuous_of_continuous_comp_torusProj (hf j).1.continuous⟩
  have hkC := continuous_adjointOneFormOperator_of_isSmoothGauge S hk
  let q (j : ℕ) := mulContinuousField _ hkC (f j)
  let w (j : ℕ) := continuousFieldDual (q j)
  have hw (j : ℕ) : IsRepresentedBy (w j) (fun x => WithLp.toLp 2
      (fun i => S.matrixAdjointOperator (k x) (fs j x i))) :=
    (represented_adjointOneForm_product S (f := f j) hkC).1
      (isRepresentedBy_continuousFieldDual (q j))
  have hWlim := tendsto_negHolderNorm_adjointOneFormAction_const_gauge S hk hAct fs u w hf hw hu
  have hq (j : ℕ) :
      ContDiff ℝ ∞ ((q j : Torus2 → OneFormVal 𝔤) ∘ torusProj) ∧ IsRepresentedBy (w j) (q j) :=
    ⟨contDiff_adjointOneForm_comp S hk (hf j).1, isRepresentedBy_continuousFieldDual (q j)⟩
  have hBack (j : ℕ) : IsRepresentedBy (u j) (fun x => WithLp.toLp 2
      (fun i => S.matrixAdjointOperator (k⁻¹ x) (q j x i))) := by
    have hEq : (fun x => WithLp.toLp 2 (fun i => S.matrixAdjointOperator (k⁻¹ x) (q j x i))) =
        fs j := by
      funext x
      exact adjointOneFormOperator_inv_apply S (k x) (fs j x)
    rw [hEq]
    exact (hf j).2
  have hU'lim := tendsto_negHolderNorm_adjointOneFormAction_const_gauge S hkInv hInv
    (fun j => ⇑(q j)) w u hq hBack hWlim
  have hEq : U' = U := eq_of_tendsto_negHolderNorm (neg_lt_zero.mpr hκ)
    (fun j => (hf j).2.isDistribution (integrable_of_continuous_torus (f j).continuous))
    hU'.1 hUd (adjoint_tendsto_negHolderNorm_reverse hU'lim)
    (adjoint_tendsto_negHolderNorm_reverse hu)
  simpa only [hEq] using hInv

end Trace

end MatrixTopology

end YangMillsGlobal.Proofs

end
