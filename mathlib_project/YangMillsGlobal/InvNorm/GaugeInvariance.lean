/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Gauge.MatrixGaugeAction
public import YangMillsGlobal.YMFlow.Gauge.AdjointAction
public import YangMillsGlobal.Frozen.InvNorm.GaugeInvNormOf
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.Prelim.CovarianceIdentities
import YangMillsGlobal.Prelim.GeometricIdentities
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import YangMillsGlobal.YMFlow.TorusCalculus
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Smooth gauge covariance for the gauge-invariant norm

Internal helpers for `lemma:invnorm-well-def` (`Yang-Mills_Global.tex` L6620–6632, quantity
L1928–1933; A-011, R-024). The actual smooth action `matrixGaugeActionConn g A` is the
transformed connection `P (A − q)` with `P = Ad_g` and `ι q_j = g⁻¹ ∂_j g`.
-/

public section

open scoped Matrix.Norms.Elementwise
open scoped ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace YMHSetting

variable (S : YMHSetting n 𝔤 V)

/-- The left Maurer–Cartan form `q_j = ι⁻¹(g⁻¹ ∂_j g)` of a gauge map. -/
@[expose] noncomputable def gaugeLeftMaurerCartan (g : Torus2 → S.G) (x : Torus2) :
    OneFormVal 𝔤 :=
  WithLp.toLp 2 fun j =>
    S.iotaLeftInverse (gaugeMatrix S g⁻¹ x * torusPartial j (gaugeMatrix S g) x)

private theorem gauge_inv_mul_cancel (k : S.G) :
    ((k⁻¹).1 : Matrix (Fin n) (Fin n) ℝ) * (k.1 : Matrix (Fin n) (Fin n) ℝ) = 1 :=
  congrArg Subtype.val (inv_mul_cancel k.1)

private theorem gauge_mul_inv_cancel (k : S.G) :
    (k.1 : Matrix (Fin n) (Fin n) ℝ) * ((k⁻¹).1 : Matrix (Fin n) (Fin n) ℝ) = 1 :=
  congrArg Subtype.val (mul_inv_cancel k.1)

/-- `g⁻¹ ∂_j g` lies in the embedded Lie algebra. -/
theorem gaugeMatrix_inv_mul_torusPartial_mem_range (g : Torus2 → S.G)
    (hg : IsSmoothGauge S g) (x : Torus2) (j : Fin 2) :
    gaugeMatrix S g⁻¹ x * torusPartial j (gaugeMatrix S g) x ∈ LinearMap.range S.ι := by
  have hR := S.torusPartial_gaugeMatrix_mul_inv_mem_range g hg x j
  have hc := S.conj_mem_range_ι (g x)⁻¹ (S.iotaLeftInverse
    (torusPartial j (gaugeMatrix S g) x * gaugeMatrix S g⁻¹ x))
  rw [S.iota_iotaLeftInverse_of_mem_range hR, inv_inv] at hc
  have hinv : gaugeMatrix S g⁻¹ x = (((g x)⁻¹).1 : Matrix (Fin n) (Fin n) ℝ) := rfl
  rw [hinv] at hc ⊢
  rw [Matrix.mul_assoc, Matrix.mul_assoc, gauge_inv_mul_cancel, Matrix.mul_one] at hc
  exact hc

theorem iota_gaugeLeftMaurerCartan (g : Torus2 → S.G) (hg : IsSmoothGauge S g)
    (x : Torus2) (j : Fin 2) :
    S.ι (S.gaugeLeftMaurerCartan g x j) =
      gaugeMatrix S g⁻¹ x * torusPartial j (gaugeMatrix S g) x :=
  S.iota_iotaLeftInverse_of_mem_range (S.gaugeMatrix_inv_mul_torusPartial_mem_range g hg x j)

/-- The adjoint action of a gauge element preserves the bracket. -/
theorem matrixAdjointOperator_bracket (k : S.G) (X Y : 𝔤) :
    S.matrixAdjointOperator k (S.bracket X Y) =
      S.bracket (S.matrixAdjointOperator k X) (S.matrixAdjointOperator k Y) := by
  apply S.ι_injective
  rw [S.iota_matrixAdjointOperator, S.ι_bracket, S.ι_bracket, S.iota_matrixAdjointOperator,
    S.iota_matrixAdjointOperator]
  have h' : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      ((k⁻¹).1 : Matrix (Fin n) (Fin n) ℝ) * ((k.1 : Matrix (Fin n) (Fin n) ℝ) * M) = M :=
    fun M => by rw [← Matrix.mul_assoc, gauge_inv_mul_cancel, Matrix.one_mul]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h']

/-- The actual smooth connection action is the transformed connection with `P = Ad_g` and
`q` the left Maurer–Cartan form. -/
theorem matrixGaugeActionConn_eq_transformedConnection (g : Torus2 → S.G)
    (hg : IsSmoothGauge S g) (A : Torus2 → OneFormVal 𝔤) :
    S.matrixGaugeActionConn g A =
      TemporalGauge.transformedConnection (fun y => S.matrixAdjointOperator (g y))
        (S.gaugeLeftMaurerCartan g) A := by
  funext x
  ext j
  have hq : S.matrixAdjointOperator (g x) (S.gaugeLeftMaurerCartan g x j) =
      S.matrixRightLieOperator (gaugeMatrix S g⁻¹ x) (torusPartial j (gaugeMatrix S g) x) := by
    apply S.ι_injective
    rw [S.iota_matrixAdjointOperator, S.iota_gaugeLeftMaurerCartan g hg x j,
      matrixRightLieOperator_apply,
      S.iota_iotaLeftInverse_of_mem_range (S.torusPartial_gaugeMatrix_mul_inv_mem_range g hg x j)]
    have hinv : gaugeMatrix S g⁻¹ x = (((g x)⁻¹).1 : Matrix (Fin n) (Fin n) ℝ) := rfl
    rw [hinv, ← Matrix.mul_assoc, gauge_mul_inv_cancel, Matrix.one_mul]
  simp only [matrixGaugeActionConn, TemporalGauge.transformedConnection, PiLp.toLp_apply,
    map_sub, hq]

noncomputable local instance gaugeInvarianceMatrixTopology {n : ℕ} :
    TopologicalSpace (GaugeMatrixSpace n) :=
  let m : MetricSpace (GaugeMatrixSpace n) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

/-- Derivative along the lifted coordinate line equals the torus partial derivative. -/
theorem hasDerivAt_torusLine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Torus2 → E} {y : Fin 2 → ℝ} (hf : DifferentiableAt ℝ (f ∘ torusProj) y) (k : Fin 2) :
    HasDerivAt (fun t : ℝ => f (torusProj (y + t • Pi.single k (1 : ℝ))))
      (torusPartial k f (torusProj y)) 0 := by
  have hline : HasDerivAt (fun t : ℝ => y + t • Pi.single k (1 : ℝ)) (Pi.single k 1) 0 := by
    simpa only [id, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k (1 : ℝ))).const_add y
  have hLift : HasFDerivAt (f ∘ torusProj) (fderiv ℝ (f ∘ torusProj) y)
      (y + (0 : ℝ) • Pi.single k 1) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  rw [torusPartial_torusProj hf]
  exact hLift.comp_hasDerivAt (0 : ℝ) hline

theorem differentiable_gaugeMatrix_comp (g : Torus2 → S.G) (hg : IsSmoothGauge S g) :
    Differentiable ℝ (gaugeMatrix S g ∘ torusProj) :=
  hg.differentiable (by simp)

theorem differentiable_gaugeMatrix_inv_comp (g : Torus2 → S.G) (hg : IsSmoothGauge S g) :
    Differentiable ℝ (gaugeMatrix S g⁻¹ ∘ torusProj) := by
  have hM := S.differentiable_gaugeMatrix_comp g hg
  have hT : gaugeMatrix S g⁻¹ ∘ torusProj =
      fun y => (gaugeMatrix S g (torusProj y)).transpose :=
    funext fun y => S.gaugeMatrix_inv_eq_transpose g (torusProj y)
  rw [hT]
  let tr : GaugeMatrixSpace n →L[ℝ] GaugeMatrixSpace n :=
    (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap
  exact tr.differentiable.comp hM

/-- `Ad_g` written through the matrix CLMs (definitional). -/
theorem matrixAdjointOperator_eq_clm (k : S.G) :
    S.matrixAdjointOperator k =
      (S.matrixRightLieOperatorCLM ((k⁻¹).1 : GaugeMatrixSpace n)).comp
        ((gaugeMatrixMulCLM (k.1 : GaugeMatrixSpace n)).comp S.ι.toContinuousLinearMap) :=
  rfl

/-- Differentiability of `P = Ad_g` in lifted coordinates. -/
theorem differentiable_matrixAdjointOperator_comp (g : Torus2 → S.G) (hg : IsSmoothGauge S g) :
    Differentiable ℝ ((fun x => S.matrixAdjointOperator (g x)) ∘ torusProj) := by
  have hM := S.differentiable_gaugeMatrix_comp g hg
  have hN := S.differentiable_gaugeMatrix_inv_comp g hg
  intro y
  have h := (S.matrixRightLieOperatorCLM.differentiableAt.comp y (hN y)).clm_comp
    ((gaugeMatrixMulCLM.differentiableAt.comp y (hM y)).clm_comp
      (differentiableAt_const S.ι.toContinuousLinearMap))
  exact h

private theorem hasDerivAt_gauge_product
    {F G : ℝ → GaugeMatrixSpace n} {F' G' : GaugeMatrixSpace n} {t : ℝ}
    (hF : HasDerivAt F F' t) (hG : HasDerivAt G G' t) :
    HasDerivAt (fun r => F r * G r) (F' * G t + F t * G') t := by
  simpa only [gaugeMatrixMulCLM_apply, Function.comp_def] using
    ((gaugeMatrixMulCLM (n := n)).hasFDerivAt.comp_hasDerivAt t hF).clm_apply hG

/-- The derivative of the inverse gauge matrix in a torus direction. -/
theorem torusPartial_gaugeMatrix_inv (g : Torus2 → S.G) (hg : IsSmoothGauge S g)
    (x : Torus2) (k : Fin 2) :
    torusPartial k (gaugeMatrix S g⁻¹) x =
      -(gaugeMatrix S g⁻¹ x * torusPartial k (gaugeMatrix S g) x * gaugeMatrix S g⁻¹ x) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let curve (r : ℝ) := torusProj (y + r • Pi.single k (1 : ℝ))
  let F (r : ℝ) : GaugeMatrixSpace n := gaugeMatrix S g⁻¹ (curve r)
  let G (r : ℝ) : GaugeMatrixSpace n := gaugeMatrix S g (curve r)
  let N : GaugeMatrixSpace n := gaugeMatrix S g⁻¹ (torusProj y)
  let M : GaugeMatrixSpace n := gaugeMatrix S g (torusProj y)
  let n' : GaugeMatrixSpace n := torusPartial k (gaugeMatrix S g⁻¹) (torusProj y)
  let m' : GaugeMatrixSpace n := torusPartial k (gaugeMatrix S g) (torusProj y)
  have hF : HasDerivAt F n' 0 :=
    hasDerivAt_torusLine (S.differentiable_gaugeMatrix_inv_comp g hg y) k
  have hG : HasDerivAt G m' 0 :=
    hasDerivAt_torusLine (S.differentiable_gaugeMatrix_comp g hg y) k
  have hConst : (fun r => F r * G r) = fun _ => 1 :=
    funext fun r => gauge_inv_mul_cancel S (g (curve r))
  have hProd := hasDerivAt_gauge_product hF hG
  rw [hConst] at hProd
  have hZero : n' * M + N * m' = 0 := by
    simpa only [F, G, curve, M, N, zero_smul, add_zero] using
      hProd.unique (hasDerivAt_const (0 : ℝ) (1 : GaugeMatrixSpace n))
  have hMN : M * N = 1 := gauge_mul_inv_cancel S (g (torusProj y))
  change n' = -(N * m' * N)
  calc
    n' = (n' * M) * N := by rw [mul_assoc, hMN, mul_one]
    _ = (n' * M + N * m') * N - (N * m' * N) := by rw [add_mul, add_sub_cancel_right]
    _ = _ := by rw [hZero, zero_mul, zero_sub]

/-- The spatial derivative identity `∂_k P = P ∘ ad_{q_k}` for `P = Ad_g`,
`ι q_k = g⁻¹ ∂_k g`. Internal; consumed as `hi`/`hp` of `transformed_covD`/`_curvature`. -/
theorem torusPartial_matrixAdjointOperator (g : Torus2 → S.G) (hg : IsSmoothGauge S g)
    (x : Torus2) (k : Fin 2) :
    torusPartial k (fun y => S.matrixAdjointOperator (g y)) x =
      (S.matrixAdjointOperator (g x)).comp
        (TemporalGauge.bracketCLM S (S.gaugeLeftMaurerCartan g x k)) := by
  have hninv := S.torusPartial_gaugeMatrix_inv g hg x k
  have hq := S.iota_gaugeLeftMaurerCartan g hg x k
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hM := S.differentiable_gaugeMatrix_comp g hg
  have hN := S.differentiable_gaugeMatrix_inv_comp g hg
  have hm := hasDerivAt_torusLine (hM y) k
  have hn := hasDerivAt_torusLine (hN y) k
  have hp := hasDerivAt_torusLine (S.differentiable_matrixAdjointOperator_comp g hg y) k
  have hp' := (S.matrixRightLieOperatorCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hn).clm_comp
    ((gaugeMatrixMulCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hm).clm_comp
      (hasDerivAt_const (0 : ℝ) S.ι.toContinuousLinearMap))
  have hD := hp.unique hp'
  have h0 : y + (0 : ℝ) • Pi.single k (1 : ℝ) = y := by simp
  simp only [Function.comp_apply, h0] at hD
  rw [hD]
  ext X
  set M := gaugeMatrix S g (torusProj y)
  set N := gaugeMatrix S g⁻¹ (torusProj y)
  set m' := torusPartial k (gaugeMatrix S g) (torusProj y)
  set n' := torusPartial k (gaugeMatrix S g⁻¹) (torusProj y)
  have hMN : M * N = 1 := gauge_mul_inv_cancel S (g (torusProj y))
  have h1 : ∀ Z : GaugeMatrixSpace n, M * (N * Z) = Z := fun Z => by
    rw [← Matrix.mul_assoc, hMN, Matrix.one_mul]
  rw [matrixAdjointOperator_eq_clm]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_zero, add_zero, matrixRightLieOperatorCLM_apply,
    matrixRightLieOperator_apply, gaugeMatrixMulCLM_apply, LinearMap.coe_toContinuousLinearMap',
    TemporalGauge.bracketCLM_apply]
  rw [← map_add]
  congr 1
  change M * S.ι X * n' + m' * S.ι X * N =
    M * S.ι (S.bracket (S.gaugeLeftMaurerCartan g (torusProj y) k) X) * N
  rw [S.ι_bracket, hq, hninv]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_assoc, h1]
  abel

/-- Covariant differentiation of a smooth gauge-transformed field is the actual adjoint action
on its original covariant derivative. -/
theorem covD_matrixGaugeActionConn (g : Torus2 → S.G) (hg : IsSmoothGauge S g)
    (A : Torus2 → OneFormVal 𝔤) {v : Torus2 → 𝔤}
    (hv : Differentiable ℝ (v ∘ torusProj)) (k : Fin 2) (x : Torus2) :
    covD S.bracket (S.matrixGaugeActionConn g A) k
        (fun y => S.matrixAdjointOperator (g y) (v y)) x =
      S.matrixAdjointOperator (g x) (covD S.bracket A k v x) := by
  rw [S.matrixGaugeActionConn_eq_transformedConnection g hg A]
  exact TemporalGauge.transformed_covD S (fun y => S.matrixAdjointOperator (g y))
    (S.gaugeLeftMaurerCartan g) A
    (S.differentiable_matrixAdjointOperator_comp g hg) hv k x
    (S.torusPartial_matrixAdjointOperator g hg x k) (S.matrixAdjointOperator_bracket (g x))

private noncomputable def gaugeLeftMatrix (g : Torus2 → S.G) (j : Fin 2) (x : Torus2) :
    GaugeMatrixSpace n :=
  gaugeMatrix S g⁻¹ x * torusPartial j (gaugeMatrix S g) x

private theorem differentiable_gaugeLeftMatrix_comp (g : Torus2 → S.G)
    (hg : IsSmoothGauge S g) (j : Fin 2) :
    Differentiable ℝ (S.gaugeLeftMatrix g j ∘ torusProj) := by
  have hInv := S.differentiable_gaugeMatrix_inv_comp g hg
  have hPart := differentiable_torusPartial_lift (hg.of_le (by simp)) j
  intro z
  exact ((gaugeMatrixMulCLM (n := n)).differentiableAt.comp z (hInv z)).clm_apply (hPart z)

private theorem torusPartial_gaugeLeftMatrix (g : Torus2 → S.G) (hg : IsSmoothGauge S g)
    (x : Torus2) (i j : Fin 2) :
    torusPartial i (S.gaugeLeftMatrix g j) x =
      -(S.gaugeLeftMatrix g i x * S.gaugeLeftMatrix g j x) +
        gaugeMatrix S g⁻¹ x * torusPartial i (torusPartial j (gaugeMatrix S g)) x := by
  obtain ⟨z, rfl⟩ := torusProj_surjective x
  have hInv := hasDerivAt_torusLine (S.differentiable_gaugeMatrix_inv_comp g hg z) i
  have hPart := hasDerivAt_torusLine (differentiable_torusPartial_lift
    (show ContDiff ℝ 2 (gaugeMatrix S g ∘ torusProj) from hg.of_le (by simp)) j z) i
  have hProd := hasDerivAt_gauge_product hInv hPart
  have hQ := hasDerivAt_torusLine (S.differentiable_gaugeLeftMatrix_comp g hg j z) i
  have hExact :
      torusPartial i (S.gaugeLeftMatrix g j) (torusProj z) =
        torusPartial i (gaugeMatrix S g⁻¹) (torusProj z) *
          torusPartial j (gaugeMatrix S g) (torusProj z) +
        gaugeMatrix S g⁻¹ (torusProj z) *
          torusPartial i (torusPartial j (gaugeMatrix S g)) (torusProj z) := by
    simpa only [zero_smul, add_zero] using hQ.unique hProd
  rw [hExact, S.torusPartial_gaugeMatrix_inv g hg]
  simp only [gaugeLeftMatrix, neg_mul, Matrix.mul_assoc]

private theorem gaugeLeftMatrix_maurerCartan (g : Torus2 → S.G) (hg : IsSmoothGauge S g)
    (x : Torus2) (i j : Fin 2) :
    torusPartial i (S.gaugeLeftMatrix g j) x - torusPartial j (S.gaugeLeftMatrix g i) x +
      (S.gaugeLeftMatrix g i x * S.gaugeLeftMatrix g j x -
        S.gaugeLeftMatrix g j x * S.gaugeLeftMatrix g i x) = 0 := by
  rw [S.torusPartial_gaugeLeftMatrix g hg, S.torusPartial_gaugeLeftMatrix g hg,
    torusPartial_commute_lift (show ContDiff ℝ 2 (gaugeMatrix S g ∘ torusProj) from
      hg.of_le (by simp)) i j x]
  abel

private theorem torusPartial_gaugeLeftMaurerCartan (g : Torus2 → S.G)
    (hg : IsSmoothGauge S g) (x : Torus2) (i j : Fin 2) :
    torusPartial i (fun y => S.gaugeLeftMaurerCartan g y j) x =
      S.iotaLeftInverse (torusPartial i (S.gaugeLeftMatrix g j) x) := by
  obtain ⟨z, rfl⟩ := torusProj_surjective x
  have hQ := (S.differentiable_gaugeLeftMatrix_comp g hg j) z
  have h := S.iotaLeftInverse.hasFDerivAt.comp z hQ.hasFDerivAt
  change HasFDerivAt ((fun y => S.gaugeLeftMaurerCartan g y j) ∘ torusProj) _ z at h
  rw [torusPartial_torusProj h.differentiableAt, torusPartial_torusProj hQ, h.fderiv]
  rfl

private theorem differentiable_gaugeLeftMaurerCartan_comp (g : Torus2 → S.G)
    (hg : IsSmoothGauge S g) :
    Differentiable ℝ (S.gaugeLeftMaurerCartan g ∘ torusProj) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.toContinuousLinearMap
  exact L.differentiable.comp (differentiable_pi.mpr fun j =>
    S.iotaLeftInverse.differentiable.comp (S.differentiable_gaugeLeftMatrix_comp g hg j))

/-- The left Maurer–Cartan form of an actual smooth gauge is flat. -/
theorem gaugeLeftMaurerCartan_flat (g : Torus2 → S.G) (hg : IsSmoothGauge S g)
    (x : Torus2) (i j : Fin 2) :
    torusPartial i (fun y => S.gaugeLeftMaurerCartan g y j) x -
      torusPartial j (fun y => S.gaugeLeftMaurerCartan g y i) x +
      S.bracket (S.gaugeLeftMaurerCartan g x i) (S.gaugeLeftMaurerCartan g x j) = 0 := by
  have hbr : S.ι (S.bracket (S.gaugeLeftMaurerCartan g x i) (S.gaugeLeftMaurerCartan g x j)) =
      S.gaugeLeftMatrix g i x * S.gaugeLeftMatrix g j x -
        S.gaugeLeftMatrix g j x * S.gaugeLeftMatrix g i x := by
    rw [S.ι_bracket, S.iota_gaugeLeftMaurerCartan g hg, S.iota_gaugeLeftMaurerCartan g hg]
    rfl
  rw [S.torusPartial_gaugeLeftMaurerCartan g hg, S.torusPartial_gaugeLeftMaurerCartan g hg,
    ← S.iotaLeftInverse_iota (S.bracket (S.gaugeLeftMaurerCartan g x i)
      (S.gaugeLeftMaurerCartan g x j)), hbr, ← map_sub, ← map_add,
    S.gaugeLeftMatrix_maurerCartan g hg, map_zero]

/-- Curvature of the actual gauge action is the adjoint action on curvature. -/
theorem curvature_matrixGaugeActionConn (g : Torus2 → S.G) (hg : IsSmoothGauge S g)
    (A : Torus2 → OneFormVal 𝔤) (hA : Differentiable ℝ (A ∘ torusProj))
    (x : Torus2) (i j : Fin 2) :
    curvature S (S.matrixGaugeActionConn g A) x i j =
      S.matrixAdjointOperator (g x) (curvature S A x i j) := by
  rw [S.matrixGaugeActionConn_eq_transformedConnection g hg A]
  exact TemporalGauge.transformed_curvature S (fun y => S.matrixAdjointOperator (g y))
    (S.gaugeLeftMaurerCartan g) A (S.differentiable_matrixAdjointOperator_comp g hg)
    (S.differentiable_gaugeLeftMaurerCartan_comp g hg) hA x i j
    (S.torusPartial_matrixAdjointOperator g hg x) (S.matrixAdjointOperator_bracket (g x))
    (S.gaugeLeftMaurerCartan_flat g hg x i j)

/-- Covariant curvature divergence also transforms by the actual adjoint action. -/
theorem covDivCurvature_matrixGaugeActionConn (g : Torus2 → S.G) (hg : IsSmoothGauge S g)
    (A : Torus2 → OneFormVal 𝔤) (hA : ContDiff ℝ 2 (A ∘ torusProj))
    (x : Torus2) (i : Fin 2) :
    covDivCurvature S (S.matrixGaugeActionConn g A) x i =
      S.matrixAdjointOperator (g x) (covDivCurvature S A x i) := by
  rw [S.matrixGaugeActionConn_eq_transformedConnection g hg A]
  exact TemporalGauge.transformed_covDivCurvature S (fun y => S.matrixAdjointOperator (g y))
    (S.gaugeLeftMaurerCartan g) A (S.differentiable_matrixAdjointOperator_comp g hg)
    (S.differentiable_gaugeLeftMaurerCartan_comp g hg) hA
    (S.torusPartial_matrixAdjointOperator g hg) (fun y => S.matrixAdjointOperator_bracket (g y))
    (S.gaugeLeftMaurerCartan_flat g hg) x i

/-- `Ad_k` preserves the norm (`S.inner_Ad`). -/
theorem norm_matrixAdjointOperator_apply (k : S.G) (X : 𝔤) :
    ‖S.matrixAdjointOperator k X‖ = ‖X‖ := by
  have hi := S.inner_Ad k.1 k.2 X X (S.matrixAdjointOperator k X)
    (S.matrixAdjointOperator k X) (S.iota_matrixAdjointOperator k X)
    (S.iota_matrixAdjointOperator k X)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hi
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hi

/-- `ρ(k)` preserves the extended norm (same proof as `YMHSetting.norm_ρ_apply`). -/
theorem enorm_ρ_apply (k : S.G) (v : V) : ‖S.ρ k v‖ₑ = ‖v‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, (S.ρ k).norm_map v]

theorem twoFormNorm_matrixAdjointOperator (k : S.G) (Q : Fin 2 → Fin 2 → 𝔤) :
    twoFormNorm (fun i j => S.matrixAdjointOperator k (Q i j)) = twoFormNorm Q := by
  simp only [twoFormNorm, S.norm_matrixAdjointOperator_apply]

/-- `|F_{g•A}(x)| = |F_A(x)|` for the actual smooth action. -/
theorem twoFormNorm_curvature_matrixGaugeActionConn (g : Torus2 → S.G)
    (hg : IsSmoothGauge S g) {A : Torus2 → OneFormVal 𝔤}
    (hA : Differentiable ℝ (A ∘ torusProj)) (x : Torus2) :
    twoFormNorm (curvature S (S.matrixGaugeActionConn g A) x) =
      twoFormNorm (curvature S A x) := by
  have h : curvature S (S.matrixGaugeActionConn g A) x =
      fun i j => S.matrixAdjointOperator (g x) (curvature S A x i j) :=
    funext fun i => funext fun j => S.curvature_matrixGaugeActionConn g hg A hA x i j
  rw [h, twoFormNorm_matrixAdjointOperator]

/-- `|∇_{g•A}^* F_{g•A}(x)| = |∇_A^* F_A(x)|` for the actual smooth action. -/
theorem norm_covDivCurvature_matrixGaugeActionConn (g : Torus2 → S.G)
    (hg : IsSmoothGauge S g) {A : Torus2 → OneFormVal 𝔤}
    (hA : ContDiff ℝ 2 (A ∘ torusProj)) (x : Torus2) :
    ‖covDivCurvature S (S.matrixGaugeActionConn g A) x‖ = ‖covDivCurvature S A x‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  simp only [S.covDivCurvature_matrixGaugeActionConn g hg A hA x,
    S.norm_matrixAdjointOperator_apply]

/-- `∇_{g•A,i} F_{g•A} = Ad_g ∇_{A,i} F_A` componentwise, for the actual smooth action. -/
theorem covDTwoForm_curvature_matrixGaugeActionConn (g : Torus2 → S.G)
    (hg : IsSmoothGauge S g) {A : Torus2 → OneFormVal 𝔤}
    (hA : ContDiff ℝ 2 (A ∘ torusProj)) (i : Fin 2) (x : Torus2) :
    covDTwoForm S.bracket (S.matrixGaugeActionConn g A) i
        (curvature S (S.matrixGaugeActionConn g A)) x =
      fun j k => S.matrixAdjointOperator (g x)
        (covDTwoForm S.bracket A i (curvature S A) x j k) := by
  funext j k
  have hF : (fun y => curvature S (S.matrixGaugeActionConn g A) y j k) =
      fun y => S.matrixAdjointOperator (g y) (curvature S A y j k) :=
    funext fun y =>
      S.curvature_matrixGaugeActionConn g hg A (hA.differentiable (by simp)) y j k
  change covD S.bracket (S.matrixGaugeActionConn g A) i
    (fun y => curvature S (S.matrixGaugeActionConn g A) y j k) x = _
  rw [hF]
  exact S.covD_matrixGaugeActionConn g hg A
    ((contDiff_curvature S (m := 1) hA j k).differentiable (by simp)) i x

theorem twoFormNorm_covDTwoForm_curvature_matrixGaugeActionConn (g : Torus2 → S.G)
    (hg : IsSmoothGauge S g) {A : Torus2 → OneFormVal 𝔤}
    (hA : ContDiff ℝ 2 (A ∘ torusProj)) (i : Fin 2) (x : Torus2) :
    twoFormNorm (covDTwoForm S.bracket (S.matrixGaugeActionConn g A) i
        (curvature S (S.matrixGaugeActionConn g A)) x) =
      twoFormNorm (covDTwoForm S.bracket A i (curvature S A) x) := by
  rw [S.covDTwoForm_curvature_matrixGaugeActionConn g hg hA i x,
    twoFormNorm_matrixAdjointOperator]

/-- `gaugeInvNormOf` (L1931) agrees for flows related at every `s ∈ (0, 1]` by the actual smooth
action of one smooth gauge `g`. Internal helper for `lemma:invnorm-well-def`. -/
theorem gaugeInvNormOf_eq_of_matrixGaugeAction (κ : ℝ) (g : Torus2 → S.G)
    (hg : IsSmoothGauge S g) {B B' : ℝ → Torus2 → OneFormVal 𝔤} {Ψ Ψ' : ℝ → Torus2 → V}
    (hB : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ContDiff ℝ 2 (B s ∘ torusProj))
    (hB' : ∀ s ∈ Set.Ioc (0 : ℝ) 1, B' s = S.matrixGaugeActionConn g (B s))
    (hΨ' : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ x, Ψ' s x = S.ρ (g x) (Ψ s x)) :
    gaugeInvNormOf S κ B' Ψ' = gaugeInvNormOf S κ B Ψ := by
  unfold gaugeInvNormOf
  refine iSup_congr fun s => iSup_congr fun hs => ?_
  rw [hB' s hs]
  simp only [S.twoFormNorm_curvature_matrixGaugeActionConn g hg
      ((hB s hs).differentiable (by simp)),
    S.twoFormNorm_covDTwoForm_curvature_matrixGaugeActionConn g hg (hB s hs), hΨ' s hs,
    enorm_ρ_apply]

theorem gaugeInvNormOf_matrixGaugeAction (κ : ℝ) (g : Torus2 → S.G)
    (hg : IsSmoothGauge S g) {B : ℝ → Torus2 → OneFormVal 𝔤} (Ψ : ℝ → Torus2 → V)
    (hB : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ContDiff ℝ 2 (B s ∘ torusProj)) :
    gaugeInvNormOf S κ (fun s => S.matrixGaugeActionConn g (B s))
        (fun s x => S.ρ (g x) (Ψ s x)) = gaugeInvNormOf S κ B Ψ :=
  S.gaugeInvNormOf_eq_of_matrixGaugeAction κ g hg hB (fun _ _ => rfl) (fun _ _ _ => rfl)

/-- The two weighted bounds of `IsInitialClassFlow` (L1652–1655) transfer along the actual
smooth action. -/
theorem initialClassBounds_iff_of_matrixGaugeAction (κ T : ℝ) (g : Torus2 → S.G)
    (hg : IsSmoothGauge S g) {B B' : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ∀ t ∈ Set.Ioc (0 : ℝ) T, ContDiff ℝ 2 (B t ∘ torusProj))
    (hB' : ∀ t ∈ Set.Ioc (0 : ℝ) T, B' t = S.matrixGaugeActionConn g (B t)) :
    ((∃ C : ℝ, ∀ t ∈ Set.Ioc 0 T, ∀ x : Torus2,
        t ^ ((1 + κ) / 2) * twoFormNorm (curvature S (B' t) x) ≤ C) ↔
      ∃ C : ℝ, ∀ t ∈ Set.Ioc 0 T, ∀ x : Torus2,
        t ^ ((1 + κ) / 2) * twoFormNorm (curvature S (B t) x) ≤ C) ∧
    ((∃ C : ℝ, ∀ t ∈ Set.Ioc 0 T, ∀ x : Torus2,
        t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B' t) x‖ ≤ C) ↔
      ∃ C : ℝ, ∀ t ∈ Set.Ioc 0 T, ∀ x : Torus2,
        t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ C) := by
  have hF (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) T) (x : Torus2) :
      twoFormNorm (curvature S (B' t) x) = twoFormNorm (curvature S (B t) x) := by
    rw [hB' t ht]
    exact S.twoFormNorm_curvature_matrixGaugeActionConn g hg
      ((hB t ht).differentiable (by simp)) x
  have hD (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) T) (x : Torus2) :
      ‖covDivCurvature S (B' t) x‖ = ‖covDivCurvature S (B t) x‖ := by
    rw [hB' t ht]
    exact S.norm_covDivCurvature_matrixGaugeActionConn g hg (hB t ht) x
  refine ⟨⟨fun ⟨C, hC⟩ => ⟨C, fun t ht x => ?_⟩, fun ⟨C, hC⟩ => ⟨C, fun t ht x => ?_⟩⟩,
    ⟨fun ⟨C, hC⟩ => ⟨C, fun t ht x => ?_⟩, fun ⟨C, hC⟩ => ⟨C, fun t ht x => ?_⟩⟩⟩
  · rw [← hF t ht x]; exact hC t ht x
  · rw [hF t ht x]; exact hC t ht x
  · rw [← hD t ht x]; exact hC t ht x
  · rw [hD t ht x]; exact hC t ht x

end YMHSetting

end YangMillsGlobal
