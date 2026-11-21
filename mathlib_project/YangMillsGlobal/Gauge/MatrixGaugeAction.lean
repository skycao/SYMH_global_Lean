module

public import YangMillsGlobal.Frozen.Gauge.IsSmoothGaugeActionConn
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Analysis.Normed.Operator.Bilinear
import YangMillsGlobal.Gauge.MatrixGaugeTangent
import YangMillsGlobal.Prelim.CovarianceIdentities
import YangMillsGlobal.YMFlow.TorusCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # The matrix formula for the smooth connection gauge action -/

public section

open scoped Matrix.Norms.Elementwise

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Real square matrices carrying the entrywise gauge norm. -/
abbrev GaugeMatrixSpace (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

noncomputable local instance {n : ℕ} : TopologicalSpace (GaugeMatrixSpace n) :=
  let m : MetricSpace (GaugeMatrixSpace n) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

/-- Matrix multiplication as a continuous bilinear map in the entrywise norm. -/
@[expose] noncomputable def gaugeMatrixMulCLM :
    GaugeMatrixSpace n →L[ℝ] GaugeMatrixSpace n →L[ℝ] GaugeMatrixSpace n :=
  (LinearMap.mul ℝ (GaugeMatrixSpace n)).toContinuousBilinearMap

@[simp] theorem gaugeMatrixMulCLM_apply (A B : GaugeMatrixSpace n) :
    gaugeMatrixMulCLM A B = A * B := rfl

namespace YMHSetting

variable (S : YMHSetting n 𝔤 V)

/-- A continuous linear left inverse to the embedded Lie algebra. -/
@[expose] noncomputable def iotaLeftInverse : GaugeMatrixSpace n →L[ℝ] 𝔤 :=
  let h := S.ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr S.ι_injective)
  (Classical.choose h).toContinuousLinearMap

@[simp] theorem iotaLeftInverse_iota (X : 𝔤) : S.iotaLeftInverse (S.ι X) = X := by
  exact LinearMap.congr_fun (Classical.choose_spec
    (S.ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr S.ι_injective))) X

theorem iota_iotaLeftInverse_of_mem_range {A : GaugeMatrixSpace n}
    (hA : A ∈ LinearMap.range S.ι) : S.ι (S.iotaLeftInverse A) = A := by
  obtain ⟨X, rfl⟩ := hA
  rw [iotaLeftInverse_iota]

/-- Right multiplication in the ambient matrices followed by the Lie algebra retraction. -/
@[expose] noncomputable def matrixRightLieOperator (A : GaugeMatrixSpace n) :
    GaugeMatrixSpace n →L[ℝ] 𝔤 :=
  S.iotaLeftInverse.comp ((LinearMap.mul ℝ (GaugeMatrixSpace n)).flip.toContinuousBilinearMap A)

@[simp] theorem matrixRightLieOperator_apply (A B : GaugeMatrixSpace n) :
    S.matrixRightLieOperator A B = S.iotaLeftInverse (B * A) := rfl

/-- The adjoint action of a gauge element, as a continuous linear map. -/
@[expose] noncomputable def matrixAdjointOperator (g : S.G) : 𝔤 →L[ℝ] 𝔤 :=
  (S.matrixRightLieOperator (g⁻¹).1).comp
    ((gaugeMatrixMulCLM g.1).comp S.ι.toContinuousLinearMap)

theorem iota_matrixAdjointOperator (g : S.G) (X : 𝔤) :
    S.ι (S.matrixAdjointOperator g X) = (g.1 : GaugeMatrixSpace n) * S.ι X * (g⁻¹).1 :=
  S.iota_iotaLeftInverse_of_mem_range (S.conj_mem_range_ι g X)

theorem gaugeMatrix_inv_eq_transpose (g : Torus2 → S.G) (x : Torus2) :
    gaugeMatrix S g⁻¹ x = (gaugeMatrix S g x).transpose := by
  change star (gaugeMatrix S g x) = _
  ext i j
  simp only [Matrix.star_apply, Matrix.transpose_apply, star_trivial]

/-- The right multiplication operator depends linearly on the matrix. -/
@[expose] noncomputable def matrixRightLieOperatorCLM :
    GaugeMatrixSpace n →L[ℝ] GaugeMatrixSpace n →L[ℝ] 𝔤 :=
  ((ContinuousLinearMap.compL ℝ (GaugeMatrixSpace n) (GaugeMatrixSpace n) 𝔤)
    S.iotaLeftInverse).comp ((LinearMap.mul ℝ (GaugeMatrixSpace n)).flip.toContinuousBilinearMap)

@[simp] theorem matrixRightLieOperatorCLM_apply (A : GaugeMatrixSpace n) :
    S.matrixRightLieOperatorCLM A = S.matrixRightLieOperator A := rfl

theorem norm_gaugeElement_matrix_le_one (g : S.G) : ‖(g.1 : GaugeMatrixSpace n)‖ ≤ 1 :=
  entrywise_sup_norm_bound_of_unitary g.1.2

/-- The inverse matrix has the same difference norm in the entrywise metric. -/
theorem norm_sub_gaugeElement_inv_matrix (g h : S.G) :
    ‖((g⁻¹).1 : GaugeMatrixSpace n) - (h⁻¹).1‖ = ‖(g.1 : GaugeMatrixSpace n) - h.1‖ := by
  have hinv (k : S.G) : ((k⁻¹).1 : GaugeMatrixSpace n) = (k.1 : GaugeMatrixSpace n).transpose :=
    S.gaugeMatrix_inv_eq_transpose (fun _ => k) 0
  rw [hinv, hinv, ← Matrix.transpose_sub, Matrix.norm_transpose]

theorem norm_matrixRightLieOperator_inv_le (g : S.G) :
    ‖S.matrixRightLieOperator ((g⁻¹).1 : GaugeMatrixSpace n)‖ ≤ ‖S.matrixRightLieOperatorCLM‖ := by
  rw [← matrixRightLieOperatorCLM_apply]
  refine (S.matrixRightLieOperatorCLM.le_opNorm _).trans ?_
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (S.norm_gaugeElement_matrix_le_one g⁻¹)
      (norm_nonneg S.matrixRightLieOperatorCLM)

theorem norm_sub_matrixRightLieOperator_inv_le (g h : S.G) :
    ‖S.matrixRightLieOperator ((g⁻¹).1 : GaugeMatrixSpace n) -
      S.matrixRightLieOperator ((h⁻¹).1 : GaugeMatrixSpace n)‖ ≤
        ‖S.matrixRightLieOperatorCLM‖ * ‖(g.1 : GaugeMatrixSpace n) - h.1‖ := by
  rw [← matrixRightLieOperatorCLM_apply, ← matrixRightLieOperatorCLM_apply, ← map_sub,
    ← S.norm_sub_gaugeElement_inv_matrix g h]
  exact S.matrixRightLieOperatorCLM.le_opNorm _

theorem norm_matrixAdjointOperator_le_one (g : S.G) : ‖S.matrixAdjointOperator g‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro X
  have hi := S.inner_Ad g.1 g.2 X X (S.matrixAdjointOperator g X) (S.matrixAdjointOperator g X)
    (S.iota_matrixAdjointOperator g X) (S.iota_matrixAdjointOperator g X)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hi
  rw [one_mul]
  nlinarith only [hi, norm_nonneg (S.matrixAdjointOperator g X), norm_nonneg X]

/-- Gauge conjugation is Lipschitz on the compact matrix group in the operator norm. -/
theorem exists_lipschitz_matrixAdjointOperator :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g h : S.G,
      ‖S.matrixAdjointOperator g - S.matrixAdjointOperator h‖ ≤
        C * ‖(g.1 : GaugeMatrixSpace n) - h.1‖ := by
  let R := ‖S.matrixRightLieOperatorCLM‖
  let M := ‖gaugeMatrixMulCLM (n := n)‖ * ‖S.ι.toContinuousLinearMap‖
  have hR₀ : 0 ≤ R := norm_nonneg _
  have hM₀ : 0 ≤ M := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  let L (A : GaugeMatrixSpace n) := (gaugeMatrixMulCLM A).comp S.ι.toContinuousLinearMap
  have hL (A : GaugeMatrixSpace n) : ‖L A‖ ≤ M * ‖A‖ := by
    calc
      _ ≤ ‖gaugeMatrixMulCLM A‖ * ‖S.ι.toContinuousLinearMap‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖gaugeMatrixMulCLM (n := n)‖ * ‖A‖) * ‖S.ι.toContinuousLinearMap‖ :=
        mul_le_mul_of_nonneg_right (gaugeMatrixMulCLM.le_opNorm _) (norm_nonneg _)
      _ = _ := by dsimp only [M]; ring
  have hLd (A B : GaugeMatrixSpace n) : L A - L B = L (A - B) := by
    simp only [L, map_sub, ContinuousLinearMap.sub_comp]
  refine ⟨2 * R * M, by positivity, fun g h => ?_⟩
  let Rg := S.matrixRightLieOperator ((g⁻¹).1 : GaugeMatrixSpace n)
  let Rh := S.matrixRightLieOperator ((h⁻¹).1 : GaugeMatrixSpace n)
  let A : GaugeMatrixSpace n := g.1
  let B : GaugeMatrixSpace n := h.1
  have heq : S.matrixAdjointOperator g - S.matrixAdjointOperator h =
      (Rg - Rh).comp (L A) + Rh.comp (L (A - B)) := by
    rw [← hLd]
    ext X
    simp only [matrixAdjointOperator, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply, map_sub]
    change Rg (L A X) - Rh (L B X) =
      Rg (L A X) - Rh (L A X) + (Rh (L A X) - Rh (L B X))
    abel
  have hg : ‖L A‖ ≤ M := (hL A).trans (by
    simpa using mul_le_mul_of_nonneg_left (S.norm_gaugeElement_matrix_le_one g) hM₀)
  rw [heq]
  calc
    _ ≤ ‖(Rg - Rh).comp (L A)‖ + ‖Rh.comp (L (A - B))‖ := norm_add_le _ _
    _ ≤ ‖Rg - Rh‖ * ‖L A‖ + ‖Rh‖ * ‖L (A - B)‖ :=
      add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ (R * ‖A - B‖) * M + R * (M * ‖A - B‖) :=
      add_le_add
        (mul_le_mul (S.norm_sub_matrixRightLieOperator_inv_le g h) hg (norm_nonneg _) (by positivity))
        (mul_le_mul (S.norm_matrixRightLieOperator_inv_le h) (hL _) (norm_nonneg _) hR₀)
    _ = _ := by ring

theorem torusPartial_gaugeMatrix_mul_inv_mem_range (g : Torus2 → S.G)
    (hg : IsSmoothGauge S g) (x : Torus2) (j : Fin 2) :
    torusPartial j (gaugeMatrix S g) x * gaugeMatrix S g⁻¹ x ∈ LinearMap.range S.ι := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let c (t : ℝ) : S.G := g (torusProj (y + t • Pi.single j (1 : ℝ)))
  have hline : HasDerivAt (fun t : ℝ => y + t • Pi.single j (1 : ℝ)) (Pi.single j 1) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    by_cases hi : i = j
    · subst i
      simpa [Pi.add_apply, Pi.smul_apply] using (hasDerivAt_id' (0 : ℝ)).const_add (y j)
    · simpa [Pi.add_apply, Pi.smul_apply, Pi.single_apply, hi, Ne.symm hi] using
        hasDerivAt_const (0 : ℝ) (y i)
  have hd : DifferentiableAt ℝ (gaugeMatrix S g ∘ torusProj) y := hg.differentiable (by simp) y
  have hLift : HasFDerivAt (gaugeMatrix S g ∘ torusProj)
      (fderiv ℝ (gaugeMatrix S g ∘ torusProj) y) (y + (0 : ℝ) • Pi.single j 1) := by
    simpa only [zero_smul, add_zero] using hd.hasFDerivAt
  have hc : HasDerivAt (fun t => ((c t : Matrix.orthogonalGroup (Fin n) ℝ) :
      GaugeMatrixSpace n)) (torusPartial j (gaugeMatrix S g) (torusProj y)) 0 := by
    rw [torusPartial_torusProj hd]
    exact hLift.comp_hasDerivAt 0 hline
  simpa only [c, zero_smul, add_zero, gaugeMatrix, Pi.inv_apply] using
    S.mul_inv_mem_range_ι_of_hasDerivAt c hc

/-- The smooth connection action in the given Lie algebra carrier. -/
@[expose] noncomputable def matrixGaugeActionConn (g : Torus2 → S.G)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2) : OneFormVal 𝔤 :=
  WithLp.toLp 2 fun j =>
    S.matrixAdjointOperator (g x) (A x j) -
      S.matrixRightLieOperator (gaugeMatrix S g⁻¹ x) (torusPartial j (gaugeMatrix S g) x)

theorem isSmoothGaugeActionConn_matrixGaugeActionConn (g : Torus2 → S.G) (hg : IsSmoothGauge S g)
    (A : Torus2 → OneFormVal 𝔤) : IsSmoothGaugeActionConn S g A (S.matrixGaugeActionConn g A) := by
  refine ⟨hg, fun x j => ?_⟩
  change S.ι (S.matrixAdjointOperator (g x) (A x j) -
    S.matrixRightLieOperator (gaugeMatrix S g⁻¹ x) (torusPartial j (gaugeMatrix S g) x)) = _
  rw [map_sub, iota_matrixAdjointOperator, matrixRightLieOperator_apply,
    S.iota_iotaLeftInverse_of_mem_range (S.torusPartial_gaugeMatrix_mul_inv_mem_range g hg x j)]
  rfl

end YMHSetting

end YangMillsGlobal

end
