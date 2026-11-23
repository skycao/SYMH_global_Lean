module

public import YangMillsGlobal.InvNorm.GaugeCovarianceHiggs
public import YangMillsGlobal.YMFlow.RoughBackground
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import YangMillsGlobal.Gauge.MatrixGaugeTangent
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.InvNorm.RelativeGaugeDeTurck
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.Prelim.CovariantCommutators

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

end YangMillsGlobal.YMHSetting

end
