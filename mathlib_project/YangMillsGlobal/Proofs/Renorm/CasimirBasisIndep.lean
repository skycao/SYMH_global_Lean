/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Renorm.CasimirGG
public import YangMillsGlobal.Frozen.Renorm.CasimirGV
public import YangMillsGlobal.Frozen.Renorm.CasimirVG

/-!
# Provider for the frozen anchor `casimir_basis_indep_v1`

This module proves `YangMillsGlobal.Proofs.casimir_basis_indep`, the exact statement of the
frozen anchor `YangMillsGlobal.casimir_basis_indep`
(`YangMillsGlobal/Frozen/Renorm/CasimirBasisIndep.lean`, source L3303–3318; R-027 Q4). Each
Casimir map is the trace Σ_i f(b i)(b i) of a bilinear map f over an orthonormal basis b, and
such a trace does not depend on b (`casimirBasisIndep_sum_onb`, expanding one basis in the
other twice). Proof from the pre-approval audit, F2.

Consumers should use the frozen export `YangMillsGlobal.casimir_basis_indep`, not this module.
-/

public section

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- For a bilinear map f and two orthonormal bases b₁, b₂ of E,
Σ_i f(b₁ i)(b₁ i) = Σ_j f(b₂ j)(b₂ j). -/
theorem casimirBasisIndep_sum_onb {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E →ₗ[ℝ] E →ₗ[ℝ] F)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (b₁ : OrthonormalBasis ι₁ ℝ E)
    (b₂ : OrthonormalBasis ι₂ ℝ E) : ∑ i, f (b₁ i) (b₁ i) = ∑ j, f (b₂ j) (b₂ j) := by
  have h1 : ∀ j, f (b₂ j) = ∑ i, inner ℝ (b₁ i) (b₂ j) • f (b₁ i) := by
    intro j
    conv_lhs => rw [← b₁.sum_repr' (b₂ j)]
    simp [map_sum]
  calc ∑ i, f (b₁ i) (b₁ i)
      = ∑ i, f (b₁ i) (∑ j, inner ℝ (b₂ j) (b₁ i) • b₂ j) := by simp only [b₂.sum_repr']
    _ = ∑ j, ∑ i, inner ℝ (b₁ i) (b₂ j) • f (b₁ i) (b₂ j) := by
        simp only [map_sum, map_smul, real_inner_comm]
        exact Finset.sum_comm
    _ = ∑ j, f (b₂ j) (b₂ j) := by
        simp only [h1, LinearMap.sum_apply, LinearMap.smul_apply]

theorem casimir_basis_indep (S : YMHSetting n 𝔤 V) {ι₁ ι₂ μ₁ μ₂ : Type*} [Fintype ι₁]
    [Fintype ι₂] [Fintype μ₁] [Fintype μ₂] (u₁ : OrthonormalBasis ι₁ ℝ 𝔤)
    (u₂ : OrthonormalBasis ι₂ ℝ 𝔤) (v₁ : OrthonormalBasis μ₁ ℝ V)
    (v₂ : OrthonormalBasis μ₂ ℝ V) :
    casimirGG S u₁ = casimirGG S u₂ ∧ casimirGV S v₁ = casimirGV S v₂ ∧
      casimirVG S u₁ = casimirVG S u₂ := by
  refine ⟨?_, ?_, ?_⟩
  · exact casimirBasisIndep_sum_onb
      ((LinearMap.mul ℝ (𝔤 →ₗ[ℝ] 𝔤) ∘ₗ S.bracket).compl₂ S.bracket) u₁ u₂
  · ext A
    simp only [casimirGV, LinearMap.sum_apply, LinearMap.comp_apply]
    exact casimirBasisIndep_sum_onb
      (((TensorProduct.mk ℝ V V).compr₂ (bil S)).compl₂ (S.ρStar A).toLinearMap) v₁ v₂
  · exact casimirBasisIndep_sum_onb ((LinearMap.mul ℝ (V →ₗ[ℝ] V) ∘ₗ ContinuousLinearMap.coeLM ℝ ∘ₗ
      S.ρStar).compl₂ (ContinuousLinearMap.coeLM ℝ ∘ₗ S.ρStar)) u₁ u₂

end YangMillsGlobal.Proofs

end
