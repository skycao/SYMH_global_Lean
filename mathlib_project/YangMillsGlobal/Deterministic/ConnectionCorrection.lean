module

public import YangMillsGlobal.Frozen.Renorm.Bil
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.TorusProj

import YangMillsGlobal.Prelim.GeometricIdentities

/-! # Pointwise expansion of the Higgs current

Internal helpers for #103 on the current `𝔅(H ⊗ ∇_{B+S} H)` in
`Yang-Mills_Global.tex` L7119–7122.
-/

public section

open scoped TensorProduct

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal pointwise expansion of the Higgs current at the start of the proof of
`lemma:bil-covd-higgsdet-higgsdet-replace-shiggsdet` (L7119–7122):
`𝔅(H ⊗ ∇_A H) = 𝔅(u ⊗ ∇_A u) + 𝔅(w ⊗ ∇_A u) + 𝔅(H ⊗ ∇_A w)` for `H = u + w`, with
`u = h⁺`, `w = h_lin + h_rem` and `A = B + S`. Both differentiability hypotheses are needed. -/
theorem bil_tmul_covD_add_split (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    {u w : Torus2 → V} (hu : Differentiable ℝ (u ∘ torusProj))
    (hw : Differentiable ℝ (w ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    bil S ((u + w) x ⊗ₜ[ℝ]
        covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A j (u + w) x) =
      bil S (u x ⊗ₜ[ℝ] covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A j u x)
        + bil S (w x ⊗ₜ[ℝ] covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A j u x)
        + bil S ((u + w) x ⊗ₜ[ℝ]
            covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A j w x) := by
  have hcov : covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A j (u + w) x =
      covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A j u x +
        covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A j w x := by
    simp only [covD, torusPartial_add_lift hu hw, Pi.add_apply, map_add]
    abel
  rw [hcov, TensorProduct.tmul_add, map_add, Pi.add_apply, TensorProduct.add_tmul, map_add]

/-- Internal one-form version of `bil_tmul_covD_add_split`, for the norm estimates on the
current `𝔅(H ⊗ ∇_A H)` as a one-form (cf. the frozen current in
`Frozen/SYMHEps/SymhEpsRhsConn.lean`). -/
theorem bil_current_add_split (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    {u w : Torus2 → V} (hu : Differentiable ℝ (u ∘ torusProj))
    (hw : Differentiable ℝ (w ∘ torusProj)) (x : Torus2) :
    (WithLp.toLp 2 fun k =>
        bil S ((u + w) x ⊗ₜ[ℝ] covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A k (u + w) x)
        : OneFormVal 𝔤) =
      (WithLp.toLp 2 fun k =>
        bil S (u x ⊗ₜ[ℝ] covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A k u x))
      + (WithLp.toLp 2 fun k =>
        bil S (w x ⊗ₜ[ℝ] covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A k u x))
      + (WithLp.toLp 2 fun k =>
        bil S ((u + w) x ⊗ₜ[ℝ] covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A k w x)) := by
  simp only [bil_tmul_covD_add_split S A hu hw, ← WithLp.toLp_add]
  rfl

end YangMillsGlobal
