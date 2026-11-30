/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `symhEpsRhsConn_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Renorm.Bil
public import YangMillsGlobal.Frozen.Setting.CovDivCurvature
public import YangMillsGlobal.Frozen.SYMHEps.CovCodiff

/-!
# The right-hand side of the A-equation of SYMH-ε (frozen)

Source: `Yang-Mills_Global.tex` L1709 (`main:eq-SYMH-eps`); R-028.
Approval: `formalization/RULINGS.md#A-013`.
-/

@[expose] public section

open scoped TensorProduct

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The right-hand side of the A-equation of SYMH-ε at one time (`main:eq-SYMH-eps`, L1709):
−∇_A^* F_A − ∇_A ∇_A^* (A − B) + 𝐁(Φ ⊗ ∇_A Φ) + C^A(A − B) + ξε, where (∇_A f)_k = ∇_{A,k} f,
𝐁(Φ ⊗ ∇_A Φ)_k = 𝐁(Φ ⊗ ∇_{A,k} Φ) and C^A acts componentwise. -/
noncomputable def symhEpsRhsConn (S : YMHSetting n 𝔤 V) (CA : 𝔤 →ₗ[ℝ] 𝔤)
    (A B : Torus2 → OneFormVal 𝔤) (Φ : Torus2 → V) (ξε : Torus2 → OneFormVal 𝔤)
    (x : Torus2) : OneFormVal 𝔤 :=
  -covDivCurvature S A x
    - WithLp.toLp 2 (fun k => covD S.bracket A k (covCodiff S.bracket A (fun y => A y - B y)) x)
    + WithLp.toLp 2 (fun k =>
        bil S (Φ x ⊗ₜ[ℝ] covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A k Φ x))
    + WithLp.toLp 2 (fun k => CA ((A x - B x) k))
    + ξε x

end YangMillsGlobal

end
