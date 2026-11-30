/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `curvAct_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Setting.Curvature

/-!
# The curvature acting on E² (frozen)

Source: `Yang-Mills_Global.tex` L1450; R-021 (8). Approval: `formalization/RULINGS.md#A-008`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The curvature F_A(x) acting on X ∈ E²: (F_A X)_i = Σ_ℓ act((F_A)_{iℓ}) X_ℓ (L1450;
R-021 (8)). -/
noncomputable def curvAct {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤)
    (x : Torus2) (X : OneFormVal E) : OneFormVal E :=
  WithLp.toLp 2 fun i => ∑ l : Fin 2, act (curvature S A x i l) (X l)

end YangMillsGlobal

end
