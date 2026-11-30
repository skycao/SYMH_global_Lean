/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Setting.CovD

/-! # Ordered covariant derivatives -/

@[expose] public section

namespace YangMillsGlobal

variable {𝔨 E : Type*}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Ordered covariant differentiation. The head acts last, so the word
`[k, j, i]` denotes `D_k D_j D_i`. -/
noncomputable def covariantDerivativeWord (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔨) (u : Torus2 → E) : List (Fin 2) → Torus2 → E
  | [] => u
  | i :: w => covD act A i (covariantDerivativeWord act A u w)

end YangMillsGlobal

end
