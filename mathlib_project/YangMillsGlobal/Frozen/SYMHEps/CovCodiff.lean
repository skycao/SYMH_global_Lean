/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `covCodiff_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Setting.CovD

/-!
# The covariant codifferential ∇_A^* on one-forms (frozen)

Source: `Yang-Mills_Global.tex` L1709–1710 against the coordinate form L7698–7699; R-028 (1).
Approval: `formalization/RULINGS.md#A-013`.
-/

@[expose] public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The covariant codifferential of an E-valued one-form, ∇_A^* C = −Σ_j ∇_{A,j} C_j (the sign
for which L1709–1710 agree with the coordinate form L7698–7699; R-028 (1)). -/
noncomputable def covCodiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤) (C : Torus2 → OneFormVal E)
    (x : Torus2) : E :=
  -∑ j : Fin 2, covD act A j (fun y => C y j) x

end YangMillsGlobal

end
