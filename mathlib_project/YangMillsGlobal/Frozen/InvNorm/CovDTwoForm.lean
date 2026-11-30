/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `covDTwoForm_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Setting.CovD

/-!
# The covariant derivative of a two-form, componentwise (frozen)

Source: `Yang-Mills_Global.tex` L1050–1056, L2540–2545, L1931 (∇_B F_B); R-022 (2), R-024 (1).
Approval: `formalization/RULINGS.md#A-011`.
-/

@[expose] public section

open scoped ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The covariant derivative ∇_{A,i} of an E-valued two-form, acting componentwise:
(∇_{A,i} Q)_{jk} = ∇_{A,i} Q_{jk} (as for one-forms, R-022 (2); used for ∇_B F_B, R-024 (1)). -/
noncomputable def covDTwoForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤) (i : Fin 2)
    (Q : Torus2 → Fin 2 → Fin 2 → E) (x : Torus2) : Fin 2 → Fin 2 → E :=
  fun j k => covD act A i (fun y => Q y j k) x

end YangMillsGlobal

end
