/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `covDOneForm_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Setting.CovD

/-!
# The covariant derivative of a one-form, componentwise (frozen)

Source: `Yang-Mills_Global.tex` L1050–1056, L2601, L6249–6252 (`defn:covariant_Holder`);
R-022 (2). Approval: `formalization/RULINGS.md#A-009`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The covariant derivative ∇_{A,i} of an E-valued one-form, acting componentwise:
(∇_{A,i} ψ)_j = ∇_{A,i} ψ_j (R-022 (2)). -/
noncomputable def covDOneForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤) (i : Fin 2)
    (ψ : Torus2 → OneFormVal E) (x : Torus2) : OneFormVal E :=
  WithLp.toLp 2 fun j => covD act A i (fun y => ψ y j) x

end YangMillsGlobal

end
