/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `covLapOneForm_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.Setting.CovD

/-!
# Covariant Laplacian on one-forms, componentwise (frozen)

Source: `Yang-Mills_Global.tex` L1443; R-021 (8). Approval: `formalization/RULINGS.md#A-008`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The covariant Laplacian on E-valued one-forms, acting componentwise:
(Δ_A ψ)_i = Δ_A ψ_i (L1443; R-021 (8)). -/
noncomputable def covLapOneForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤) (ψ : Torus2 → OneFormVal E)
    (x : Torus2) : OneFormVal E :=
  WithLp.toLp 2 fun i => covLap act A (fun y => ψ y i) x

end YangMillsGlobal

end
