/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `covLap_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Setting.CovD

/-!
# Covariant Laplacian (frozen)

Source: `Yang-Mills_Global.tex` L1108. Approval: `formalization/RULINGS.md#A-008`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Covariant Laplacian Δ_A φ = Σ_j ∇_{A,j} ∇_{A,j} φ on E-valued maps (L1108, flat metric).
Meaningful for twice differentiable φ and differentiable A. -/
noncomputable def covLap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤) (φ : Torus2 → E) (x : Torus2) : E :=
  ∑ j : Fin 2, covD act A j (covD act A j φ) x

end YangMillsGlobal

end
