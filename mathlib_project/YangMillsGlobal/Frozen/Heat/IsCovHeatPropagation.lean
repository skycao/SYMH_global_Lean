/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `isCovHeatPropagation_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import YangMillsGlobal.Frozen.Analysis.IsContNegHolderOn
public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.Heat.IsPropagationFrom
public import YangMillsGlobal.Frozen.Setting.CovD

/-!
# The covariant heat propagator e^{sΔ_A} (frozen)

Source: `Yang-Mills_Global.tex` L6236–6240 (`notation:linear-propagation`); R-021.
Existence and uniqueness on the domain are the separate anchor
`existsUnique_isCovHeatPropagation_v1` (R-014). Approval: `formalization/RULINGS.md#A-008`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- e^{sΔ_A} v₀ = v(s) for s ∈ (0, T] (`notation:linear-propagation`, L6236–6240), relative to
the given Yang–Mills flow B (R-021 (1)): `v` solves (∂_t − Δ_B) v = 0 with v(0) = v₀ in the
sense of `IsPropagationFrom`. -/
def IsCovHeatPropagation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (κ T : ℝ) (B : ℝ → Torus2 → OneFormVal 𝔤) (v₀ : TestDual E)
    (v : ℝ → Torus2 → E) : Prop :=
  IsPropagationFrom (fun t => covLap act (B t)) κ T v₀ v

end YangMillsGlobal

end
