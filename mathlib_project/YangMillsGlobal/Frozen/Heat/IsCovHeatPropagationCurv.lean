/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `isCovHeatPropagationCurv_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import YangMillsGlobal.Frozen.Analysis.IsContNegHolderOn
public import YangMillsGlobal.Frozen.Heat.CovLapCurv
public import YangMillsGlobal.Frozen.Heat.IsPropagationFrom
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.Curvature

/-!
# The covariant heat propagator e^{sΔ^F_A} (frozen)

Source: `Yang-Mills_Global.tex` L6230–6234 (`notation:linear-propagation`); R-021.
Existence and uniqueness on the domain are the separate anchor
`existsUnique_isCovHeatPropagationCurv_v1` (R-014). Approval: `formalization/RULINGS.md#A-008`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- e^{sΔ^F_A} u₀ = u(s) for s ∈ (0, T] (`notation:linear-propagation`, L6230–6234), relative to
the given Yang–Mills flow B (R-021 (1)): the E-valued one-form `u` solves
(∂_t − Δ_B − 2 F_B) u = 0 with u(0) = u₀ in the sense of `IsPropagationFrom`. -/
def IsCovHeatPropagationCurv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (κ T : ℝ)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (u₀ : TestDual (OneFormVal E))
    (u : ℝ → Torus2 → OneFormVal E) : Prop :=
  IsPropagationFrom (fun t => covLapCurv S act (B t)) κ T u₀ u

end YangMillsGlobal

end
