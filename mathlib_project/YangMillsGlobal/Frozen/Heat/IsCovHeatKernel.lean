/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `isCovHeatKernel_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.Heat.IsFundamentalSolOn
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.TorusProj

/-!
# The covariant heat kernel 𝔭_B (frozen)

Source: `Yang-Mills_Global.tex` L1442, L1453–1465 (`kernel:def-kernels`); R-021.
Existence and uniqueness on the domain are the separate anchor
`existsUnique_isCovHeatKernel_v1` (R-014). Approval: `formalization/RULINGS.md#A-008`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- `p` is the covariant heat kernel 𝔭_B(s, y; t, x; E) on 0 < s < t ≤ T (`kernel:def-kernels`,
L1453–1465): the fundamental solution of (∂_t − Δ_B) φ = 0 (L1442). -/
def IsCovHeatKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (T : ℝ)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) : Prop :=
  IsFundamentalSolOn (fun t => covLap act (B t)) T p

end YangMillsGlobal

end
