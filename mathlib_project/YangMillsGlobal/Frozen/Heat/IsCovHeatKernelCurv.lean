/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `isCovHeatKernelCurv_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import YangMillsGlobal.Frozen.Heat.CovLapCurv
public import YangMillsGlobal.Frozen.Heat.IsFundamentalSolOn
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.Curvature
public import YangMillsGlobal.Frozen.Setting.TorusProj

/-!
# The covariant heat kernel 𝔮_B (frozen)

Source: `Yang-Mills_Global.tex` L1443, L1448, L1453–1465 (`kernel:def-kernels`); R-021.
Existence and uniqueness on the domain are the separate anchor
`existsUnique_isCovHeatKernelCurv_v1` (R-014). Approval: `formalization/RULINGS.md#A-008`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- `q` is the covariant heat kernel 𝔮_B(s, y; t, x; E²) on 0 < s < t ≤ T (`kernel:def-kernels`,
L1453–1465): the fundamental solution of (∂_t − Δ_B) ψ = 2 F_B ψ on E-valued one-forms (L1443,
L1448). -/
def IsCovHeatKernelCurv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (T : ℝ)
    (B : ℝ → Torus2 → OneFormVal 𝔤)
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E) : Prop :=
  IsFundamentalSolOn (fun t => covLapCurv S act (B t)) T q

end YangMillsGlobal

end
