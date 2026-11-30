/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `covDivCurvature_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.Matrix
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.Curvature
public import YangMillsGlobal.Frozen.Setting.OneFormVal
public import YangMillsGlobal.Frozen.Setting.Torus2
public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-!
# Covariant divergence of the curvature (frozen)

Source: `Yang-Mills_Global.tex` L2629–2634 (`notation:covariant-divergence-two-form`).
Approval: `formalization/RULINGS.md#A-003`.
-/

@[expose] public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Covariant divergence of the curvature, (∇_A^* F_A)_i = −Σ_j ∇_{A,j} (F_A)_{ji} (L2632). -/
noncomputable def covDivCurvature (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    (x : Torus2) : OneFormVal 𝔤 :=
  WithLp.toLp 2 fun i => -∑ j : Fin 2, covD S.bracket A j (fun y => curvature S A y j i) x

end YangMillsGlobal

end
