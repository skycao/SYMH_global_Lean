/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `curvature_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.Matrix
public import YangMillsGlobal.Frozen.Setting.OneFormVal
public import YangMillsGlobal.Frozen.Setting.Torus2
public import YangMillsGlobal.Frozen.Setting.TorusPartial
public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-!
# Curvature (frozen)

Source: `Yang-Mills_Global.tex` L1057–1065 (explicit formula L1064).
Approval: `formalization/RULINGS.md#A-003`.
-/

@[expose] public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Curvature F_{A,jk} = ∂_j A_k − ∂_k A_j + [A_j, A_k] (L1064), for differentiable A
(not for distributional A). -/
noncomputable def curvature (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    (x : Torus2) (j k : Fin 2) : 𝔤 :=
  torusPartial j (fun y => A y k) x - torusPartial k (fun y => A y j) x +
    S.bracket (A x j) (A x k)

end YangMillsGlobal

end
