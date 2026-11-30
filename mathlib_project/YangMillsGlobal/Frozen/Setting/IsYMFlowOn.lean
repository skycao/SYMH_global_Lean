/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `isYMFlowOn_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.Matrix
public import YangMillsGlobal.Frozen.Setting.CovDivCurvature
public import YangMillsGlobal.Frozen.Setting.OneFormVal
public import YangMillsGlobal.Frozen.Setting.Torus2
public import YangMillsGlobal.Frozen.Setting.TorusProj
public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-!
# Smooth Yang–Mills gradient flow (frozen)

Source: `Yang-Mills_Global.tex` L1095–1099 (`e:YMHF`), R-013.
Approval: `formalization/RULINGS.md#A-003`.
-/

@[expose] public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- `B` is a smooth Yang–Mills gradient flow ∂_t B = −∇_B^* F_B (L1098) on `I × 𝕋²`, where `I`
is an interval of times: `B` is C^∞ on `I × 𝕋²` (through the covering map) and solves the
equation at interior times (at endpoints of `I` it then holds by continuity). Only the values
of `B` on `I × 𝕋²` matter. -/
def IsYMFlowOn (S : YMHSetting n 𝔤 V) (I : Set ℝ) (B : ℝ → Torus2 → OneFormVal 𝔤) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2)) (I ×ˢ Set.univ) ∧
  ∀ t ∈ interior I, ∀ x : Torus2,
    HasDerivAt (fun s => B s x) (-covDivCurvature S (B t) x) t

end YangMillsGlobal

end
