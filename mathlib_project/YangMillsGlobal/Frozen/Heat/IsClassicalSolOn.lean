/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `isClassicalSolOn_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import YangMillsGlobal.Frozen.Setting.TorusProj

/-!
# Classical solutions of linear evolution equations on 𝕋² (frozen)

Source: `Yang-Mills_Global.tex` L1442–1443, L1454–1461, L6232, L6238 ("the solution");
R-021 (7). Approval: `formalization/RULINGS.md#A-008`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

/-- `φ` is a classical solution of ∂_t φ = L(t) φ(t) on `I × 𝕋²` (`I` an interval of times):
`φ` is C^∞ on `I × 𝕋²` (through the covering map) and solves the equation at interior times
(at endpoints of `I` it then holds by continuity when the coefficients are smooth there).
Only the values of `φ` on `I × 𝕋²` matter. -/
def IsClassicalSolOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ → (Torus2 → E) → Torus2 → E) (I : Set ℝ) (φ : ℝ → Torus2 → E) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => φ q.1 (torusProj q.2)) (I ×ˢ Set.univ) ∧
    ∀ t ∈ interior I, ∀ x : Torus2, HasDerivAt (fun r => φ r x) (L t (φ t) x) t

end YangMillsGlobal

end
