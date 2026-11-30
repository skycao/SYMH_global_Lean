/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `littleHolderSpaceLtOne_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import YangMillsGlobal.Frozen.Analysis.HolderNormLtOne
public import YangMillsGlobal.Frozen.Setting.TorusProj

/-!
# The little Hölder space for 0 < α < 1 (frozen)

Source: `Yang-Mills_Global.tex` L3414–3415 (`def:Holder-space`), 0 < α < 1.
Approval: `formalization/RULINGS.md#A-006`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

/-- The little Hölder space at 0 < α < 1 (L3415): finite Hölder norm and approximation
in that norm by smooth E-valued functions on the torus. -/
def littleHolderSpaceLtOne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (α : ℝ) :
    Set (Torus2 → E) :=
  {f | holderNormLtOne α f < ⊤ ∧ ∃ fseq : ℕ → Torus2 → E,
    (∀ k, ContDiff ℝ (⊤ : ℕ∞) (fseq k ∘ torusProj)) ∧
    Filter.Tendsto (fun k => holderNormLtOne α (f - fseq k)) Filter.atTop (𝓝 0)}

end YangMillsGlobal

end
