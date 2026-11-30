/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `noiseSpace_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import YangMillsGlobal.Frozen.Setting.OneFormVal

/-!
# The noise space 𝒴 = 𝔤² ⊕ V (frozen)

Source: `Yang-Mills_Global.tex` L8214 (definition of 𝒴), L9250–9258
(`local:notation-Y-valued-objects`).
Approval: `formalization/RULINGS.md#A-005`.
-/

@[expose] public section

open scoped Topology ENNReal NNReal

namespace YangMillsGlobal

/-- The noise space 𝒴 = 𝔤² ⊕ V with the orthogonal-sum inner product
⟨(C, Φ), (D, Ψ)⟩ = ⟨C, D⟩_{𝔤²} + ⟨Φ, Ψ⟩_V (L9255). -/
abbrev NoiseSpace (𝔤 V : Type*) [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] : Type _ :=
  WithLp 2 (OneFormVal 𝔤 × V)

end YangMillsGlobal

end
