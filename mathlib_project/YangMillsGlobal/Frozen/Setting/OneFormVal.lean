/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `oneFormVal_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Values of 𝔤-valued one-forms (frozen)

Source: `Yang-Mills_Global.tex` L2598–2602 (`notation:norms-forms`).
Approval: `formalization/RULINGS.md#A-003`.
-/

@[expose] public section

namespace YangMillsGlobal

/-- Values of a 𝔤-valued one-form on 𝕋²: 𝔤² with the norm |C|² = Σ_j |C_j|² (L2601–2602). -/
abbrev OneFormVal (𝔤 : Type*) [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] : Type _ :=
  PiLp 2 (fun _ : Fin 2 => 𝔤)

end YangMillsGlobal

end
