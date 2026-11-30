/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `rOf_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Basic.Real.Basic

/-!
# The integrability exponent r = ϰ^{−128} (frozen)

Source: `Yang-Mills_Global.tex` L2491–2509 (`prelim:eq-parameters`); R-010, R-027 Q7, Q10.
Approval: `formalization/RULINGS.md#A-012`.
-/

@[expose] public section

namespace YangMillsGlobal

/-- r := ϰ^{−128} (`prelim:eq-parameters`, L2509; R-027 Q7, Q10). -/
noncomputable def rOf (ϰ : ℝ) : ℝ :=
  ϰ ^ (-128 : ℤ)

end YangMillsGlobal

end
