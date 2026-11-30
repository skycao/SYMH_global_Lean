/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `twoFormNorm_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Real.Sqrt

/-!
# Pointwise norm of two-forms (frozen)

Source: `Yang-Mills_Global.tex` L2603–2606 (`notation:norms-forms`).
Approval: `formalization/RULINGS.md#A-004`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

/-- |Q| = (½ Σ_{i,j} |Q_{ij}|²)^{1/2} for a two-form value Q (L2606). -/
noncomputable def twoFormNorm {𝔤 : Type*} [NormedAddCommGroup 𝔤] (Q : Fin 2 → Fin 2 → 𝔤) : ℝ :=
  Real.sqrt ((1 / 2) * ∑ i : Fin 2, ∑ j : Fin 2, ‖Q i j‖ ^ 2)

end YangMillsGlobal

end
