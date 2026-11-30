/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `rhoEps_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Basic.Real.Basic

/-!
# The rescaled cutoff function ρ_ε (frozen)

Source: `Yang-Mills_Global.tex` L1686–1690 (`main:eq-rho-eps`); R-027 Q3, Q5.
Approval: `formalization/RULINGS.md#A-012`.
-/

@[expose] public section

namespace YangMillsGlobal

/-- ρ_ε(t) := ρ(ε^{−2} t) (`main:eq-rho-eps`, L1686–1688), defined for every real ε (R-027 Q3;
the source takes ε ∈ 2^{−ℕ₀}). Its derivative ρ′_ε is `deriv (rhoEps ρ ε)` (R-027 Q5). -/
noncomputable def rhoEps (ρ : ℝ → ℝ) (ε : ℝ) : ℝ → ℝ :=
  fun t => ρ (ε ^ (-2 : ℤ) * t)

end YangMillsGlobal

end
