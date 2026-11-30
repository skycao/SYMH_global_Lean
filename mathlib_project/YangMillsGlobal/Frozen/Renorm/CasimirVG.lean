/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `casimirVG_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-!
# The Casimir map Cov^V_𝔤 (frozen)

Source: `Yang-Mills_Global.tex` L3303–3314, L3320 (`prelim:def-Casimir-induced`); R-027 Q4.
Approval: `formalization/RULINGS.md#A-012`.
-/

@[expose] public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The Casimir map Cov^V_𝔤 (`prelim:eq-Casimir-induced-2`, L3314; R-027 Q4), for an
orthonormal basis (u_a) of 𝔤: Φ ↦ Σ_a ρ_*(u_a) ρ_*(u_a) Φ. -/
noncomputable def casimirVG (S : YMHSetting n 𝔤 V) {ι : Type*} [Fintype ι]
    (u : OrthonormalBasis ι ℝ 𝔤) : V →ₗ[ℝ] V :=
  ∑ a, (S.ρStar (u a)).toLinearMap.comp (S.ρStar (u a)).toLinearMap

end YangMillsGlobal

end
