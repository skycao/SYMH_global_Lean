/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `higgsAct_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-! # The infinitesimal action on Higgs values -/

@[expose] public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The action ρ_* of a connection component on Higgs values (L1050–1056, L6708–6720).
It is reducible, so lemmas stated with the unfolded action, such as those for
`deterministicHiggsCurrent`, apply by rewriting. -/
abbrev higgsAct (S : YMHSetting n 𝔤 V) : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V :=
  (ContinuousLinearMap.coeLM ℝ).comp S.ρStar

end YangMillsGlobal

end
