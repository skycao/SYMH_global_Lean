/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `deterministicHiggsOperator_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.Section5.BackgroundCovDivergence
public import YangMillsGlobal.Frozen.Section5.HiggsAct

/-! # The shifted covariant Higgs operator -/

@[expose] public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The shifted Higgs operator Δ_{B+C} u − ρ_*(∇_B^j C_j) u (L6710, L6716, L6748, L6751).
The sign is minus because `backgroundCovDivergence` is ∑_j ∇_{B,j} C_j. -/
noncomputable def deterministicHiggsOperator (S : YMHSetting n 𝔤 V)
    (B C : Torus2 → OneFormVal 𝔤) (u : Torus2 → V) (x : Torus2) : V :=
  covLap (higgsAct S) (B + C) u x - S.ρStar (backgroundCovDivergence S B C x) (u x)

end YangMillsGlobal

end
