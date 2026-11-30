/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `endpointIndices_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Section11.IsLAdmissible
public import YangMillsGlobal.Frozen.SmoothData.CovEnergy

/-! # endpointIndices -/

public section

open scoped ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The admissible indices that dominate the endpoint energy
bound. -/
@[expose] def endpointIndices (S : YMHSetting n 𝔤 V) (ϰ a ε δ γ₀ γ₁ : ℝ)
    (z : Split 𝔤 V) : Set ℕ :=
  {L | IsLAdmissible S ϰ a ε δ γ₀ L z ∧
    covEnergy S (rOf ϰ) γ₁ 3 z.Aplus z.Hplus ^ (1 / 10 : ℝ) ≤ (L : ℝ≥0∞)}

end YangMillsGlobal

end
