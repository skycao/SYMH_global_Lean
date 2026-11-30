/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `linSum_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Section8.CappedScales
public import YangMillsGlobal.Frozen.Setting.Torus2

/-! # linSum -/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

/-- The joint linear field `Ψ ⊕ φ_lin` obtained by summing the admissible blocks up to `J`
(L7848–7852, L7936, L9254–9257 and R-046 (4)). -/
@[expose] noncomputable def linSum (T : ℝ) (J : ℕ) (g : ℕ → ℝ → Torus2 → Y) : ℝ → Torus2 → Y :=
  fun t x => ∑ k ∈ cappedScales T J, g k t x

end YangMillsGlobal

end
