/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `pairDuhamel_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Local.DyadicDuhamel
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Setting.Torus2

/-! # pairDuhamel -/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

/-- The sum of the Duhamel blocks of the individual forcings at each output scale (R-039,
R-046 (1)). The `tsum` has default value zero off summability. -/
@[expose] noncomputable def pairDuhamel {ι : Type*}
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ)
    (F : ι → ℝ → Torus2 → Y) : ℕ → ℝ → Torus2 → Y :=
  fun k t x => ∑' v : ι, dyadicDuhamel K χ ((2 : ℝ) ^ k) (F v) t x

end YangMillsGlobal

end
