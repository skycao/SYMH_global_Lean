/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `localDetSmoothY_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Section8.LocalDetY
public import YangMillsGlobal.Frozen.Section8.LocalSmoothY
public import YangMillsGlobal.Frozen.Section8.LocalUnknowns
public import YangMillsGlobal.Frozen.Setting.OneFormVal
public import YangMillsGlobal.Frozen.Setting.Torus2

/-! # localDetSmoothY -/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

/-- The blockwise sum of the deterministic and smooth pairs is
`(S + Y) ⊕ (h + φ_Y)` (L8141 and L8176–8178). -/
@[expose] noncomputable def localDetSmoothY (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤)
    (hd : ℕ → ℝ → Torus2 → V) (u : LocalUnknowns 𝔤 V) : ℕ → ℝ → Torus2 → Y :=
  fun j t x => localDetY Sd hd j t x + localSmoothY u j t x

end YangMillsGlobal

end
