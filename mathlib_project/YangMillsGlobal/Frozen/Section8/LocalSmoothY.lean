/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `localSmoothY_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Local.YInl
public import YangMillsGlobal.Frozen.Local.YInr
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Section8.LocalUnknowns
public import YangMillsGlobal.Frozen.Setting.Torus2

/-! # localSmoothY -/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

/-- The smooth unknowns `Y_⋆ ⊕ φ_{Y,⋆}` form a joint block sequence
(L8141 and L8176–8178). -/
@[expose] noncomputable def localSmoothY (u : LocalUnknowns 𝔤 V) : ℕ → ℝ → Torus2 → Y :=
  fun j t x => yInl (u.yConn j t x) + yInr (u.yHiggs j t x)

end YangMillsGlobal

end
