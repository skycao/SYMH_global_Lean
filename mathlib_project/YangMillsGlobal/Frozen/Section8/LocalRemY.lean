/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `localRemY_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Local.YInl
public import YangMillsGlobal.Frozen.Local.YInr
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Section8.EnhancedData
public import YangMillsGlobal.Frozen.Section8.LocalUnknowns
public import YangMillsGlobal.Frozen.Setting.Torus2

/-! # localRemY -/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

/-- The joint remainder blocks `R_⋆ ⊕ φ_{R,⋆}` assemble the quadratic, paracontrolled
and smooth terms (L10606). The connection remainder is
`R = quad + phiquad + X^w + X^b + Y` and the Higgs remainder is
`φ_R = mixedquad + φ_X + φ_Y`. -/
@[expose] noncomputable def localRemY (D : EnhancedData 𝔤 V) (u : LocalUnknowns 𝔤 V) :
    ℕ → ℝ → Torus2 → Y :=
  fun j t x =>
    yInl (D.ansatz.quadraticConn j t x + D.ansatz.quadraticHiggsCurrent j t x +
        u.xWhite j t x + u.xBlack j t x + u.yConn j t x) +
      yInr (D.ansatz.quadraticMixed j t x + u.xHiggs j t x + u.yHiggs j t x)

end YangMillsGlobal

end
