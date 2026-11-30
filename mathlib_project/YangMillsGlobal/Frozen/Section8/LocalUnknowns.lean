/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `LocalUnknowns_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Setting.OneFormVal
public import YangMillsGlobal.Frozen.Setting.Torus2

/-! # LocalUnknowns -/

public section

namespace YangMillsGlobal

@[expose] section

/-- The five unknowns `(X^w_⋆, X^b_⋆, φ_{X,⋆}, Y_⋆, φ_{Y,⋆})` of `local:eq-ball`
(L10578), as block sequences indexed by `j` with `N = 2^j`. -/
structure LocalUnknowns (𝔤 V : Type*) [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  xWhite : ℕ → ℝ → Torus2 → OneFormVal 𝔤
  xBlack : ℕ → ℝ → Torus2 → OneFormVal 𝔤
  xHiggs : ℕ → ℝ → Torus2 → V
  yConn : ℕ → ℝ → Torus2 → OneFormVal 𝔤
  yHiggs : ℕ → ℝ → Torus2 → V

end

end YangMillsGlobal

end
