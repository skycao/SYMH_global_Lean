/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `torusHeatKernel_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Section9.CircleHeatKernel
public import YangMillsGlobal.Frozen.Setting.Torus2

/-! # Flat two-torus heat kernel (frozen)

Source: `Yang-Mills_Global.tex` L2579–2586. Approval: `formalization/RULINGS.md#A-022`.
 -/

@[expose] public section

namespace YangMillsGlobal

noncomputable def torusHeatKernel (t : ℝ) (x : Torus2) : ℝ :=
  ∏ j : Fin 2, circleHeatKernel t (x j)

end YangMillsGlobal

end
