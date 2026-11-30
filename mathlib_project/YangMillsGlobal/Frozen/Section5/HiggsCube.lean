/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `higgsCube_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.Defs

/-! # The cubic Higgs damping term -/

@[expose] public section

namespace YangMillsGlobal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The cubic damping term |u|² u. The minus sign is supplied by each equation
(L6710, L6748). -/
noncomputable def higgsCube (u : V) : V := ‖u‖ ^ 2 • u

end YangMillsGlobal

end
