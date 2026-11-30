/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `gaugeMatrix_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Setting.Torus2
public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-!
# Gauge maps in the matrix picture (frozen)

Source: `Yang-Mills_Global.tex` L1066–1067 (`intro:def-CG`), with R-012.
Approval: `formalization/RULINGS.md#A-006`.
-/

@[expose] public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A gauge map in the matrix picture fixed by R-012. -/
def gaugeMatrix (S : YMHSetting n 𝔤 V) (g : Torus2 → S.G) :
    Torus2 → Matrix (Fin n) (Fin n) ℝ :=
  fun x => ((g x : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)

end YangMillsGlobal

end
