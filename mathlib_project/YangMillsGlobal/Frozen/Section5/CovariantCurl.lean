/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `covariantCurl_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.OneFormVal
public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-! # covariantCurl -/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The independent component of the covariant curl of a connection perturbation. -/
@[expose] noncomputable def covariantCurl (S : YMHSetting n 𝔤 V)
    (B u : Torus2 → OneFormVal 𝔤) (x : Torus2) : 𝔤 :=
  covD S.bracket B 0 (fun y => u y 1) x - covD S.bracket B 1 (fun y => u y 0) x

end YangMillsGlobal

end
