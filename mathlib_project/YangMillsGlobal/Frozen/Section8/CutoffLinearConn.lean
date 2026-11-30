/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `cutoffLinearConn_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Analysis.TestDual
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.SYMHEps.NoiseConn
public import YangMillsGlobal.Frozen.Section8.CutoffLinearBlock
public import YangMillsGlobal.Frozen.Setting.OneFormVal
public import YangMillsGlobal.Frozen.Setting.Torus2

/-! # Cutoff linear connection blocks -/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "C" => OneFormVal 𝔤
local notation "Y" => NoiseSpace 𝔤 V
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

/-- The connection blocks of `local:eq-linear-decomposition` (L7848–7856), using the
curvature kernel and the connection projection of the joint noise path. -/
@[expose] noncomputable def cutoffLinearConn (q : Kernel C) (χ ρ : ℝ → ℝ)
    (w : ℝ → TestDual Y) (m : ℕ) : ℕ → ℝ → Torus2 → C :=
  cutoffLinearBlock q χ ρ (fun s => noiseConn (w s)) m

end YangMillsGlobal

end
