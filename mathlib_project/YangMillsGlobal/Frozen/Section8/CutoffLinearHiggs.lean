/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `cutoffLinearHiggs_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Analysis.TestDual
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.SYMHEps.NoiseHiggs
public import YangMillsGlobal.Frozen.Section8.CutoffLinearBlock
public import YangMillsGlobal.Frozen.Setting.Torus2

/-! # Cutoff linear Higgs blocks -/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

/-- The Higgs blocks of `local:eq-philinear-N` (L7867–7873), using the
Higgs kernel and the Higgs projection of the joint noise path. -/
@[expose] noncomputable def cutoffLinearHiggs (p : Kernel V) (χ ρ : ℝ → ℝ)
    (w : ℝ → TestDual Y) (m : ℕ) : ℕ → ℝ → Torus2 → V :=
  cutoffLinearBlock p χ ρ (fun s => noiseHiggs (w s)) m

end YangMillsGlobal

end
