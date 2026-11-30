/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `cutoffEnhancedAnsatz_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Analysis.TestDual
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Section8.CutoffLinearConn
public import YangMillsGlobal.Frozen.Section8.CutoffLinearHiggs
public import YangMillsGlobal.Frozen.Section8.CutoffQuadraticConn
public import YangMillsGlobal.Frozen.Section8.CutoffQuadraticHiggsCurrent
public import YangMillsGlobal.Frozen.Section8.CutoffQuadraticMixed
public import YangMillsGlobal.Frozen.Section8.EnhancedAnsatz
public import YangMillsGlobal.Frozen.Setting.OneFormVal
public import YangMillsGlobal.Frozen.Setting.Torus2
public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-! # Joint cutoff ansatz -/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "C" => OneFormVal 𝔤
local notation "Y" => NoiseSpace 𝔤 V
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

/-- The five inputs of `local:eq-data-set-ans` (L9275–9283) at `ε = 2⁻ᵐ`,
constructed from the same joint noise path. -/
@[expose] noncomputable def cutoffEnhancedAnsatz (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → C)
    (T : ℝ) (χ ρ : ℝ → ℝ) (q : Kernel C) (p : Kernel V)
    (w : ℝ → TestDual Y) (m : ℕ) : EnhancedAnsatz 𝔤 V :=
  { linearConn := cutoffLinearConn q χ ρ w m
    linearHiggs := cutoffLinearHiggs p χ ρ w m
    quadraticConn := cutoffQuadraticConn S B T χ ρ q p w m
    quadraticHiggsCurrent := cutoffQuadraticHiggsCurrent S B T χ ρ q p w m
    quadraticMixed := cutoffQuadraticMixed S B T χ ρ q p w m }

end YangMillsGlobal

end
