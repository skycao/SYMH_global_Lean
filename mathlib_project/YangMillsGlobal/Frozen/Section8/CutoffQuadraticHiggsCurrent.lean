/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `cutoffQuadraticHiggsCurrent_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Analysis.TestDual
public import YangMillsGlobal.Frozen.Local.DyadicDuhamel
public import YangMillsGlobal.Frozen.Local.YAct
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Renorm.Bil
public import YangMillsGlobal.Frozen.Section8.CutoffLinearSum
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.OneFormVal
public import YangMillsGlobal.Frozen.Setting.Torus2
public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-! # Cutoff quadratic Higgs-current blocks -/

public section

namespace YangMillsGlobal

open scoped TensorProduct

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "C" => OneFormVal 𝔤
local notation "Y" => NoiseSpace 𝔤 V
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

/-- Curvature Duhamel blocks of the Higgs current in
`local:eq-phi-quadratic-stochastic` (L7762–7763 and L7919). -/
@[expose] noncomputable def cutoffQuadraticHiggsCurrent (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → C)
    (T : ℝ) (χ ρ : ℝ → ℝ) (q : Kernel C) (p : Kernel V)
    (w : ℝ → TestDual Y) (m : ℕ) : ℕ → ℝ → Torus2 → C :=
  let L := cutoffLinearSum T χ ρ q p w m
  let D := fun i t => covD (yAct S) (B t) i (L t)
  fun j => dyadicDuhamel q χ ((2 : ℝ) ^ j) fun t x =>
    WithLp.toLp 2 fun a : Fin 2 => bil S ((L t x).snd ⊗ₜ[ℝ] (D a t x).snd)

end YangMillsGlobal

end
