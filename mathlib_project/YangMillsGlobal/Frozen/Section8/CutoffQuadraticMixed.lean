/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `cutoffQuadraticMixed_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Analysis.TestDual
public import YangMillsGlobal.Frozen.Local.DyadicDuhamel
public import YangMillsGlobal.Frozen.Local.YAct
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Section8.CutoffLinearSum
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.OneFormVal
public import YangMillsGlobal.Frozen.Setting.Torus2
public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-! # Cutoff quadratic mixed blocks -/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "C" => OneFormVal 𝔤
local notation "Y" => NoiseSpace 𝔤 V
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

/-- Higgs Duhamel blocks of the mixed forcing in
`local:eq-mixed-quadratic-stochastic` (L7764–7765 and L7920). -/
@[expose] noncomputable def cutoffQuadraticMixed (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → C)
    (T : ℝ) (χ ρ : ℝ → ℝ) (q : Kernel C) (p : Kernel V)
    (w : ℝ → TestDual Y) (m : ℕ) : ℕ → ℝ → Torus2 → V :=
  let L := cutoffLinearSum T χ ρ q p w m
  let D := fun i t => covD (yAct S) (B t) i (L t)
  fun j => dyadicDuhamel p χ ((2 : ℝ) ^ j) fun t x =>
    (2 : ℝ) • ∑ i : Fin 2, S.ρStar ((L t x).fst i) (D i t x).snd

end YangMillsGlobal

end
