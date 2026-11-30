/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `deterministicConnBlocks_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Local.DyadicDuhamel
public import YangMillsGlobal.Frozen.Section5.DeterministicConnectionForce
public import YangMillsGlobal.Frozen.Setting.OneFormVal
public import YangMillsGlobal.Frozen.Setting.Torus2
public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-! # deterministicConnBlocks -/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The deterministic connection blocks `S_N` of `local:eq-Sdet-N` (L7904–7906),
obtained by curvature Duhamel integration of the connection forcing. -/
@[expose] noncomputable def deterministicConnBlocks (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤)
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) (χ : ℝ → ℝ)
    (C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V) :
    ℕ → ℝ → Torus2 → OneFormVal 𝔤 :=
  fun j => dyadicDuhamel q χ ((2 : ℝ) ^ j)
    (fun t => deterministicConnectionForce S (B t) (C t) (H t))

end YangMillsGlobal

end
