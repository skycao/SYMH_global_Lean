/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `deterministicHiggsBlocks_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.Local.DyadicCutoffN
public import YangMillsGlobal.Frozen.Local.DyadicDuhamel
public import YangMillsGlobal.Frozen.Section5.DeterministicHiggsOperator
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.Frozen.Section5.HiggsCube
public import YangMillsGlobal.Frozen.Setting.OneFormVal
public import YangMillsGlobal.Frozen.Setting.Torus2
public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-! # deterministicHiggsBlocks -/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The deterministic Higgs blocks `h_N` of `local:eq-higgsdet-N` (L7908–7914).
The term from time zero is `χ_N(t) • v(t,x)` for the class-`2κ` propagation `v`. -/
@[expose] noncomputable def deterministicHiggsBlocks (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V)
    (χ : ℝ → ℝ) (C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V)
    (v : ℝ → Torus2 → V) : ℕ → ℝ → Torus2 → V :=
  fun j t x => dyadicCutoffN χ ((2 : ℝ) ^ j) t • v t x +
    dyadicDuhamel p χ ((2 : ℝ) ^ j) (fun s y =>
      deterministicHiggsOperator S (B s) (C s) (H s) y -
        covLap (higgsAct S) (B s) (H s) y - higgsCube (H s y)) t x

end YangMillsGlobal

end
