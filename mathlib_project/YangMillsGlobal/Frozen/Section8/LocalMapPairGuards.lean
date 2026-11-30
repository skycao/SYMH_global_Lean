/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `localMapPairGuards_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Local.DyadicDuhamel
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Local.NlBlockNorm
public import YangMillsGlobal.Frozen.Local.YAct
public import YangMillsGlobal.Frozen.Params.LambdaOf
public import YangMillsGlobal.Frozen.Params.Reg2Of
public import YangMillsGlobal.Frozen.Setting.OneFormVal
public import YangMillsGlobal.Frozen.Setting.Torus2
public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-! # localMapPairGuards -/

public section

namespace YangMillsGlobal

open Set

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Kernel" => ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y
local notation "Forcing" => ℝ → Torus2 → Y

/-- Per-pair Duhamel integrability and absolute summability on the positive cylinder at
every admissible output scale (R-039). -/
@[expose] def localMapPairGuards {ι : Type*} (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ) (K : Kernel) (χ : ℝ → ℝ)
    (F : ι → Forcing) : Prop :=
  ∀ k : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ k →
    (∀ v, nlBlockNorm (yAct S) B K χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
      ((2 : ℝ) ^ k) (F v) ≠ ⊤) ∧
    (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      Summable fun v => ‖dyadicDuhamel K χ ((2 : ℝ) ^ k) (F v) t x‖)

end YangMillsGlobal

end
