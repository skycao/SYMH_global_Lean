/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `localBall_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Section8.IsLocalBlockSupported
public import YangMillsGlobal.Frozen.Section8.LocalUnknowns
public import YangMillsGlobal.Frozen.Section8.LocalUnknownsDist
public import YangMillsGlobal.Frozen.Section8.LocalUnknownsZero
public import YangMillsGlobal.Frozen.Setting.OneFormVal
public import YangMillsGlobal.Frozen.Setting.Torus2
public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-! # localBall -/

public section

namespace YangMillsGlobal

open scoped ENNReal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The ball 𝔹 of `local:eq-ball` (L10575–10588), with radius `R` and support parameter `c`. -/
@[expose] def localBall (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ)
    (R : ℝ≥0∞) (c : ℝ) : Set (LocalUnknowns 𝔤 V) :=
  {u | localUnknownsDist S B T ϰ u LocalUnknowns.zero ≤ R ∧
    IsLocalBlockSupported T c u.xWhite ∧ IsLocalBlockSupported T c u.xBlack ∧
    IsLocalBlockSupported T c u.xHiggs ∧ IsLocalBlockSupported T c u.yConn ∧
    IsLocalBlockSupported T c u.yHiggs}

end YangMillsGlobal

end
