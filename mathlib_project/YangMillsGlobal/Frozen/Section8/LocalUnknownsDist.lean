/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `localUnknownsDist_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.SolNorm
public import YangMillsGlobal.Frozen.Params.LambdaOf
public import YangMillsGlobal.Frozen.Params.Reg1Of
public import YangMillsGlobal.Frozen.Params.Reg2Of
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.Frozen.Section8.LocalUnknowns
public import YangMillsGlobal.Frozen.Setting.OneFormVal
public import YangMillsGlobal.Frozen.Setting.Torus2
public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-! # localUnknownsDist -/

public section

namespace YangMillsGlobal

open scoped ENNReal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The product distance of L10579–10585. Take the maximum of the five component distances,
with `S^{1−ϱ₁,0}` for the three paracontrolled components and `S^{1+ϱ₂,−λ}` for the two smooth ones. -/
@[expose] noncomputable def localUnknownsDist (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ) (u v : LocalUnknowns 𝔤 V) : ℝ≥0∞ :=
  max (max (max (max
    (solNorm (oneFormAct S.bracket) B T (1 - reg1Of ϰ) 0 (u.xWhite - v.xWhite))
    (solNorm (oneFormAct S.bracket) B T (1 - reg1Of ϰ) 0 (u.xBlack - v.xBlack)))
    (solNorm (higgsAct S) B T (1 - reg1Of ϰ) 0 (u.xHiggs - v.xHiggs)))
    (solNorm (oneFormAct S.bracket) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) (u.yConn - v.yConn)))
    (solNorm (higgsAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) (u.yHiggs - v.yHiggs))

end YangMillsGlobal

end
