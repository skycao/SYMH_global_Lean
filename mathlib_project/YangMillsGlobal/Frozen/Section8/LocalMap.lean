/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `localMap_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Local.DyadicDuhamel
public import YangMillsGlobal.Frozen.Local.YKernel
public import YangMillsGlobal.Frozen.Params.ThetaOf
public import YangMillsGlobal.Frozen.Section8.EnhancedAnsatzLinear
public import YangMillsGlobal.Frozen.Section8.EnhancedData
public import YangMillsGlobal.Frozen.Section8.LocalBlockGuard
public import YangMillsGlobal.Frozen.Section8.LocalUnknowns
public import YangMillsGlobal.Frozen.Section8.LocalW
public import YangMillsGlobal.Frozen.Section8.LocalYBlocks
public import YangMillsGlobal.Frozen.Section8.XBlackForcing
public import YangMillsGlobal.Frozen.Section8.XHiggsForcing
public import YangMillsGlobal.Frozen.Section8.XWhiteForcing
public import YangMillsGlobal.Frozen.Setting.OneFormVal
public import YangMillsGlobal.Frozen.Setting.Torus2
public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-! # localMap -/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The fixed-point map `Γ_ε` of L10594–10600 on the blocks `(X^w, X^b, φ_X, Y, φ_Y)`.
The five outputs of L8123–8127 and L8131–8189 are normalised with `c = 1/16` as in L10586. -/
@[expose] noncomputable def localMap (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T ϰ : ℝ) (χ : ℝ → ℝ)
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V) (ρ : ℝ → ℝ) (m : ℕ) (D : EnhancedData 𝔤 V)
    (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
    (u : LocalUnknowns 𝔤 V) : LocalUnknowns 𝔤 V :=
  let θ := thetaOf ϰ
  let K := yKernel q p
  let J := m + 1
  let g := D.ansatz.linear
  let W := localW Sd hd D u
  { xWhite := localBlockGuard T (1 / 16) fun k t x =>
      (dyadicDuhamel K χ ((2 : ℝ) ^ k) (xWhiteForcing S B T θ J g W) t x).fst
    xBlack := localBlockGuard T (1 / 16) fun k t x =>
      (dyadicDuhamel K χ ((2 : ℝ) ^ k) (xBlackForcing S B T θ J g W) t x).fst
    xHiggs := localBlockGuard T (1 / 16) fun k t x =>
      (dyadicDuhamel K χ ((2 : ℝ) ^ k) (xHiggsForcing S B T θ J g W) t x).snd
    yConn := localBlockGuard T (1 / 16) fun k t x =>
      (localYBlocks S B T ϰ χ q p ρ m D Sd hd u k t x).fst
    yHiggs := localBlockGuard T (1 / 16) fun k t x =>
      (localYBlocks S B T ϰ χ q p ρ m D Sd hd u k t x).snd }

end YangMillsGlobal

end
