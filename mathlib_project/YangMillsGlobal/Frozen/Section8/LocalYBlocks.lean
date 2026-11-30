/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `localYBlocks_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Local.YKernel
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Params.ThetaOf
public import YangMillsGlobal.Frozen.Renorm.CRho
public import YangMillsGlobal.Frozen.Renorm.SigmaSq
public import YangMillsGlobal.Frozen.Section8.AdmissiblePairs
public import YangMillsGlobal.Frozen.Section8.BlockDuhamel
public import YangMillsGlobal.Frozen.Section8.BlockSum
public import YangMillsGlobal.Frozen.Section8.CountertermRowForcing
public import YangMillsGlobal.Frozen.Section8.DataRowForcing
public import YangMillsGlobal.Frozen.Section8.EnhancedAnsatzLinear
public import YangMillsGlobal.Frozen.Section8.EnhancedData
public import YangMillsGlobal.Frozen.Section8.HighHighPairForcing
public import YangMillsGlobal.Frozen.Section8.LinSum
public import YangMillsGlobal.Frozen.Section8.LocalDetSmoothY
public import YangMillsGlobal.Frozen.Section8.LocalDetY
public import YangMillsGlobal.Frozen.Section8.LocalUnknowns
public import YangMillsGlobal.Frozen.Section8.LocalW
public import YangMillsGlobal.Frozen.Section8.LowHighPairs
public import YangMillsGlobal.Frozen.Section8.NonresonantPairForcing
public import YangMillsGlobal.Frozen.Section8.NonresonantPairs
public import YangMillsGlobal.Frozen.Section8.PairDuhamel
public import YangMillsGlobal.Frozen.Section8.ParaRowFour
public import YangMillsGlobal.Frozen.Section8.ParaRowOne
public import YangMillsGlobal.Frozen.Section8.ParaRowThree
public import YangMillsGlobal.Frozen.Section8.ParaRowTwo
public import YangMillsGlobal.Frozen.Section8.PowerRowForcing
public import YangMillsGlobal.Frozen.Section8.RemainderPairForcing
public import YangMillsGlobal.Frozen.Section8.ResonantPairs
public import YangMillsGlobal.Frozen.Section8.StochasticLowPairForcing
public import YangMillsGlobal.Frozen.Section8.TotalDerivativePairForcing
public import YangMillsGlobal.Frozen.Setting.OneFormVal
public import YangMillsGlobal.Frozen.Setting.Torus2
public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-! # localYBlocks -/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

/-- The joint smooth remainder blocks `Y_⋆ ⊕ φ_{Y,⋆}` (L8131–8189) use the
block-diagonal kernel `yKernel q p`. Apply Duhamel to the enhanced-data, paracontrolled,
power and counterterm forcings as functions. In each paraproduct sector, sum the Duhamel
blocks of its pair forcings (R-046 (1)). -/
@[expose] noncomputable def localYBlocks (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T ϰ : ℝ) (χ : ℝ → ℝ)
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V) (ρ : ℝ → ℝ) (m : ℕ) (D : EnhancedData 𝔤 V)
    (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
    (u : LocalUnknowns 𝔤 V) : ℕ → ℝ → Torus2 → Y :=
  let θ := thetaOf ϰ
  let ε : ℝ := ((2 : ℝ) ^ m)⁻¹
  let σ := sigmaSq ρ ε
  let cst := sigmaSq ρ ε + cRho ρ ε
  let K := yKernel q p
  let J := m + 1
  let g := D.ansatz.linear
  let W := localW Sd hd D u
  let Wd := localDetY Sd hd
  let Ws := localDetSmoothY Sd hd u
  let uFun : ℝ → Torus2 → Y := fun t x => linSum T J g t x + blockSum T W t x
  let sFun : ℝ → Torus2 → Y := blockSum T Wd
  fun k t x =>
    blockDuhamel K χ (dataRowForcing D) k t x +
    blockDuhamel K χ (paraRowOne S B T θ J g W K χ cst) k t x +
    blockDuhamel K χ (paraRowTwo S B T θ J g W K χ cst) k t x +
    blockDuhamel K χ (paraRowThree S B T θ J g W K χ cst) k t x +
    blockDuhamel K χ (paraRowFour S B T θ J g W K χ) k t x +
    pairDuhamel K χ (fun v : ResonantPairs T θ => highHighPairForcing S B g Ws v.1.1 v.1.2) k t x +
    pairDuhamel K χ (fun v : ResonantPairs T θ =>
      totalDerivativePairForcing S B g W v.1.1 v.1.2) k t x +
    pairDuhamel K χ (fun v : LowHighPairs T θ =>
      stochasticLowPairForcing S B g W v.1.1 v.1.2) k t x +
    pairDuhamel K χ (fun v : NonresonantPairs T θ =>
      nonresonantPairForcing S B g W v.1.1 v.1.2) k t x +
    pairDuhamel K χ (fun v : AdmissiblePairs T =>
      remainderPairForcing S B W Wd v.1.1 v.1.2) k t x +
    blockDuhamel K χ (powerRowForcing S σ uFun sFun) k t x +
    blockDuhamel K χ (countertermRowForcing S uFun) k t x

end YangMillsGlobal

end
