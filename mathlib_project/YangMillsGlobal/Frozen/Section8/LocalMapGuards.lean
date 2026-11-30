/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `localMapGuards_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Local.NlNorm
public import YangMillsGlobal.Frozen.Local.YAct
public import YangMillsGlobal.Frozen.Local.YKernel
public import YangMillsGlobal.Frozen.Params.LambdaOf
public import YangMillsGlobal.Frozen.Params.Reg1Of
public import YangMillsGlobal.Frozen.Params.Reg2Of
public import YangMillsGlobal.Frozen.Params.ThetaOf
public import YangMillsGlobal.Frozen.Renorm.Bil
public import YangMillsGlobal.Frozen.Renorm.CRho
public import YangMillsGlobal.Frozen.Renorm.SigmaSq
public import YangMillsGlobal.Frozen.Section8.AdmissiblePairs
public import YangMillsGlobal.Frozen.Section8.BlockSum
public import YangMillsGlobal.Frozen.Section8.CountertermRowForcing
public import YangMillsGlobal.Frozen.Section8.DataRowForcing
public import YangMillsGlobal.Frozen.Section8.EnhancedAnsatzLinear
public import YangMillsGlobal.Frozen.Section8.EnhancedData
public import YangMillsGlobal.Frozen.Section8.HighHighPairForcing
public import YangMillsGlobal.Frozen.Section8.LinDeriv
public import YangMillsGlobal.Frozen.Section8.LinSum
public import YangMillsGlobal.Frozen.Section8.LocalDetSmoothY
public import YangMillsGlobal.Frozen.Section8.LocalDetY
public import YangMillsGlobal.Frozen.Section8.LocalMapPairGuards
public import YangMillsGlobal.Frozen.Section8.LocalUnknowns
public import YangMillsGlobal.Frozen.Section8.LocalW
public import YangMillsGlobal.Frozen.Section8.LowHighPairs
public import YangMillsGlobal.Frozen.Section8.NonresonantPairForcing
public import YangMillsGlobal.Frozen.Section8.NonresonantPairs
public import YangMillsGlobal.Frozen.Section8.ParaRowFour
public import YangMillsGlobal.Frozen.Section8.ParaRowOne
public import YangMillsGlobal.Frozen.Section8.ParaRowThree
public import YangMillsGlobal.Frozen.Section8.ParaRowTwo
public import YangMillsGlobal.Frozen.Section8.PowerRowForcing
public import YangMillsGlobal.Frozen.Section8.RemainderPairForcing
public import YangMillsGlobal.Frozen.Section8.ResonantPairs
public import YangMillsGlobal.Frozen.Section8.StochasticLowPairForcing
public import YangMillsGlobal.Frozen.Section8.TotalDerivativePairForcing
public import YangMillsGlobal.Frozen.Section8.XBlackForcing
public import YangMillsGlobal.Frozen.Section8.XHiggsForcing
public import YangMillsGlobal.Frozen.Section8.XHiggsOp
public import YangMillsGlobal.Frozen.Section8.XOp
public import YangMillsGlobal.Frozen.Section8.XWhiteForcing
public import YangMillsGlobal.Frozen.Setting.OneFormVal
public import YangMillsGlobal.Frozen.Setting.Torus2
public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-! # localMapGuards -/

public section

namespace YangMillsGlobal

open Set
open scoped TensorProduct

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Forcing" => ℝ → Torus2 → Y

/-- The integrability and summability conditions for the five equations (R-039, R-049 (6)).
The ten function-level Duhamel norms are finite. The five sums of Duhamel blocks, four
capped resonant sums and two block reconstructions are absolutely summable. -/
@[expose] def localMapGuards (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T ϰ : ℝ) (χ : ℝ → ℝ)
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V) (ρ : ℝ → ℝ) (m : ℕ) (D : EnhancedData 𝔤 V)
    (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
    (u : LocalUnknowns 𝔤 V) : Prop :=
  let θ := thetaOf ϰ
  let ε : ℝ := ((2 : ℝ) ^ m)⁻¹
  let σ := sigmaSq ρ ε
  let cst := σ + cRho ρ ε
  let K := yKernel q p
  let J := m + 1
  let g := D.ansatz.linear
  let W := localW Sd hd D u
  let Wd := localDetY Sd hd
  let Ws := localDetSmoothY Sd hd u
  let uFun : Forcing := fun t x => linSum T J g t x + blockSum T W t x
  let sFun : Forcing := blockSum T Wd
  let XNorm := nlNorm (yAct S) B K χ T (-1 - reg1Of ϰ) 0
  let YNorm := nlNorm (yAct S) B K χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
  XNorm (xWhiteForcing S B T θ J g W) ≠ ⊤ ∧
  XNorm (xBlackForcing S B T θ J g W) ≠ ⊤ ∧
  XNorm (xHiggsForcing S B T θ J g W) ≠ ⊤ ∧
  YNorm (dataRowForcing D) ≠ ⊤ ∧
  YNorm (paraRowOne S B T θ J g W K χ cst) ≠ ⊤ ∧
  YNorm (paraRowTwo S B T θ J g W K χ cst) ≠ ⊤ ∧
  YNorm (paraRowThree S B T θ J g W K χ cst) ≠ ⊤ ∧
  YNorm (paraRowFour S B T θ J g W K χ) ≠ ⊤ ∧
  YNorm (powerRowForcing S σ uFun sFun) ≠ ⊤ ∧
  YNorm (countertermRowForcing S uFun) ≠ ⊤ ∧
  localMapPairGuards S B T ϰ K χ
    (fun v : ResonantPairs T θ => highHighPairForcing S B g Ws v.1.1 v.1.2) ∧
  localMapPairGuards S B T ϰ K χ
    (fun v : ResonantPairs T θ => totalDerivativePairForcing S B g W v.1.1 v.1.2) ∧
  localMapPairGuards S B T ϰ K χ
    (fun v : LowHighPairs T θ => stochasticLowPairForcing S B g W v.1.1 v.1.2) ∧
  localMapPairGuards S B T ϰ K χ
    (fun v : NonresonantPairs T θ => nonresonantPairForcing S B g W v.1.1 v.1.2) ∧
  localMapPairGuards S B T ϰ K χ
    (fun v : AdmissiblePairs T => remainderPairForcing S B W Wd v.1.1 v.1.2) ∧
  ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
    Summable (fun j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j} => ‖W j t x‖) ∧
    Summable (fun j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j} => ‖Wd j t x‖) ∧
    (∀ i : Fin 2, Summable fun v : ResonantPairs T θ => ‖∑ j : Fin 2,
      ((2 : ℝ) • S.bracket ((xOp S B T θ J g W K χ v.1.1 t x).fst j)
          ((linDeriv S B g j v.1.2 t x).fst i - (linDeriv S B g i v.1.2 t x).fst j) +
        (2 : ℝ) • S.bracket ((xOp S B T θ J g W K χ v.1.1 t x).fst i)
          ((linDeriv S B g j v.1.2 t x).fst j))‖) ∧
    (∀ k : Fin 2, Summable fun v : ResonantPairs T θ =>
      ‖bil S ((xHiggsOp S B T θ J g W K χ v.1.1 t x).snd ⊗ₜ[ℝ]
        (linDeriv S B g k v.1.2 t x).snd)‖) ∧
    (Summable fun v : ResonantPairs T θ => ‖∑ j : Fin 2,
      S.ρStar ((xOp S B T θ J g W K χ v.1.1 t x).fst j) (linDeriv S B g j v.1.2 t x).snd‖) ∧
    (Summable fun v : ResonantPairs T θ => ‖∑ j : Fin 2,
      S.ρStar ((linDeriv S B g j v.1.2 t x).fst j) (xHiggsOp S B T θ J g W K χ v.1.1 t x).snd‖)

end YangMillsGlobal

end
