/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `enhancedDataSize_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.CanonicalTensor
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Local.NlNorm
public import YangMillsGlobal.Frozen.Local.ModSolNorm
public import YangMillsGlobal.Frozen.Local.ModSolBlockNorm
public import YangMillsGlobal.Frozen.Local.SolNorm
public import YangMillsGlobal.Frozen.Local.SolBlockNorm
public import YangMillsGlobal.Frozen.Local.TimeRegLrENorm
public import YangMillsGlobal.Frozen.Local.YInl
public import YangMillsGlobal.Frozen.Local.YInr
public import YangMillsGlobal.Frozen.Local.YAct
public import YangMillsGlobal.Frozen.Local.YKernel
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.DyadicDuhamel
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.IsYEquivariant
public import YangMillsGlobal.Frozen.Local.IsAdRelated
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ThetaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Params.Reg1Of
public import YangMillsGlobal.Frozen.Params.Reg2Of
public import YangMillsGlobal.Frozen.Params.LambdaOf
public import YangMillsGlobal.Frozen.Params.Lambda1Of
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Renorm.Bil
public import YangMillsGlobal.Frozen.Renorm.CasimirGG
public import YangMillsGlobal.Frozen.Renorm.CasimirGV
public import YangMillsGlobal.Frozen.Renorm.CasimirVG
public import YangMillsGlobal.Frozen.Renorm.CRho
public import YangMillsGlobal.Frozen.Renorm.SigmaSq
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Section8.EnhancedData
public import YangMillsGlobal.Frozen.Section8.EnhancedAnsatzLinear

/-!
# EnhancedDataSize

The size of an enhanced data set, `local:eq-data-set-norm` (L9327–9341).
Approved in `formalization/RULINGS.md#A-028`; interpretation `#R-042`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology TensorProduct InnerProductSpace

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y
local notation "d" => (fun j : ℕ => (2 : ℝ) ^ j)

/-- Candidate for `local:eq-data-set-norm` (L9327–9341), with the R-035 grouping. -/
@[expose] noncomputable def enhancedDataSize (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (ϰ T : ℝ) (D : EnhancedData 𝔤 V) : ℝ≥0∞ :=
  let κ := kappaOf ϰ
  let r := ENNReal.ofReal (rOf ϰ)
  let a := -thetaOf ϰ
  let A := oneFormAct S.bracket
  let H := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  let Bq := D.derivative
  modSolNorm (yAct S) B ϰ T (-κ) D.ansatz.linear +
    (solNorm A B T (1 - 2 * κ) 0 D.ansatz.quadraticConn) ^ (1 / 2 : ℝ) +
    (solNorm A B T (1 - 2 * κ) 0 D.ansatz.quadraticHiggsCurrent) ^ (1 / 2 : ℝ) +
    (solNorm H B T (1 - 2 * κ) 0 D.ansatz.quadraticMixed) ^ (1 / 2 : ℝ) +
    (timeRegLrENorm T a r Bq.connBracket + timeRegLrENorm T a r Bq.higgsCurrentBracket +
      timeRegLrENorm T a r Bq.mixedCurrent + timeRegLrENorm T a r Bq.connHiggs +
      timeRegLrENorm T a r Bq.higgsCurrentHiggs +
      timeRegLrENorm T a r Bq.divConnMixed) ^ (1 / 3 : ℝ) +
    (∑ i : Fin 2, ∑ l : Fin 2, timeRegLrENorm T a r (D.paracontrolled i l)) ^ (1 / 2 : ℝ) +
    (timeRegLrENorm T (-κ) r D.powerTwo) ^ (1 / 2 : ℝ) +
    (timeRegLrENorm T (-3 * κ / 2) r D.powerThree) ^ (1 / 3 : ℝ)

end YangMillsGlobal

end
