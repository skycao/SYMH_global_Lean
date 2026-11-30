/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `enhancedDataDistance_v1` (see frozen-anchors.json). Do not edit.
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
public import YangMillsGlobal.Frozen.Section8.EnhancedDataSize

/-!
# EnhancedDataDistance

The distance of enhanced data sets, `local:def-data-set-norm` (L9342–9349).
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

/-- Candidate for the distance in `local:def-data-set-norm` (L9342–9349): the size of the
field-wise difference of the complete (renormalised) entries. -/
@[expose] noncomputable def enhancedDataDistance (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (ϰ T : ℝ) (D D' : EnhancedData 𝔤 V) : ℝ≥0∞ :=
  enhancedDataSize S B ϰ T
    { ansatz :=
        { linearConn := D.ansatz.linearConn - D'.ansatz.linearConn
          linearHiggs := D.ansatz.linearHiggs - D'.ansatz.linearHiggs
          quadraticConn := D.ansatz.quadraticConn - D'.ansatz.quadraticConn
          quadraticHiggsCurrent := D.ansatz.quadraticHiggsCurrent - D'.ansatz.quadraticHiggsCurrent
          quadraticMixed := D.ansatz.quadraticMixed - D'.ansatz.quadraticMixed }
      derivative :=
        { connBracket := D.derivative.connBracket - D'.derivative.connBracket
          higgsCurrentBracket :=
            D.derivative.higgsCurrentBracket - D'.derivative.higgsCurrentBracket
          mixedCurrent := D.derivative.mixedCurrent - D'.derivative.mixedCurrent
          connHiggs := D.derivative.connHiggs - D'.derivative.connHiggs
          higgsCurrentHiggs := D.derivative.higgsCurrentHiggs - D'.derivative.higgsCurrentHiggs
          divConnMixed := D.derivative.divConnMixed - D'.derivative.divConnMixed }
      paracontrolled := D.paracontrolled - D'.paracontrolled
      powerTwo := D.powerTwo - D'.powerTwo
      powerThree := D.powerThree - D'.powerThree }

end YangMillsGlobal

end
