/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `equivariantTensorProjections_v1`.
-- See frozen-anchors.json. Do not edit.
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

/-!
# EquivariantTensorProjections

The equivariant tensor projections of `local:prop-paracontrolled` (L10078–10082).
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

/-- Candidate for `local:prop-paracontrolled` (L10078–10082), the space of `G`-equivariant
linear maps `Y ⊗ Y → Y`. -/
@[expose] def equivariantTensorProjections (S : YMHSetting n 𝔤 V) :
    Submodule ℝ (Y₂ →ₗ[ℝ] Y) where
  carrier := {L | IsYEquivariant S (TensorProduct.curry L)}
  zero_mem' := by
    intro γ u u' v v' hu hv
    exact ⟨fun i => by simp [IsAdRelated], by simp⟩
  add_mem' := by
    intro L M hL hM γ u u' v v' hu hv
    obtain ⟨hL₁, hL₂⟩ := hL γ u u' v v' hu hv
    obtain ⟨hM₁, hM₂⟩ := hM γ u u' v v' hu hv
    constructor
    · intro i
      simpa [IsAdRelated, TensorProduct.curry_apply, map_add, Matrix.add_mul, Matrix.mul_add]
        using congrArg₂ (· + ·) (hL₁ i) (hM₁ i)
    · simpa [TensorProduct.curry_apply, map_add] using congrArg₂ (· + ·) hL₂ hM₂
  smul_mem' := by
    intro a L hL γ u u' v v' hu hv
    obtain ⟨hL₁, hL₂⟩ := hL γ u u' v v' hu hv
    constructor
    · intro i
      simpa [IsAdRelated, TensorProduct.curry_apply, map_smul, Matrix.smul_mul, Matrix.mul_smul]
        using congrArg (a • ·) (hL₁ i)
    · simpa [TensorProduct.curry_apply, map_smul] using congrArg (a • ·) hL₂

end YangMillsGlobal

end
