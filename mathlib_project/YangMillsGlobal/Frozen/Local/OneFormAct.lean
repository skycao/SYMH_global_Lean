/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.Curvature
public import YangMillsGlobal.Frozen.Setting.TwoFormNorm

/-! # The componentwise action on one-forms -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The componentwise action on E-valued one-forms, X · (C₁, C₂) = (act X C₁, act X C₂)
(R-021 (8)), needed to state `IsCovHeatKernel` for 𝔭_B(𝔤²) (L8229–8231) with
`act = oneFormAct S.bracket`. Same map as the private `diagonalHeatAction` of
`Heat/CurvatureKernelBounds.lean`. -/
noncomputable def oneFormAct {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) : 𝔤 →ₗ[ℝ] OneFormVal E →ₗ[ℝ] OneFormVal E :=
  LinearMap.mk₂ ℝ (fun X u => WithLp.toLp 2 (fun j => act X (u j)))
    (fun X X' u => PiLp.ext fun j => by simp)
    (fun c X u => PiLp.ext fun j => by simp)
    (fun X u v => PiLp.ext fun j => by simp)
    (fun c X u => PiLp.ext fun j => by simp)

end YangMillsGlobal

end
