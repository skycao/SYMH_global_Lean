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

/-! # The weight on rough initial data -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

/-- The rough-data weight w := 2κ (macro `\roughdataweight`, L609), used in Λ_T(F) (L8370; A2). -/
noncomputable def roughDataWeightOf (ϰ : ℝ) : ℝ := 2 * kappaOf ϰ

end YangMillsGlobal

end
