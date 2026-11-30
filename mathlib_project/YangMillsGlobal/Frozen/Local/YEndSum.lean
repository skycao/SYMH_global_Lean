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

/-! # Direct sums of connection and Higgs endomorphisms -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The direct sum a ⊕ b ∈ End(Y) of a ∈ End(𝔤²) and b ∈ End(V) (L8221–8231). -/
noncomputable def yEndSum (a : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) (b : V →L[ℝ] V) :
    NoiseSpace 𝔤 V →L[ℝ] NoiseSpace 𝔤 V :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (OneFormVal 𝔤) V).symm.toContinuousLinearMap ∘L
    (a.prodMap b) ∘L (WithLp.prodContinuousLinearEquiv 2 ℝ (OneFormVal 𝔤) V).toContinuousLinearMap

end YangMillsGlobal

end
