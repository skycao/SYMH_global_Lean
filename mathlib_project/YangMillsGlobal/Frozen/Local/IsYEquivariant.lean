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
public import YangMillsGlobal.Frozen.Local.IsYRepRelated

/-! # Equivariance of bilinear maps on the joint field space -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Group-level equivariance of a bilinear Q : Y × Y → Y (Q14, L2708, L8379 ff., L8846):
Q(ρ_Y(g)u, ρ_Y(g)v) = ρ_Y(g) Q(u, v) for every g ∈ G, stated relationally. It is non-vacuous
because every X has an Ad_g X (conjugation preserves the range of ι by `mem_range_ι`, see
`YMHSetting.conj_mem_range_ι`); that existence is a proof obligation, not stated here. -/
def IsYEquivariant (S : YMHSetting n 𝔤 V)
    (Q : NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V) : Prop :=
  ∀ (g : S.G) (u u' v v' : NoiseSpace 𝔤 V), IsYRepRelated S g u u' → IsYRepRelated S g v v' →
    IsYRepRelated S g (Q u v) (Q u' v')

end YangMillsGlobal

end
