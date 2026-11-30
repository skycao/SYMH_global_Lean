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
public import YangMillsGlobal.Frozen.Local.YEndSum

/-! # Direct sums of connection and Higgs kernels -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The End(Y)-valued kernel K₁(s, y; t, x) ⊕ K₂(s, y; t, x) (L8218–8234). With K₁ = 𝔮_B(𝔤²),
K₂ = 𝔭_B(V) this is 𝔮_{Y,B} (L8221); with K₁ = 𝔭_B(𝔤²), K₂ = 𝔭_B(V) it is 𝔭_{Y,B} (L8229). The
kernels enter as arguments, quantified in theorems over all kernels satisfying
`IsCovHeatKernelCurv S S.bracket T B` / `IsCovHeatKernel` (R-028 (4), R-014). -/
noncomputable def yKernel (K₁ : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (K₂ : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V) :
    ℝ → Torus2 → ℝ → Torus2 → NoiseSpace 𝔤 V →L[ℝ] NoiseSpace 𝔤 V :=
  fun s y t x => yEndSum (K₁ s y t x) (K₂ s y t x)

end YangMillsGlobal

end
