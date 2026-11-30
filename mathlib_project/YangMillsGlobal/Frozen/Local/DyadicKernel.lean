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
public import YangMillsGlobal.Frozen.Local.DyadicCutoffN

/-! # Time-localized heat kernels at a dyadic scale -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The dyadic kernel K_N(s, y; t, x) := χ_N(t − s) K(s, y; t, x) (`local:eq-qB-N` L7858–7860,
`local:eq-pB-N` L7874–7877, and on Y `object:eq-qb-Y` L8223, `object:eq-pb-Y` L8231). Argument
order (t, x, s, y) as in #106's `lagLocalizedCovariantHeatKernel`; the mollified kernel is
ρ_ε(t − s) K_N (`lagLocalizedCovariantHeatKernel_eq_rhoEps_smul_dyadicKernel`, companion
module). -/
noncomputable def dyadicKernel (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (χ : ℝ → ℝ)
    (N t : ℝ) (x : Torus2) (s : ℝ) (y : Torus2) : E →L[ℝ] E :=
  dyadicCutoffN χ N (t - s) • K s y t x

end YangMillsGlobal

end
