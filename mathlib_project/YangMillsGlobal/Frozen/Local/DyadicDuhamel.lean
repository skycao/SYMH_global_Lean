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
public import YangMillsGlobal.Frozen.Local.DyadicKernel

/-! # Duhamel integration in one dyadic time band -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [CompleteSpace E]

/-- The dyadic Duhamel block (D_{K,N}Ψ)(t, x) := ∬_{0<s<t} K_N(s, y; t, x) Ψ(s, y) ds dy
(`local:Duh-LWP-block` L7879–7892; on Y `object:eq-Duh-Y` L8235–8241: D^F_{Y,B,N} for
K = `yKernel q p`, D_{Y,B,N} for K = `yKernel p' p`). Bochner integral over (0, t) × 𝕋². The
norms below are ⊤ when the integrand is not integrable, so the junk value 0 is never charged;
a statement about this value itself assumes the integrability of its integrand. -/
noncomputable def dyadicDuhamel (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (χ : ℝ → ℝ)
    (N : ℝ) (Ψ : ℝ → Torus2 → E) (t : ℝ) (x : Torus2) : E :=
  ∫ z in Ioo 0 t ×ˢ (univ : Set Torus2), dyadicKernel K χ N t x z.1 z.2 (Ψ z.1 z.2)

end YangMillsGlobal

end
