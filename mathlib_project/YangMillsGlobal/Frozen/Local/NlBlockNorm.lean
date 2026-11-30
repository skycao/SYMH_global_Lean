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
public import YangMillsGlobal.Frozen.Local.DyadicDuhamel
public import YangMillsGlobal.Frozen.Local.SolBlockNorm

/-! # Duhamel norm of a nonlinear forcing block -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [CompleteSpace E]

open Classical in
/-- ‖φ_M‖_{𝒩_M^{α,ν}} := ‖∬ q_{Y,B,M}(s,y;t,x) φ_M(s,y) ds dy‖_{S_M^{α+2,ν}} (`local:def-nl-norm`,
L8344–8351), for K = `yKernel q p` with q, p quantified as in R-028 (4); ⊤ unless the integrand is
integrable on (0, t) × 𝕋² for every (t, x) ∈ (0, T] × 𝕋² (Q7; through `solBlockNorm`, also ⊤
unless the output is in the parabolic C¹⁰ class, A1). χ is an argument (Q1). -/
noncomputable def nlBlockNorm (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (χ : ℝ → ℝ) (T α ν M : ℝ)
    (φ : ℝ → Torus2 → E) : ℝ≥0∞ :=
  if ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel K χ M t x z.1 z.2 (φ z.1 z.2))
        (Ioo 0 t ×ˢ univ)
  then solBlockNorm act B T (α + 2) ν M (dyadicDuhamel K χ M φ)
  else ⊤

end YangMillsGlobal

end
