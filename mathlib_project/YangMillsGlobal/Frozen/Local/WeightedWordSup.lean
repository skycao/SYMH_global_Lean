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
public import YangMillsGlobal.Frozen.Local.SpaceTimeDerivativeWord

/-! # Weighted supremum norm of a single derivative word -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- ‖t^{−η/2} ∇^w φ‖_{L^∞_{t,x}([0,T]×𝕋²)} for one word w, as a supremum over (0, T] × 𝕋² in
[0, ∞] (as `covHolderNormOf`). On the parabolic C¹⁰ class every word of order ≤ 10 is
continuous on (0, T] × 𝕋², so this is the essential supremum ({t = 0} is null). For B smooth
on (0, T] × 𝕋² (the Yang–Mills flow in every theorem) the words are the classical ones. -/
noncomputable def weightedWordSup (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T η : ℝ) (φ : ℝ → Torus2 → E) (w : List (Option (Fin 2))) : ℝ≥0∞ :=
  ⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
    ENNReal.ofReal (t ^ (-η / 2)) * ‖spaceTimeDerivativeWord act B T φ w t x‖ₑ

end YangMillsGlobal

end
