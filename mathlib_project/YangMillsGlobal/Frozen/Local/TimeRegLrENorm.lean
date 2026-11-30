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
public import YangMillsGlobal.Frozen.Local.TimeHolderLrENorm

/-! # Temporal regularity norms with spatial Lʳ values -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
/-- ‖f‖_{C^a_t L^r_x([0,T])} in [0, ∞] (`def:temporal-regularity-space`, L3567–3581; the three
branches of `timeRegularityNorm`). For a ∈ (−1, 0): the C^{1+a} norm of the primitive vanishing
at zero, taken pointwise in x, and ⊤ unless f is jointly a.e.-strongly measurable on
(0, T] × 𝕋² and s ↦ f(s, x) is integrable on (0, T] for a.e. x. The primitive is L^r_x-valued,
so its value on a null set of x does not enter the norm. For a = 0, which the source does not
define, the supremum norm sup_{t∈[0,T]} ‖f(t)‖_{L^r}, the C^0_t L^r_x norm used in §7 (L8306,
L8535–8539, L8649–8650). For a ∈ (0, 1]: the true C^a norm. -/
noncomputable def timeRegLrENorm (T a : ℝ) (r : ℝ≥0∞) (f : ℝ → Torus2 → E) : ℝ≥0∞ :=
  if a < 0 then
    if AEStronglyMeasurable (Function.uncurry f) ((volume.restrict (Ioc 0 T)).prod volume) ∧
        ∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => f s x) (Ioc 0 T) then
      timeHolderLrENorm T (1 + a) r (fun t x => ∫ s in (0 : ℝ)..t, f s x)
    else ⊤
  else if a = 0 then ⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (f t) r volume
  else timeHolderLrENorm T a r f

end YangMillsGlobal

end
