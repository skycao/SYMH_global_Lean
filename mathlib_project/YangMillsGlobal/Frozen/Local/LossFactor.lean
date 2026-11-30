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
public import YangMillsGlobal.Frozen.Params.RoughDataWeightOf
public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.CurvNorm.GronwallFactor

/-! # Curvature loss in the local solution estimates -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Λ_T(F) := exp(C₀ ‖F‖_{L¹_tL^∞_x([0,T])}) (1 + 𝓕_{T,100}(F) + T^{(1−w)/2}
𝓕_{T,1}(t^{−(1−w)/2} F))^{100} with F = F_B and w = 2κ (`local:eq-lossfactor`, L8366–8370), in
[0, ∞], the exponential written as Gr_T(C₀ F_B). C₀ is an explicit real argument; each §7
theorem holds for all sufficiently large C₀ (`∀ᶠ C₀ in atTop`, Q3). -/
noncomputable def lossFactor (S : YMHSetting n 𝔤 V) (C₀ ϰ T : ℝ)
    (B : ℝ → Torus2 → OneFormVal 𝔤) : ℝ≥0∞ :=
  gronwallFactor C₀ (fun t => curvature S (B t)) 0 T *
    (1 + curvNorm S B (fun t => curvature S (B t)) 0 T 100 +
      ENNReal.ofReal (T ^ ((1 - roughDataWeightOf ϰ) / 2)) *
        curvNorm S B (fun t x i k => (t ^ (-(1 - roughDataWeightOf ϰ) / 2)) •
          curvature S (B t) x i k) 0 T 1) ^ (100 : ℕ)

end YangMillsGlobal

end
