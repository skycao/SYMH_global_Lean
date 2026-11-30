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
public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.CurvNorm.GronwallFactor

/-! # Gronwall loss for perturbations of heat propagation -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- M_T(B, k) := Gr_T(C₀ F_B) (1 + 𝓕_{T,2}(F_B))^k (`notation:gronwall-F-pert`, L6274–6279),
with C₀ an explicit argument (Q3). The same C₀ as in `gronwallFactor` and `lossFactor`: each
statement holds for all sufficiently large C₀ (`∀ᶠ C₀ in atTop`), and a statement with M_T in
a hypothesis has the form `∀ᶠ C₀ in atTop, ∃ c₀ ∈ (0, 1], …` (L6286–6290). -/
noncomputable def gronwallPertLoss (S : YMHSetting n 𝔤 V) (C₀ T : ℝ)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (k : ℕ) : ℝ≥0∞ :=
  gronwallFactor C₀ (fun t => curvature S (B t)) 0 T *
    (1 + curvNorm S B (fun t => curvature S (B t)) 0 T 2) ^ k

end YangMillsGlobal

end
