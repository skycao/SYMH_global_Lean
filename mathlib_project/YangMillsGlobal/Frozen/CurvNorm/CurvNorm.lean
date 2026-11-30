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
public import YangMillsGlobal.Frozen.CurvNorm.CovariantDerivativeWords
public import YangMillsGlobal.Frozen.CurvNorm.WeightedTwoFormSup

/-! # Time-weighted curvature control norm -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- 𝓕_{I,k}(G) := Σ_{j=0}^{k} (‖(t − s₀)^{(j+1)/2} ∇^{(j)}_B G‖_{L²_t L^∞_x(I)} +
‖(t − s₀)^{j/2} ∇^{(j)}_B G‖_{L¹_t L^∞_x(I)}) for I = [s₀, t₀] (`def:Fnorm`, L1476–1486,
restated L4043–4050), in [0, ∞], each ‖∇^{(j)} ·‖ the sum over the ordered words of length j
(L2540–2546). Applied to G = F_B (`curvature S (B t)`) and to weighted versions such as
t^{−(1−w)/2} F_B (L1798, L4317, L8370). 𝓕_{t,k} is s₀ = 0, t₀ = t (L1485). The endpoints of I
do not matter (`curvNorm_eq_Ioc`, companion module). -/
noncomputable def curvNorm (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (G : ℝ → Torus2 → Fin 2 → Fin 2 → 𝔤) (s₀ t₀ : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (k + 1), ((covariantDerivativeWords j).map fun w =>
    (∫⁻ t in Icc s₀ t₀, weightedTwoFormSup S B G w (((j : ℝ) + 1) / 2) s₀ t ^ (2 : ℝ)) ^
        (1 / 2 : ℝ) +
      ∫⁻ t in Icc s₀ t₀, weightedTwoFormSup S B G w ((j : ℝ) / 2) s₀ t).sum

end YangMillsGlobal

end
