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

/-! # The infinitesimal action on the joint field space -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The infinitesimal action ad ⊕ ad ⊕ ρ_* of 𝔤 on Y = 𝔤² ⊕ V (`local:notation-unified`,
L8213–8216; Q5), on the frozen `NoiseSpace 𝔤 V` (Euclidean norm, ‖(C, Φ)‖² = Σ_j ‖C_j‖² + ‖Φ‖²):
X · (C, Φ) = ((ad X) C_1, (ad X) C_2, ρ_*(X) Φ). Used as the `act` of `covD`, so that
∇_{B,i} acts componentwise (Q5). -/
noncomputable def yAct (S : YMHSetting n 𝔤 V) :
    𝔤 →ₗ[ℝ] NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V :=
  LinearMap.mk₂ ℝ
    (fun X y => WithLp.toLp 2
      (WithLp.toLp 2 (fun j => S.bracket X (y.fst j)), S.ρStar X y.snd))
    (fun X X' y => WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun j => by simp) (by simp)))
    (fun c X y => WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun j => by simp) (by simp)))
    (fun X y y' => WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun j => by simp) (by simp)))
    (fun c X y => WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun j => by simp) (by simp)))

end YangMillsGlobal

end
