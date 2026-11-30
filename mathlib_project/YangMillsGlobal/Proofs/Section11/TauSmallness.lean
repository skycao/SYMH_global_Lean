/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import YangMillsGlobal.Frozen.Initial.IsSmoothYMFlowFrom
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Setting.Curvature
public import YangMillsGlobal.Frozen.Setting.TwoFormNorm
public import YangMillsGlobal.Frozen.SmoothData.TimeScale1
public import YangMillsGlobal.Frozen.SmoothData.TimeScale2

import YangMillsGlobal.Global.OrdinarySmoothSmallness

/-! # Proof of `tau_smallness` -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal.Proofs.Section11

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- Provider of the frozen anchor `tau_smallness_v1`. -/
theorem tau_smallness (S : YMHSetting n 𝔤 V) :
  (∃ C > (0 : ℝ),
    ∀ {ε δ r γ₀ : ℝ} {A : Torus2 → Conn} {B : ℝ → Torus2 → Conn},
      0 < ε → ε ≤ 10 ^ (-10 : ℤ) → 0 < δ → IsSmoothYMFlowFrom S A B →
      let T := (min (timeScale1 S ε δ r γ₀ A 0) (timeScale2 S ε A)).toReal
      Real.sqrt T * Real.sqrt
        (∫ t in (0 : ℝ)..T, (⨆ x, twoFormNorm (curvature S (B t) x)) ^ 2) ≤
        C * Real.sqrt ε * |Real.log T|) ∧
  ∀ C₀ : ℝ, 0 ≤ C₀ → ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ ε₁ > (0 : ℝ), ∀ {ε δ r γ₀ : ℝ} {A : Torus2 → Conn} {B : ℝ → Torus2 → Conn},
      ε ∈ Ioc 0 ε₁ → 0 < δ → IsSmoothYMFlowFrom S A B →
      let T := (min (timeScale1 S ε δ r γ₀ A 0) (timeScale2 S ε A)).toReal
      lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) :=
  tau_smallness_internal_thm S

end YangMillsGlobal.Proofs.Section11

end
