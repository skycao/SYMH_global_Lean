/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `deterministicDecrease_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import YangMillsGlobal.Frozen.Section5.HiggsFourDissipation
public import YangMillsGlobal.Frozen.Setting.CovDivCurvature

/-! # The decrease term in the deterministic energy bound -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The decrease in L7267–7272. The two unnormalized Lᵖ coefficients come from L6768.
The argument `Bplus` is the smooth reference flow, and `A` is the actual B+C. -/
noncomputable def deterministicDecrease (S : YMHSetting n 𝔤 V)
    (r γ₁ c₄ cᵣ t : ℝ) (Bplus A : ℝ → Torus2 → OneFormVal 𝔤)
    (h₀ : Torus2 → V) (h : ℝ → Torus2 → V) : ℝ :=
  let R := (eLpNorm h₀ (ENNReal.ofReal r) volume).toReal
  let Q := (eLpNorm h₀ 4 volume).toReal
  2 * (∫ s in Ioc 0 t, ∫ x : Torus2, ‖covDivCurvature S (Bplus s) x‖ ^ 2) +
    (if 1 ≤ R then cᵣ * R ^ (3 + 2 : ℝ) * t else 0) +
    (if 1 ≤ Q then
      max (γ₁ * ((eLpNorm (h t) 4 volume).toReal) ^ (γ₁ - 4) *
        higgsFourDissipation S t A h) (c₄ * Q ^ (γ₁ + 2) * t) else 0)

end YangMillsGlobal

end
