/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.Defs
import YangMillsGlobal.YMFlow.DeTurck.SmoothLocal
import YangMillsGlobal.YMFlow.Gauge.FlowCovariance

/-! # Short-time smooth Yang–Mills flow with a uniform lifespan -/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A bound for a connection and its first spatial derivatives gives a common
positive lifespan for all smooth initial connections satisfying that bound. -/
theorem yangMillsLocalSmooth (S : YMHSetting n 𝔤 V) (M : ℝ) (hM : 0 ≤ M) :
    ∃ T : ℝ, 0 < T ∧ T ≤ 1 ∧ ∀ (A : Torus2 → OneFormVal 𝔤),
      ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj) → ConnC1Bound M A →
      ∃ B, IsYMFlowOn S (Set.Icc 0 T) B ∧ B 0 = A := by
  obtain ⟨T, hT, hT₁, hlocal⟩ := deTurckPicardSmooth S M hM
  refine ⟨T, hT, hT₁, fun A hA hb => ?_⟩
  obtain ⟨U, hU, hU0⟩ := hlocal A hA hb
  obtain ⟨B, hB, hB0⟩ := TemporalGauge.undoDeTurckSmooth S hT hU
  exact ⟨B, hB, hB0.trans hU0⟩

end YangMillsGlobal

end
