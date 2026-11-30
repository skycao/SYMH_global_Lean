/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `close_YM_connection_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import YangMillsGlobal.Frozen.Initial.IsSmoothYMFlowFrom
public import YangMillsGlobal.Frozen.Section11.CapOf
public import YangMillsGlobal.Frozen.Section11.CurvatureL2
public import YangMillsGlobal.Frozen.Section5.DeterministicDecrease
public import YangMillsGlobal.Frozen.SmoothData.TimeScale1

import YangMillsGlobal.Proofs.Section11.CloseYMConnection

/-! # close_YM_connection -/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- A small decrease forces the admissible horizon to equal the curvature-only first time scale,
and gives a curvature lower bound at the endpoint (`le:close_YM_connection`, L14053–14064, read
under R-053 and with `|log T|` per F-§11-log; approval A-037). -/
theorem close_YM_connection (S : YMHSetting n 𝔤 V) :
  ∀ {ε Cchange r γ₀ γ₁ c₄ cᵣ : ℝ}, 0 < ε → 0 ≤ Cchange →
    2 < γ₀ → γ₀ < 5 / 2 → 0 ≤ γ₁ → 0 ≤ c₄ → 0 < cᵣ →
    ∃ δ₀ > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ {δ : ℝ}, 0 < δ → δ < δ₀ →
      ∀ {L : ℕ} {A : Torus2 → Conn} {H : Torus2 → V}
        {Bplus Bactual : ℝ → Torus2 → Conn} {h : ℝ → Torus2 → V},
        1 ≤ L → IsSmoothYMFlowFrom S A Bplus → Continuous H →
        let T : ℝ := capOf S ε δ r γ₀ A H L
        T < (L : ℝ)⁻¹ →
        deterministicDecrease S r γ₁ c₄ cᵣ T Bplus Bactual H h ≤ (16 * Cchange + 1) * T⁻¹ →
        ENNReal.ofReal T = timeScale1 S ε δ r γ₀ A 0 ∧
          (T < min δ ε → c * |Real.log T| / T ≤ curvatureL2 S (Bplus T)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Section11.close_YM_connection S
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
