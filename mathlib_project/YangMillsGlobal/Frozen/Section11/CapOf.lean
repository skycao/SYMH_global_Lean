/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `capOf_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.SmoothData.TimeScale1
public import YangMillsGlobal.Frozen.SmoothData.TimeScale2

/-! # capOf -/

public section

open scoped NNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- The smooth horizon with the inverse
admissibility cap (L13375–13389). -/
@[expose] noncomputable def capOf (S : YMHSetting n 𝔤 V) (ε δ r γ₀ : ℝ) (A : Torus2 → Conn)
    (H : Torus2 → V) (L : ℕ) : ℝ≥0 :=
  Real.toNNReal (min (min (timeScale1 S ε δ r γ₀ A H) (timeScale2 S ε A))
    (ENNReal.ofReal ((L : ℝ)⁻¹))).toReal

end YangMillsGlobal

end
