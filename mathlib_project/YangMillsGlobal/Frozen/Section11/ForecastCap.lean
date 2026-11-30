/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `forecastCap_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Section11.CapOf
public import YangMillsGlobal.Frozen.Section11.ForecastIndex

/-! # forecastCap -/

public section

open scoped NNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- The two-star duration τ★★ (`defn:star_objects`, L13911–13949). -/
@[expose] noncomputable def forecastCap (S : YMHSetting n 𝔤 V) (ϰ ε δ γ₀ γ₁ : ℝ)
    (A : Torus2 → Conn) (H : Torus2 → V) : ℝ≥0 :=
  capOf S ε δ (rOf ϰ) γ₀ A H (forecastIndex S ϰ γ₁ A H)

end YangMillsGlobal

end
