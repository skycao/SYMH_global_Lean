/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `forecastIndex_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.SmoothData.CovEnergy

/-! # forecastIndex -/

public section

open scoped NNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- The energy-only index L★ (`defn:star_objects`, L13911–13949). -/
@[expose] noncomputable def forecastIndex (S : YMHSetting n 𝔤 V) (ϰ γ₁ : ℝ)
    (A : Torus2 → Conn) (H : Torus2 → V) : ℕ :=
  max 1 ⌈((covEnergy S (rOf ϰ) γ₁ 3 A H).toReal ^ (1 / 10 : ℝ))⌉₊

end YangMillsGlobal

end
