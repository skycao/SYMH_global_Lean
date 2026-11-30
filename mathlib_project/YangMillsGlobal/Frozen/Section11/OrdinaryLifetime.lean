/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `ordinaryLifetime_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Section11.CertifiedAt
public import YangMillsGlobal.Frozen.Section11.CertifiedLifetime

/-! # ordinaryLifetime -/

public section

open scoped NNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

/-- The supremum of positive certified horizons bounded by the cap. -/
@[expose] noncomputable def ordinaryLifetime (S : YMHSetting n 𝔤 V) (ϰ : ℝ) (cap : ℝ≥0)
    (χ ρ : ℝ → ℝ) (d : Prepared S) (Bext : ℝ → Torus2 → Conn)
    (w : ℝ → TestDual Noise) : ℝ≥0 :=
  certifiedLifetime cap (fun T => {w' | certifiedAt S ϰ cap T χ ρ d Bext w'}) w

end YangMillsGlobal

end
