/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `Prepared_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Analysis.TestDual
public import YangMillsGlobal.Frozen.Setting.OneFormVal
public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-! # Prepared -/

public section

open scoped NNReal

namespace YangMillsGlobal

@[expose] section

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

/-- The fields kept fixed across restart horizons. -/
structure Prepared (S : YMHSetting n 𝔤 V) where
  Bplus : ℝ → Torus2 → Conn
  B : ℝ → Torus2 → Conn
  g : ℝ → Torus2 → S.G
  A₀ : TestDual Conn
  H₀ : TestDual V
  Hrough : TestDual V
  C : ℝ → Torus2 → Conn
  H : ℝ → Torus2 → V
  q : Kernel Conn
  p' : Kernel Conn
  p : Kernel V

end

end YangMillsGlobal

end
