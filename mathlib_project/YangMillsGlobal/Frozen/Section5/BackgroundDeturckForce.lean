/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `backgroundDeturckForce_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-! # Nonlinear forcing in the background DeTurck equation -/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The quadratic and cubic force after linearizing the background DeTurck
equation. Each first derivative uses the background connection. -/
@[expose] noncomputable def backgroundDeturckForce (S : YMHSetting n 𝔤 V)
    (B u : Torus2 → OneFormVal 𝔤) (x : Torus2) : OneFormVal 𝔤 :=
  WithLp.toLp 2 fun i => ∑ j,
    ((2 : ℝ) • S.bracket (u x j) (covD S.bracket B j (fun y => u y i) x) -
      S.bracket (u x j) (covD S.bracket B i (fun y => u y j) x) +
      S.bracket (u x j) (S.bracket (u x j) (u x i)))

end YangMillsGlobal

end
