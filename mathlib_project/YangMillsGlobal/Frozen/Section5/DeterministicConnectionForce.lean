/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `deterministicConnectionForce_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import YangMillsGlobal.Frozen.Section5.BackgroundDeturckForce
public import YangMillsGlobal.Frozen.Section5.DeterministicHiggsCurrent

/-! # Combined DeTurck and Higgs forcing for the connection -/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The connection forcing of L6708: `backgroundDeturckForce` at the background B plus the
Higgs current at B + C (L6856–6858). -/
@[expose] noncomputable def deterministicConnectionForce (S : YMHSetting n 𝔤 V)
    (B C : Torus2 → OneFormVal 𝔤) (H : Torus2 → V) (x : Torus2) : OneFormVal 𝔤 :=
  backgroundDeturckForce S B C x + deterministicHiggsCurrent S (B + C) H x

end YangMillsGlobal

end
