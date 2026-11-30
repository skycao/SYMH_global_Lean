/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `higgsCurrentForceNorm_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Section5.DeterministicHiggsCurrent
public import YangMillsGlobal.Frozen.Section5.WeightedDerivativeMixedNorm

/-! # Forcing norms for the Higgs current -/

@[expose] public section

open scoped ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- ‖𝐁(H ⊗ ∇_{B+C} H)‖_{L¹_t L²_x} + ‖t^(1/2) 𝐁(H ⊗ ∇_{B+C} H)‖_{L²_{t,x}}, the forcing
norms of the Higgs current in the connection energy estimate (L6735–6736, L7374–7377). -/
noncomputable def higgsCurrentForceNorm (S : YMHSetting n 𝔤 V) (T : ℝ)
    (B C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V) : ℝ≥0∞ :=
  let J := fun t => deterministicHiggsCurrent S (B t + C t) (H t)
  weightedDerivativeMixedNorm (oneFormAct S.bracket) B T 1 2 (fun _ => 1) J 0 +
    weightedDerivativeMixedNorm (oneFormAct S.bracket) B T 2 2 (fun t => t ^ (1 / 2 : ℝ)) J 0

end YangMillsGlobal

end
