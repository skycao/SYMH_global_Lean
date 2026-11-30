/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `connectionEnergyNorm_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Section5.WeightedDerivativeMixedNorm

/-! # Energy norm for the connection correction -/

@[expose] public section

open scoped ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- max_{0≤j≤1} ‖t^(j/2) ∇_B^(j) C‖_{L^∞_t L²_x}, the left side of the connection energy
estimate (L6735–6738). -/
noncomputable def connectionEnergyNorm (S : YMHSetting n 𝔤 V) (T : ℝ)
    (B C : ℝ → Torus2 → OneFormVal 𝔤) : ℝ≥0∞ :=
  ⨆ j : Fin 2,
    weightedDerivativeMixedNorm (oneFormAct S.bracket) B T ⊤ 2
      (fun t => t ^ (((j : ℕ) : ℝ) / 2)) C j

end YangMillsGlobal

end
