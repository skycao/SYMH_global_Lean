/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `deterministicContinuityNorm_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import YangMillsGlobal.Frozen.Section5.WeightedDerivativeMixedNorm

/-! # Weighted continuity norm for deterministic fields -/

@[expose] public section

open scoped ENNReal

namespace YangMillsGlobal

variable {𝔤 : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- N_ψ(T; a) = max_{0≤j≤2} ‖t^((j+a)/2) ∇_B^(j) ψ‖_{L^∞_{t,x}} (L6828–6835). Take a = 0
and `oneFormAct S.bracket` for the connection correction, and a = κ and `higgsAct S` for
H, H_reg and H_rlin. -/
noncomputable def deterministicContinuityNorm (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T a : ℝ) (u : ℝ → Torus2 → E) : ℝ≥0∞ :=
  ⨆ j : Fin 3,
    weightedDerivativeMixedNorm act B T ⊤ ⊤
      (fun t => t ^ (((j : ℕ) + a) / 2)) u j

end YangMillsGlobal

end
