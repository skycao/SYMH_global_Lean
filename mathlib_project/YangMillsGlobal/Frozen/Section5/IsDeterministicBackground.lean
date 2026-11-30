/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `IsDeterministicBackground_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom

/-! # The Yang–Mills background for the deterministic estimates -/

@[expose] public section

open Set
open scoped ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The background of §5 (L6155–6165, L6704): a Yang–Mills flow on (0, T] with the
initial trace of `IsYMFlowFrom`, and finite M₀ and M₁. In two dimensions F_B is determined
by its (0, 1) component, which carries the weights t^((1+κ)/2) and t^(1+κ/2). -/
def IsDeterministicBackground (S : YMHSetting n 𝔤 V) (κ T : ℝ)
    (B₀ : TestDual (OneFormVal 𝔤)) (B : ℝ → Torus2 → OneFormVal 𝔤) : Prop :=
  IsYMFlowFrom S κ T B₀ B ∧
    (⨆ t ∈ Ioc 0 T, ⨆ x : Torus2,
      ENNReal.ofReal (t ^ ((1 + κ) / 2)) * ‖curvature S (B t) x 0 1‖ₑ) < ⊤ ∧
    (∑ i : Fin 2, ⨆ t ∈ Ioc 0 T, ⨆ x : Torus2,
      ENNReal.ofReal (t ^ (1 + κ / 2)) *
        ‖covD S.bracket (B t) i (fun y => curvature S (B t) y 0 1) x‖ₑ) < ⊤

end YangMillsGlobal

end
