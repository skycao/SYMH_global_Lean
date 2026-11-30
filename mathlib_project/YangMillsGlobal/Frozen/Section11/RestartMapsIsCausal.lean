/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `RestartMaps_IsCausal_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Section11.RestartMaps

/-! # RestartMaps.IsCausal -/

public section

open MeasureTheory
open scoped NNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Noise" => NoiseSpace 𝔤 V

/-- Measurability and strict causal dependence needed by the
chain interface. -/
@[expose] def RestartMaps.IsCausal {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}
    (M : RestartMaps S ϰ a ε δ γ₀) : Prop :=
  Measurable M.duration ∧ Measurable M.next ∧
  ∀ b x x' (r : ℝ≥0), (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ r → x i = x' i) →
    M.duration (b, x) < r → M.duration (b, x') < r ∧ M.next (b, x') = M.next (b, x)

end YangMillsGlobal

end
