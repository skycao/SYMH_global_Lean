/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `RestartMaps_IsPathMeasurable_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Section11.RestartMaps

/-! # RestartMaps.IsPathMeasurable -/

public section

open MeasureTheory
open scoped NNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

/-- Test-coordinate joint measurability and prefix dependence
for the full closed path. -/
@[expose] def RestartMaps.IsPathMeasurable {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}
    (M : RestartMaps S ϰ a ε δ γ₀) : Prop :=
  (∀ φ (D : StepPath S → ℝ → TestDual Conn), D = StepPath.A ∨ D = StepPath.U ∨
    D = (fun u t => (u.state t).Aminus) →
    Measurable[_, borel Conn]
      (fun y : ℝ≥0 × (RestartState S ϰ a ε δ γ₀ × TestedWienerPath Noise) =>
        D (M.path y.2) y.1 φ)) ∧
  (∀ φ (D : StepPath S → ℝ → TestDual V), D = StepPath.H ∨ D = StepPath.Z ∨
    D = (fun u t => (u.state t).Hminus) →
    Measurable[_, borel V]
      (fun y : ℝ≥0 × (RestartState S ϰ a ε δ γ₀ × TestedWienerPath Noise) =>
        D (M.path y.2) y.1 φ)) ∧
  ∀ b x x' (t : ℝ≥0), (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ t → x i = x' i) →
    let u := M.path (b, x)
    let v := M.path (b, x')
    u.A t = v.A t ∧ u.H t = v.H t ∧ u.U t = v.U t ∧ u.Z t = v.Z t ∧
      u.state t = v.state t

end YangMillsGlobal

end
