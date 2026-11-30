/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `heatFlow_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import YangMillsGlobal.Frozen.Analysis.FreqAngle
public import YangMillsGlobal.Frozen.Analysis.TestDual
public import YangMillsGlobal.Frozen.Analysis.TrigCos
public import YangMillsGlobal.Frozen.Analysis.TrigSin

/-!
# The heat flow of a distribution on 𝕋² (frozen)

Source: `Yang-Mills_Global.tex` L3413–3415 (`def:Holder-space`; heat-flow form of the norm).
Approval: `formalization/RULINGS.md#A-004`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

/-- The heat flow e^{tΔ}u of a distribution, as a function on 𝕋², through its Fourier series:
(e^{tΔ}u)(x) = (2π)⁻² Σ_{k ∈ ℤ²} e^{−t|k|²} (u(cos(k·)) cos(k·x) + u(sin(k·)) sin(k·x)).
For a distribution `u` and t > 0 the series converges; otherwise its value is junk (0). -/
noncomputable def heatFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (t : ℝ)
    (u : TestDual E) (x : Torus2) : E :=
  (2 * Real.pi)⁻¹ ^ 2 • ∑' k : Fin 2 → ℤ, Real.exp (-t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) •
    (Real.Angle.cos (freqAngle k x) • u (trigCos k) +
      Real.Angle.sin (freqAngle k x) • u (trigSin k))

end YangMillsGlobal

end
