/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `covHolderNormOf_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import YangMillsGlobal.Frozen.Setting.Torus2

/-!
# The weighted quantity of the covariant Hölder norms (frozen)

Source: `Yang-Mills_Global.tex` L6250–6255 (`defn:covariant_Holder`), L2540–2545
(`notation:higher-derivatives`); R-022 (1). Approval: `formalization/RULINGS.md#A-009`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

/-- The weighted quantity of `defn:covariant_Holder` (L6250–6255) for a given time-dependent
field `v` and covariant derivatives `D s i` (∇_{B(s),i}):
max_{0≤m≤1} sup_{s∈(0,T]} (s^{(−α+m)/2} ∧ 1) ‖∇^{(m)} v(s)‖_{L^∞}, with
‖∇^{(1)} v(s)‖_{L^∞} = Σ_i ‖∇_i v(s)‖_{L^∞} (`notation:higher-derivatives`, L2540–2545; R-022 (1)),
L^∞ as a supremum over 𝕋², with values in [0, ∞]. Only the values of `v` at s ∈ (0, T] matter. -/
noncomputable def covHolderNormOf {E : Type*} [NormedAddCommGroup E]
    (D : ℝ → Fin 2 → (Torus2 → E) → Torus2 → E) (α T : ℝ) (v : ℝ → Torus2 → E) : ℝ≥0∞ :=
  max (⨆ s ∈ Set.Ioc (0 : ℝ) T, ENNReal.ofReal (min (s ^ (-α / 2)) 1) * ⨆ x : Torus2, ‖v s x‖ₑ)
    (⨆ s ∈ Set.Ioc (0 : ℝ) T, ENNReal.ofReal (min (s ^ ((-α + 1) / 2)) 1) *
      ∑ i : Fin 2, ⨆ x : Torus2, ‖D s i (v s) x‖ₑ)

end YangMillsGlobal

end
