/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `isPropagationFrom_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import YangMillsGlobal.Frozen.Analysis.IsContNegHolderOn
public import YangMillsGlobal.Frozen.Heat.IsClassicalSolOn

/-!
# Propagation of 𝒞^{−κ}_x initial data (frozen)

Source: `Yang-Mills_Global.tex` L6229–6241 (`notation:linear-propagation`); R-021 (1)–(3).
Approval: `formalization/RULINGS.md#A-008`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

/-- `v` is the solution of ∂_t v = L(t) v(t) on (0, T] with v(0) = v₀ ∈ 𝒞^{−κ}_x
(`notation:linear-propagation`, L6229–6241; R-021 (2), (3)): `v` is a classical solution on
(0, T] × 𝕋², it extends to a C⁰_t 𝒞^{−κ}_x map on [0, T] with value v₀ at time 0 (so
v(t) → v₀ in 𝒞^{−κ}_x as t ↓ 0), and sup_{t ∈ (0,T]} t^{κ/2} ‖v(t)‖_{L^∞} < ∞. -/
def IsPropagationFrom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ → (Torus2 → E) → Torus2 → E) (κ T : ℝ) (v₀ : TestDual E) (v : ℝ → Torus2 → E) :
    Prop :=
  IsClassicalSolOn L (Set.Ioc 0 T) v ∧
    (∃ w : ℝ → TestDual E, IsContNegHolderOn (-κ) (Set.Icc 0 T) w ∧ w 0 = v₀ ∧
      ∀ t ∈ Set.Ioc 0 T, IsRepresentedBy (w t) (v t)) ∧
    ∃ C : ℝ, ∀ t ∈ Set.Ioc 0 T, ∀ x : Torus2, t ^ (κ / 2) * ‖v t x‖ ≤ C

end YangMillsGlobal

end
