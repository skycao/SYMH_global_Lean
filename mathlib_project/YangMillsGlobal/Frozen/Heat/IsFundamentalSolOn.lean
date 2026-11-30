/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `isFundamentalSolOn_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import YangMillsGlobal.Frozen.Heat.IsClassicalSolOn
public import YangMillsGlobal.Frozen.Setting.TorusProj

/-!
# Fundamental solutions on 0 < s < t ≤ T (frozen)

Source: `Yang-Mills_Global.tex` L1453–1465 (`kernel:def-kernels`, the "i.e." clause
L1454–1461); R-021 (4), (5), (7). Approval: `formalization/RULINGS.md#A-008`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

/-- `p` is the fundamental solution of ∂_t φ = L(t) φ(t) on 0 < s < t ≤ T (the "i.e." clause of
`kernel:def-kernels`, L1454–1461): `p(s, y; t, x)` is jointly C^∞ on {0 < s < t ≤ T} (R-021 (7)),
and for every s ∈ (0, T) and smooth φ_s, the map t, x ↦ ∫ dy p(s, y; t, x) φ_s(y) on (s, T],
with value φ_s at t = s, is a classical solution on [s, T] × 𝕋². The slice s = 0 is not
included (R-021 (5)); values off the domain are irrelevant. -/
def IsFundamentalSolOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : ℝ → (Torus2 → E) → Torus2 → E) (T : ℝ)
    (p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) =>
        p q.1 (torusProj q.2.1) q.2.2.1 (torusProj q.2.2.2))
      {q | 0 < q.1 ∧ q.1 < q.2.2.1 ∧ q.2.2.1 ≤ T} ∧
    ∀ s ∈ Set.Ioo 0 T, ∀ φs : Torus2 → E, ContDiff ℝ (⊤ : ℕ∞) (φs ∘ torusProj) →
      ∃ φ : ℝ → Torus2 → E, IsClassicalSolOn L (Set.Icc s T) φ ∧ φ s = φs ∧
        ∀ t ∈ Set.Ioc s T, ∀ x : Torus2, φ t x = ∫ y, p s y t x (φs y)

end YangMillsGlobal

end
