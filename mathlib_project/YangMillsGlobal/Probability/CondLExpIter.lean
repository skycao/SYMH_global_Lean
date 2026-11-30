/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.Process.Filtration
import YangMillsGlobal.Probability.CondLExp

/-! # Iterating supermartingale steps for `condLExp`

Internal infrastructure: a one-step supermartingale inequality
`condLExp (𝒢 (j+n)) (Q (n+1)) ≤ Q n` iterates to `condLExp (𝒢 j) (Q n) ≤ Q 0`.
-/

public section

namespace YangMillsGlobal

open MeasureTheory
open scoped ENNReal

/-- Iterating a one-step supermartingale inequality down to time `j`. -/
theorem condLExp_le_of_condLExp_succ_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (𝒢 : Filtration ℕ m₀) (j : ℕ)
    (Q : ℕ → Ω → ℝ≥0∞) (hQ : ∀ n, Measurable[𝒢 (j + n)] (Q n))
    (hstep : ∀ n, condLExp (𝒢 (j + n)) P (Q (n + 1)) ≤ᵐ[P] Q n) :
    ∀ n, condLExp (𝒢 j) P (Q n) ≤ᵐ[P] Q 0 := by
  intro n
  induction n with
  | zero =>
    have h := condLExp_eq_self (𝒢.le j) P (hQ 0)
    exact (Filter.EventuallyEq.of_eq (by simpa using h)).le
  | succ n ih =>
    have h1 : condLExp (𝒢 j) P (Q (n + 1)) =ᵐ[P]
        condLExp (𝒢 j) P (condLExp (𝒢 (j + n)) P (Q (n + 1))) :=
      (condLExp_condLExp_of_le (𝒢.mono (Nat.le_add_right j n)) (𝒢.le _) _).symm
    exact (h1.trans_le ((condLExp_mono (hstep n)))).trans ih

end YangMillsGlobal

end
