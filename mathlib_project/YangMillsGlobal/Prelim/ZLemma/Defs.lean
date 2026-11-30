/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Order.SetNotation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Shared definitions for the proof of the Z-lemma

`zAbove R Z j n` is the event that the process `Z` stays strictly above `R` at
the times `j, j+1, …, j+n`. For `j = 0` it is the event `{ν > n}` of the source
proof (`Yang-Mills_Global.tex` L3697), where `ν` is the first time `Z ≤ R`; the
formalization uses these events instead of stopped processes.
-/

public section

namespace YangMillsGlobal

/-- The event that `Z` stays strictly above `R` at the times `j, …, j + n`. -/
def zAbove {Ω : Type*} (R : ℝ) (Z : ℕ → Ω → ℝ) (j n : ℕ) : Set Ω :=
  ⋂ k ∈ Finset.range (n + 1), {ω | R < Z (j + k) ω}

theorem mem_zAbove_iff {Ω : Type*} {R : ℝ} {Z : ℕ → Ω → ℝ} {j n : ℕ} {ω : Ω} :
    ω ∈ zAbove R Z j n ↔ ∀ k ≤ n, R < Z (j + k) ω := by
  simp [zAbove]

/-- The event `zAbove R Z j n` is measurable when every `Z i` is measurable. -/
theorem measurableSet_zAbove {Ω : Type*} {mΩ : MeasurableSpace Ω} {R : ℝ} {Z : ℕ → Ω → ℝ}
    (hZ : ∀ i, Measurable (Z i)) (j n : ℕ) : MeasurableSet (zAbove R Z j n) := by
  unfold zAbove
  exact Finset.measurableSet_biInter _ fun k _ => measurableSet_lt measurable_const (hZ (j + k))

end YangMillsGlobal

end
