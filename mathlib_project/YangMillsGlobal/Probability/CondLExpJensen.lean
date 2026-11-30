/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation

/-! # Conditional Jensen inequality for `condLExp`

For a function `φ : ℝ≥0∞ → ℝ≥0∞` that is a countable infimum of affine maps
`x ↦ a i + b i * x` (for instance a concave nondecreasing function), we prove
`E[φ(X) | m] ≤ φ(E[X | m])` almost everywhere. Internal infrastructure.
-/

public section

namespace YangMillsGlobal

open MeasureTheory
open scoped ENNReal

variable {Ω : Type*} {m₀ : MeasurableSpace Ω}

/-- `condLExp` of an affine function of `X`. -/
theorem condLExp_const_add_mul_ae_eq {m : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    (hm : m ≤ m₀) [SigmaFinite (P.trim hm)] (a b : ℝ≥0∞) {X : Ω → ℝ≥0∞}
    (hX : AEMeasurable X P) :
    condLExp m P (fun ω => a + b * X ω) =ᵐ[P] fun ω => a + b * condLExp m P X ω := by
  have h1 := condLExp_add_left (mΩ := m) (P := P) (fun ω => b * X ω)
    (X := fun _ : Ω => a) aemeasurable_const
  have h2 := condLExp_smul (mΩ := m) (P := P) X hX b
  have h3 := condLExp_const (mΩ := m) hm P a
  filter_upwards [h1, h2] with ω e1 e2
  have e1' : condLExp m P (fun ω => a + b * X ω) ω
      = condLExp m P (fun _ : Ω => a) ω + condLExp m P (fun ω => b * X ω) ω := e1
  rw [e1', h3]
  have e2' : condLExp m P (fun ω => b * X ω) ω = b * condLExp m P X ω := e2
  rw [e2']

/-- Conditional Jensen for a function that is a countable infimum of affine maps
`x ↦ a i + b i * x` on `ℝ≥0∞` (e.g. a concave nondecreasing function). -/
theorem condLExp_comp_le_of_eq_iInf_affine {m : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    (hm : m ≤ m₀) [SigmaFinite (P.trim hm)] {ι : Type*} [Countable ι]
    (a b : ι → ℝ≥0∞) {φ : ℝ≥0∞ → ℝ≥0∞} (hφ : ∀ x, φ x = ⨅ i, (a i + b i * x))
    {X : Ω → ℝ≥0∞} (hX : AEMeasurable X P) :
    condLExp m P (fun ω => φ (X ω)) ≤ᵐ[P] fun ω => φ (condLExp m P X ω) := by
  have key : ∀ i, condLExp m P (fun ω => φ (X ω)) ≤ᵐ[P]
      fun ω => a i + b i * condLExp m P X ω := fun i => by
    have hle : (fun ω => φ (X ω)) ≤ᵐ[P] fun ω => a i + b i * X ω :=
      Filter.Eventually.of_forall fun ω => by
        change φ (X ω) ≤ a i + b i * X ω
        rw [hφ]; exact iInf_le (fun i => a i + b i * X ω) i
    filter_upwards [condLExp_mono (mΩ := m) hle, condLExp_const_add_mul_ae_eq hm (a i) (b i) hX]
      with ω h1 h2
    exact h1.trans_eq h2
  filter_upwards [ae_all_iff.2 key] with ω hω
  rw [hφ]
  exact le_iInf hω

end YangMillsGlobal

end
