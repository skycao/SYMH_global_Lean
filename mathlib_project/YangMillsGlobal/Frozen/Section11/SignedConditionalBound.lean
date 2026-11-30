/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `SignedConditionalBound_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation

/-! # SignedConditionalBound -/

public section

open MeasureTheory

namespace YangMillsGlobal

/-- Signed conditional integral with finite conditional positive and negative parts, for a
sub-σ-algebra on which the restricted measure is σ-finite (author decision R-056). -/
@[expose] def SignedConditionalBound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (m : MeasurableSpace Ω) (Y B : Ω → ℝ) : Prop :=
  (∃ hm : m ≤ mΩ, SigmaFinite (P.trim hm)) ∧
  let A := condLExp m P (fun x => ENNReal.ofReal (Y x))
  let N := condLExp m P (fun x => ENNReal.ofReal (-Y x))
  (∀ᵐ x ∂P, A x < ⊤ ∧ N x < ⊤ ∧ (A x).toReal - (N x).toReal ≤ B x) ∧
  (Integrable Y P → ∀ᵐ x ∂P, MeasureTheory.condExp m P Y x ≤ B x)

end YangMillsGlobal

end
