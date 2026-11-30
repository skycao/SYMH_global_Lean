/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `IsDyadicSum_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy

/-! # IsDyadicSum -/

public section

open scoped NNReal

namespace YangMillsGlobal

/-- A distribution represented by a dyadic tail
of smooth fields (L13557–13569). -/
@[expose] def IsDyadicSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : ℕ) (f : ℕ → Torus2 → E) (u : TestDual E) : Prop :=
  (∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j ∘ torusProj)) ∧
  IsRepresentedBy u (fun x => ∑' j : ℕ, f (J + j) x)

end YangMillsGlobal

end
