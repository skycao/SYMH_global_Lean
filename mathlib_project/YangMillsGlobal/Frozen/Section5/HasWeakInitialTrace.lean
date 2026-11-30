/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `HasWeakInitialTrace_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy

/-! # Weak right limits at the initial time -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Weak right trace at time zero, tested against test functions, for the total Higgs field,
whose initial datum may be rough (L6711, L6742). -/
def HasWeakInitialTrace (T : ℝ) (u : ℝ → Torus2 → E) (u₀ : TestDual E) : Prop :=
  ∀ φ : testFunctions,
    Tendsto (fun t => ∫ x, (φ : Torus2 → ℝ) x • u t x)
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 (u₀ φ))

end YangMillsGlobal

end
