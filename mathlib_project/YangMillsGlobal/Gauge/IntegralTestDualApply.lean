/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Section11.IntegralTestDual

/-! # Application of the integral test functional -/

public section

open MeasureTheory

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integralTestDual_apply (f : Torus2 → E) (hf : Integrable f) (φ : testFunctions) :
    integralTestDual f hf φ = ∫ x, (φ : Torus2 → ℝ) x • f x := rfl

end YangMillsGlobal

end
