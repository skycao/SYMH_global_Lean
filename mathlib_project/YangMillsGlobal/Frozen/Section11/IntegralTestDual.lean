/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- Frozen definition anchor `integralTestDual_v1`.
-- See frozen-anchors.json. Do not edit.

public import YangMillsGlobal.Frozen.Analysis.TestDual
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import YangMillsGlobal.Gauge.TestFunctionIntegrability

/-! # integralTestDual -/

public section

open MeasureTheory

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integration against an integrable function, as an element of the frozen `TestDual E`. -/
@[expose] noncomputable def integralTestDual (f : Torus2 → E) (hf : Integrable f) :
    TestDual E where
  toFun φ := ∫ x, (φ : Torus2 → ℝ) x • f x
  map_add' φ ψ := by
    simp only [Submodule.coe_add, Pi.add_apply, add_smul]
    exact integral_add (integrable_testFunction_smul φ hf) (integrable_testFunction_smul ψ hf)
  map_smul' c φ := by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
    exact integral_smul c _

end YangMillsGlobal

end
