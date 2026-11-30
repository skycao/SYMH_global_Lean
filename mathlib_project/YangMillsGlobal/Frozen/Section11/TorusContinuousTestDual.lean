/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- Frozen definition anchor `torusContinuousTestDual_v1`.
-- See frozen-anchors.json. Do not edit.

public import YangMillsGlobal.Frozen.Section11.IntegralTestDual
public import Mathlib.Topology.ContinuousMap.Algebra

public import YangMillsGlobal.Gauge.TestFunctionIntegrability
public import YangMillsGlobal.Gauge.IntegralTestDualApply

/-! # torusContinuousTestDual -/

public section

open MeasureTheory

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The frozen test functional of a continuous torus field, using the
unnormalized torus measure. -/
@[expose] noncomputable def torusContinuousTestDual : C(Torus2, E) →ₗ[ℝ] TestDual E where
  toFun f := integralTestDual f (integrable_of_continuous_torus f.continuous)
  map_add' f g := by
    apply LinearMap.ext
    intro φ
    simp only [LinearMap.add_apply, integralTestDual_apply, ContinuousMap.add_apply, smul_add]
    exact integral_add
      (integrable_testFunction_smul φ (integrable_of_continuous_torus f.continuous))
      (integrable_testFunction_smul φ (integrable_of_continuous_torus g.continuous))
  map_smul' r f := by
    apply LinearMap.ext
    intro φ
    simp only [LinearMap.smul_apply, integralTestDual_apply, ContinuousMap.smul_apply,
      RingHom.id_apply, smul_comm ((φ : Torus2 → ℝ) _) r, integral_smul]

end YangMillsGlobal

end
