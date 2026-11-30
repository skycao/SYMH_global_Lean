/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- Frozen definition anchor `HasIterationWitness_v1`.
-- See frozen-anchors.json. Do not edit.

public import YangMillsGlobal.Frozen.Section11.Prepared
public import YangMillsGlobal.Frozen.Section11.Split
public import YangMillsGlobal.Frozen.Section5.RoughAdmissibleWitness
public import YangMillsGlobal.Frozen.Section5.RoughSameGaugeHeatBounds
public import YangMillsGlobal.Frozen.Params.KappaOf

/-! # HasIterationWitness -/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (#100; packet vocabulary). Keep the rough comparison witness produced in H7 for the
same preparation. -/
@[expose] def HasIterationWitness (S : YMHSetting n 𝔤 V) (C₀ ϰ a Krough T : ℝ)
    (z : Split 𝔤 V) (d : Prepared S) : Prop :=
  ∃ U L, RoughAdmissibleWitness S (kappaOf ϰ) C₀ T (T ^ (-2 * a)) Krough
      d.Bplus z.Aminus d.B U L d.g (d.g 0) ∧
    RoughSameGaugeHeatBounds S (kappaOf ϰ) C₀ T (T ^ (-2 * a)) Krough
      d.Bplus d.B d.g (d.g 0)

end YangMillsGlobal

end
