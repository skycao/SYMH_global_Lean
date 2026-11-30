/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- Frozen definition anchor `ModWindowData_v1`.
-- See frozen-anchors.json. Do not edit.

public import YangMillsGlobal.Frozen.Section11.ModWindowQ
public import YangMillsGlobal.Frozen.Section11.ModWindowP
public import YangMillsGlobal.Frozen.Section11.ModWindowNoise
public import YangMillsGlobal.Frozen.Section11.IsLinearLimit
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagationCurv
public import YangMillsGlobal.Frozen.Params.KappaOf
public import Mathlib.Topology.ContinuousMap.Algebra

/-! # ModWindowData -/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V}

variable (S) in
/-- Internal (#98; TeX L14169–14258). The planned linear paths, the post-midpoint linear field and
the propagated first half. -/
@[expose] def ModWindowData (ϰ T h : ℝ) (χ ρ : ℝ → ℝ) (d : Prepared S)
    (w : ℝ → TestDual (NoiseSpace 𝔤 V)) (U : ℝ → TestDual (OneFormVal 𝔤)) (Z : ℝ → TestDual V)
    (Uhalf : ℝ → TestDual (OneFormVal 𝔤)) (v : C(Torus2, OneFormVal 𝔤)) : Prop :=
  IsLinearLimit ϰ T χ ρ d.q d.p w U Z ∧
  (h = 0 → v = 0) ∧
  (0 < h → (∃ Zhalf, IsLinearLimit ϰ (T - h) χ ρ (modWindowQ d h) (modWindowP d h)
      (modWindowNoise w h) Uhalf Zhalf) ∧
    ∃ f, IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) (T - h)
      (fun s => d.B (h + s)) (U h) f ∧ f (T - h) = ⇑v)

end YangMillsGlobal

end
