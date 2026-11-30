/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `curvature_norm_factorial_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.CurvNorm.GronwallFactor
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.SpaceTimeDerivativeWord
public import YangMillsGlobal.Frozen.Section9.TorusHeatKernel
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
import YangMillsGlobal.Proofs.Heat.CurvatureNormFactorial

/-!
# CurvatureNormFactorial

TeX L4447–4452, `cor:curvature-higher-regularity-estimates`.
The constant is uniform in the positive horizon and the flow, smooth on `(0, T]`.
Approval in `formalization/RULINGS.md#A-031`; interpretation `#R-045`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem curvature_norm_factorial (S : YMHSetting n 𝔤 V) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      0 < T → T ≤ 1 → IsYMFlowOn S (Ioc 0 T) B →
      let F := fun r => curvature S (B r)
      let F₀ := curvNorm S B F 0 T 0
      curvNorm S B F 0 T k ≤ ENNReal.ofReal C * (F₀ + F₀ ^ (k + 1).factorial) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Heat.curvature_norm_factorial S k
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
