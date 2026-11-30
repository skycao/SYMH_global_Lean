/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `scalar_kernel_terminal_gaussian_posSource_v1`.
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
import YangMillsGlobal.Proofs.Heat.ScalarKernelTerminalGaussian

/-!
# ScalarKernelTerminalGaussian

TeX L4333–4346, `eq:higher-order-pB-ptwise-bd`, positive-source clause.
The Gaussian rate is independent of the order. The curvature norm has order `k - 1`.
Terminal letters act by left composition (A-020).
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

theorem scalar_kernel_terminal_gaussian_posSource
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 0 < k →
      ∃ C : ℝ, 0 < C ∧ ∀ {T s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
        IsYMFlowOn S (Ioc 0 T) B →
        ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
        0 < s → s < t → t ≤ T → t - s ≤ 1 →
        ∀ (y x : Torus2) (w : List (Fin 2)), w.length = k →
          let F := fun r => curvature S (B r)
          ENNReal.ofReal ‖spaceTimeDerivativeWord
              (((ContinuousLinearMap.coeLM ℝ).comp
                (ContinuousLinearMap.compL ℝ E E E).toLinearMap).comp
                ((LinearMap.toContinuousLinearMap).toLinearMap.comp act)) B T
              (p s y) (w.map some) t x‖ ≤
            ENNReal.ofReal C * (1 + curvNorm S B F s t (k - 1) ^ k) *
              ENNReal.ofReal ((t - s) ^ (-((k : ℝ) + 2) / 2) *
                Real.exp (-c * (dist x y) ^ 2 / (t - s))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Heat.scalar_kernel_terminal_gaussian_posSource S act hLie hSkew
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
