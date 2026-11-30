/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `curved_kernel_difference_gaussian_posSource_v1`.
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
import YangMillsGlobal.Proofs.Heat.CurvedKernelDifferenceGaussian

/-!
# CurvedKernelDifferenceGaussian

TeX L4333–4335, L4350–4351 and L4355–4359, positive-source difference clause of
`prop:qB-ptwise-bds`. The subtraction uses the componentwise curvature-free
kernel on the same one-form fibre.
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

theorem curved_kernel_difference_gaussian_posSource
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∀ {T s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
        IsYMFlowOn S (Ioc 0 T) B →
        ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
          IsCovHeatKernelCurv S act T B q →
        0 < s → s < t → t ≤ T → t - s ≤ 1 →
        ∀ (y x : Torus2) (w : List (Fin 2)), w.length = k →
          let F := fun r => curvature S (B r)
          let M := curvNorm S B F s t k
          let W := ENNReal.ofReal C * gronwallFactor C₀ F s t
          let g := ENNReal.ofReal ((t - s) ^ (-((k : ℝ) + 2) / 2) *
            Real.exp (-c * (dist x y) ^ 2 / (t - s)))
          ∀ {p : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
            IsCovHeatKernel (oneFormAct act) T B p →
            ENNReal.ofReal ‖spaceTimeDerivativeWord
              (((ContinuousLinearMap.coeLM ℝ).comp
                (ContinuousLinearMap.compL ℝ (OneFormVal E) (OneFormVal E)
                  (OneFormVal E)).toLinearMap).comp
                ((LinearMap.toContinuousLinearMap).toLinearMap.comp (oneFormAct act))) B T
              (fun r z => q s y r z - p s y r z) (w.map some) t x‖ ≤
                W * M * (1 + M ^ (k - 1)) * g :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Heat.curved_kernel_difference_gaussian_posSource S act hLie hSkew
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
