/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `mixed_spatial_kernel_gaussians_posSource_v1`.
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
import YangMillsGlobal.Proofs.Heat.MixedSpatialKernelGaussians

/-!
# MixedSpatialKernelGaussians

TeX L4714–4720 and L4734–4743, strictly positive-source clauses of
`prop:qB-mixed-derivatives-ptwise-bounds`. The source and terminal factors
use their own intervals and orders. The scalar bound has no Gronwall factor.
Source letters carry the negative of the printed dagger (A-020); norms are unchanged.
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

theorem mixed_spatial_kernel_gaussians_posSource
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ m k : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∀ {T s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
        IsYMFlowOn S (Ioc 0 T) B → 0 < s → s < t → t ≤ T → t - s ≤ 1 →
        ∀ (y x : Torus2) (u w : List (Fin 2)), u.length = m → w.length = k →
          let F := fun r => curvature S (B r)
          let a := 1 + curvNorm S B F 0 t m ^ m
          let b := 1 + curvNorm S B F s t k ^ k
          let g := ENNReal.ofReal ((min s (t - s)) ^ (-(m : ℝ) / 2) *
            (t - s) ^ (-((k : ℝ) + 2) / 2) *
            Real.exp (-c * (dist x y) ^ 2 / (t - s)))
          (∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
            ENNReal.ofReal ‖spaceTimeDerivativeWord
              (((ContinuousLinearMap.coeLM ℝ).comp
                (ContinuousLinearMap.compL ℝ E E E).flip.toLinearMap).comp
                ((LinearMap.toContinuousLinearMap).toLinearMap.comp
                  (act.comp (-LinearMap.id)))) B T
              (fun s' y' => spaceTimeDerivativeWord
                (((ContinuousLinearMap.coeLM ℝ).comp
                  (ContinuousLinearMap.compL ℝ E E E).toLinearMap).comp
                  ((LinearMap.toContinuousLinearMap).toLinearMap.comp act)) B T
                (p s' y') (w.map some) t x)
              (u.map some) s y‖ ≤
                ENNReal.ofReal C * a * b * g) ∧
          (∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
            IsCovHeatKernelCurv S act T B q →
            ENNReal.ofReal ‖spaceTimeDerivativeWord
              (((ContinuousLinearMap.coeLM ℝ).comp
                (ContinuousLinearMap.compL ℝ (OneFormVal E) (OneFormVal E)
                  (OneFormVal E)).flip.toLinearMap).comp
                ((LinearMap.toContinuousLinearMap).toLinearMap.comp
                  ((oneFormAct act).comp (-LinearMap.id)))) B T
              (fun s' y' => spaceTimeDerivativeWord
                (((ContinuousLinearMap.coeLM ℝ).comp
                  (ContinuousLinearMap.compL ℝ (OneFormVal E) (OneFormVal E)
                    (OneFormVal E)).toLinearMap).comp
                  ((LinearMap.toContinuousLinearMap).toLinearMap.comp (oneFormAct act))) B T
                (q s' y') (w.map some) t x)
              (u.map some) s y‖ ≤
                ENNReal.ofReal C * gronwallFactor C₀ F s t * a * b * g) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Heat.mixed_spatial_kernel_gaussians_posSource S act hLie hSkew
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
