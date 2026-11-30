/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `qB_mixed_all_derivatives_with_s_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.Setting.Curvature
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.CurvNorm.GronwallFactor
public import YangMillsGlobal.Frozen.Renorm.RhoEps
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicKernel
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Local.YAct
public import YangMillsGlobal.Frozen.Local.YKernel
public import YangMillsGlobal.Frozen.Local.ParabolicOrder
public import YangMillsGlobal.Frozen.Local.SpaceTimeDerivativeWord
import YangMillsGlobal.Proofs.Section7.QBMixedAllDerivativesWithS

/-!
# QBMixedAllDerivativesWithS

Statement of `eq:qB-mixed-with-s` in `Yang-Mills_Global.tex` L8451-8458.
Approval in `formalization/RULINGS.md#A-020`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

namespace Section7Draft

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem qB_mixed_all_derivatives_with_s (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∃ c : ℝ, 0 < c ∧ ∀ k m : ℕ, ∀ χ ∈ dyadicCutoffClass,
      ∀ ρ₀ ∈ mollifierClass, ∃ C : ℝ,
        ∀ {T s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {j : ℕ},
          0 < T → T ≤ 1 / 128 → IsYMFlowOn S (Ioc 0 T) B →
          IsCovHeatKernelCurv S S.bracket T B q →
          IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
          lowDyadicScale T ≤ (2 : ℝ) ^ j →
          0 < s → s < t → t ≤ T →
          (64 : ℝ)⁻¹ * (((2 : ℝ) ^ j) ^ 2)⁻¹ ≤ t - s → t - s ≤ 64 * (((2 : ℝ) ^ j) ^ 2)⁻¹ →
          ∀ (w : List (Option (Fin 2))) (v : List (Fin 2)), parabolicOrder w = k →
            v.length = m → ∀ y x : Torus2,
            (‖spaceTimeDerivativeWord
                (((ContinuousLinearMap.coeLM ℝ).comp
                  (ContinuousLinearMap.compL ℝ (NoiseSpace 𝔤 V) (NoiseSpace 𝔤 V)
                    (NoiseSpace 𝔤 V)).flip.toLinearMap).comp
                  ((LinearMap.toContinuousLinearMap).toLinearMap.comp
                    ((yAct S).comp (-LinearMap.id)))) B T
                (fun s' y' => spaceTimeDerivativeWord
                  (((ContinuousLinearMap.coeLM ℝ).comp
                    (ContinuousLinearMap.compL ℝ (NoiseSpace 𝔤 V) (NoiseSpace 𝔤 V)
                      (NoiseSpace 𝔤 V)).toLinearMap).comp
                    ((LinearMap.toContinuousLinearMap).toLinearMap.comp (yAct S))) B T
                  (yKernel q p s' y') w t x)
                (none :: v.map some) s y‖ₑ ≤
              ENNReal.ofReal C * gronwallFactor C₀ (fun r => curvature S (B r)) 0 T *
                (1 + curvNorm S B (fun r => curvature S (B r)) 0 T (max k (m + 2))) ^
                  (k + m + 4) *
                ENNReal.ofReal ((min s (((2 : ℝ) ^ j) ^ 2)⁻¹) ^ (-((m : ℝ) + 2) / 2) *
                  ((2 : ℝ) ^ j) ^ (k + 2) *
                  Real.exp (-(c * ((2 : ℝ) ^ j) ^ 2 * dist x y ^ 2)))) ∧
            (‖spaceTimeDerivativeWord
                (((ContinuousLinearMap.coeLM ℝ).comp
                  (ContinuousLinearMap.compL ℝ (NoiseSpace 𝔤 V) (NoiseSpace 𝔤 V)
                    (NoiseSpace 𝔤 V)).flip.toLinearMap).comp
                  ((LinearMap.toContinuousLinearMap).toLinearMap.comp
                    ((yAct S).comp (-LinearMap.id)))) B T
                (fun s' y' => spaceTimeDerivativeWord
                  (((ContinuousLinearMap.coeLM ℝ).comp
                    (ContinuousLinearMap.compL ℝ (NoiseSpace 𝔤 V) (NoiseSpace 𝔤 V)
                      (NoiseSpace 𝔤 V)).toLinearMap).comp
                    ((LinearMap.toContinuousLinearMap).toLinearMap.comp (yAct S))) B T
                  (fun t' x' => dyadicKernel (yKernel q p) χ ((2 : ℝ) ^ j) t' x' s' y') w t x)
                (none :: v.map some) s y‖ₑ ≤
              ENNReal.ofReal C * gronwallFactor C₀ (fun r => curvature S (B r)) 0 T *
                (1 + curvNorm S B (fun r => curvature S (B r)) 0 T (max k (m + 2))) ^
                  (k + m + 4) *
                ENNReal.ofReal ((min s (((2 : ℝ) ^ j) ^ 2)⁻¹) ^ (-((m : ℝ) + 2) / 2) *
                  ((2 : ℝ) ^ j) ^ (k + 2) *
                  Real.exp (-(c * ((2 : ℝ) ^ j) ^ 2 * dist x y ^ 2)))) ∧
            ∀ ρ ∈ mollifierClass, (k ≤ 10 ∧ m ≤ 10 ∨ ρ = ρ₀) → ∀ i : ℕ,
            ‖spaceTimeDerivativeWord
                (((ContinuousLinearMap.coeLM ℝ).comp
                  (ContinuousLinearMap.compL ℝ (NoiseSpace 𝔤 V) (NoiseSpace 𝔤 V)
                    (NoiseSpace 𝔤 V)).flip.toLinearMap).comp
                  ((LinearMap.toContinuousLinearMap).toLinearMap.comp
                    ((yAct S).comp (-LinearMap.id)))) B T
                (fun s' y' => spaceTimeDerivativeWord
                  (((ContinuousLinearMap.coeLM ℝ).comp
                    (ContinuousLinearMap.compL ℝ (NoiseSpace 𝔤 V) (NoiseSpace 𝔤 V)
                      (NoiseSpace 𝔤 V)).toLinearMap).comp
                    ((LinearMap.toContinuousLinearMap).toLinearMap.comp (yAct S))) B T
                  (fun t' x' => rhoEps ρ ((2 : ℝ) ^ i)⁻¹ (t' - s') •
                    dyadicKernel (yKernel q p) χ ((2 : ℝ) ^ j) t' x' s' y') w t x)
                (none :: v.map some) s y‖ₑ ≤
              ENNReal.ofReal C * gronwallFactor C₀ (fun r => curvature S (B r)) 0 T *
                (1 + curvNorm S B (fun r => curvature S (B r)) 0 T (max k (m + 2))) ^
                  (k + m + 4) *
                ENNReal.ofReal ((min s (((2 : ℝ) ^ j) ^ 2)⁻¹) ^ (-((m : ℝ) + 2) / 2) *
                  ((2 : ℝ) ^ j) ^ (k + 2) *
                  Real.exp (-(c * ((2 : ℝ) ^ j) ^ 2 * dist x y ^ 2))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Section7.qB_mixed_all_derivatives_with_s S
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Section7Draft

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
