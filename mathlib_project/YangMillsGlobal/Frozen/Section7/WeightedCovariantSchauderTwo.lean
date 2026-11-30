/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `weighted_covariant_schauder_two_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Analysis.TestDual
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.TorusProj
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.YAct
public import YangMillsGlobal.Frozen.Local.YKernel
public import YangMillsGlobal.Frozen.Local.NlBlockNorm
public import YangMillsGlobal.Frozen.Local.TimeRegLrENorm
import YangMillsGlobal.Proofs.Section7.WeightedCovariantSchauderTwo

/-!
# WeightedCovariantSchauderTwo

Statement of `local:eq-weighted-covariant-Schauder-2` in `Yang-Mills_Global.tex` L8627-8630.
Both Duhamel forms follow L8402–8404 and the approval in `formalization/RULINGS.md#A-021`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

namespace Section7Draft

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem weighted_covariant_schauder_two (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ α β η ν : ℝ, -2 < β → β ≤ 0 → -2 < η → η ≤ 0 →
      -2 < ν → ν ≤ 0 → ∀ r : ℝ≥0∞, 1 ≤ r → ∀ χ ∈ dyadicCutoffClass, ∃ C : ℝ,
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {j : ℕ}
          {φ : ℝ → Torus2 → NoiseSpace 𝔤 V},
          0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
          lowDyadicScale T ≤ (2 : ℝ) ^ j →
          (∀ q, IsCovHeatKernelCurv S S.bracket T B q →
            ((0 : ℝ) < 2 + β + η →
              Integrable (Function.uncurry φ) ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) →
              ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-α)) *
                  nlBlockNorm (yAct S) B (yKernel q p) χ T α ν ((2 : ℝ) ^ j) φ ≤
                ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
                  ENNReal.ofReal (max (((2 : ℝ) ^ j) ^ (ν - η)) (lowDyadicScale T ^ (ν - η))) *
                  ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-β + 2 / r.toReal)) *
                  timeRegLrENorm T (β / 2) r (fun t x => t ^ (-η / 2) • φ t x)) ∧
            ((1 : ℝ) < 2 + β + η →
              (∀ t ∈ Ioc (0 : ℝ) T, ContDiff ℝ 1 (fun ξ : Fin 2 → ℝ => φ t (torusProj ξ))) →
              Integrable (Function.uncurry φ) ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) →
              ∀ i : Fin 2,
                Integrable (fun z : ℝ × Torus2 => covD (yAct S) (B z.1) i (φ z.1) z.2)
                  ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) →
                ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-α - 1)) *
                    nlBlockNorm (yAct S) B (yKernel q p) χ T α ν ((2 : ℝ) ^ j)
                      (fun t => covD (yAct S) (B t) i (φ t)) ≤
                  ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
                    ENNReal.ofReal (max (((2 : ℝ) ^ j) ^ (ν - η)) (lowDyadicScale T ^ (ν - η))) *
                    ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-β + 2 / r.toReal)) *
                    timeRegLrENorm T (β / 2) r (fun t x => t ^ (-η / 2) • φ t x))) ∧
          (∀ p', IsCovHeatKernel (oneFormAct S.bracket) T B p' →
            ((0 : ℝ) < 2 + β + η →
              Integrable (Function.uncurry φ) ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) →
              ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-α)) *
                  nlBlockNorm (yAct S) B (yKernel p' p) χ T α ν ((2 : ℝ) ^ j) φ ≤
                ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
                  ENNReal.ofReal (max (((2 : ℝ) ^ j) ^ (ν - η)) (lowDyadicScale T ^ (ν - η))) *
                  ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-β + 2 / r.toReal)) *
                  timeRegLrENorm T (β / 2) r (fun t x => t ^ (-η / 2) • φ t x)) ∧
            ((1 : ℝ) < 2 + β + η →
              (∀ t ∈ Ioc (0 : ℝ) T, ContDiff ℝ 1 (fun ξ : Fin 2 → ℝ => φ t (torusProj ξ))) →
              Integrable (Function.uncurry φ) ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) →
              ∀ i : Fin 2,
                Integrable (fun z : ℝ × Torus2 => covD (yAct S) (B z.1) i (φ z.1) z.2)
                  ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) →
                ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-α - 1)) *
                    nlBlockNorm (yAct S) B (yKernel p' p) χ T α ν ((2 : ℝ) ^ j)
                      (fun t => covD (yAct S) (B t) i (φ t)) ≤
                  ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
                    ENNReal.ofReal (max (((2 : ℝ) ^ j) ^ (ν - η)) (lowDyadicScale T ^ (ν - η))) *
                    ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-β + 2 / r.toReal)) *
                    timeRegLrENorm T (β / 2) r (fun t x => t ^ (-η / 2) • φ t x))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Section7.weighted_covariant_schauder_two S
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Section7Draft

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
