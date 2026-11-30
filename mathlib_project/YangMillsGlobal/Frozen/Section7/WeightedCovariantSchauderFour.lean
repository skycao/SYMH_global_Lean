/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `weighted_covariant_schauder_four_v1` (see frozen-anchors.json). Do not edit.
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
public import YangMillsGlobal.Frozen.Local.IsYEquivariant
public import YangMillsGlobal.Frozen.Local.NlBlockNorm
import YangMillsGlobal.Proofs.Section7.WeightedCovariantSchauderFour

/-!
# WeightedCovariantSchauderFour

Statement of `local:eq-weighted-covariant-Schauder-4` in `Yang-Mills_Global.tex` L8637-8641.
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

theorem weighted_covariant_schauder_four (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ α η₁ η₂ η₁' η₂' ν : ℝ, -2 < η₁ → η₁ ≤ 0 →
      -2 < η₂ → η₂ ≤ 0 → -2 < η₁' → η₁' ≤ 0 → -2 < η₂' → η₂' ≤ 0 → -2 < ν → ν ≤ 0 →
      -2 < η₁ + η₂ → -1 < η₁' + η₂' →
      ∀ Q : NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V, IsYEquivariant S Q →
      ∀ χ ∈ dyadicCutoffClass, ∃ C : ℝ,
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {j : ℕ}
          {φ ψ : ℝ → Torus2 → NoiseSpace 𝔤 V},
          0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
          lowDyadicScale T ≤ (2 : ℝ) ^ j →
          (∀ t ∈ Ioc (0 : ℝ) T, ContDiff ℝ 1 (fun ξ : Fin 2 → ℝ => φ t (torusProj ξ))) →
          (∀ t ∈ Ioc (0 : ℝ) T, ContDiff ℝ 1 (fun ξ : Fin 2 → ℝ => ψ t (torusProj ξ))) →
          ∀ i : Fin 2,
          Integrable (fun z : ℝ × Torus2 => Q (φ z.1 z.2) (covD (yAct S) (B z.1) i (ψ z.1) z.2))
            ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) →
          (∀ q, IsCovHeatKernelCurv S S.bracket T B q →
            ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-α)) *
                nlBlockNorm (yAct S) B (yKernel q p) χ T α ν ((2 : ℝ) ^ j)
                  (fun t y => Q (φ t y) (covD (yAct S) (B t) i (ψ t) y)) ≤
              ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
                  ENNReal.ofReal (max (((2 : ℝ) ^ j) ^ (ν - (η₁ + η₂)))
                    (lowDyadicScale T ^ (ν - (η₁ + η₂)))) *
                  eLpNorm (fun z : ℝ × Torus2 =>
                      z.1 ^ (-η₁ / 2) • covD (yAct S) (B z.1) i (φ z.1) z.2) ⊤
                    ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) *
                  eLpNorm (fun z : ℝ × Torus2 => z.1 ^ (-η₂ / 2) • ψ z.1 z.2) ⊤
                    ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) +
                ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
                  ENNReal.ofReal (max (((2 : ℝ) ^ j) ^ (ν - (η₁' + η₂')))
                    (lowDyadicScale T ^ (ν - (η₁' + η₂')))) *
                  ENNReal.ofReal ((2 : ℝ) ^ j) *
                  eLpNorm (fun z : ℝ × Torus2 => z.1 ^ (-η₁' / 2) • φ z.1 z.2) ⊤
                    ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) *
                  eLpNorm (fun z : ℝ × Torus2 => z.1 ^ (-η₂' / 2) • ψ z.1 z.2) ⊤
                    ((volume.restrict (Ioc (0 : ℝ) T)).prod volume)) ∧
          (∀ p', IsCovHeatKernel (oneFormAct S.bracket) T B p' →
            ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-α)) *
                nlBlockNorm (yAct S) B (yKernel p' p) χ T α ν ((2 : ℝ) ^ j)
                  (fun t y => Q (φ t y) (covD (yAct S) (B t) i (ψ t) y)) ≤
              ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
                  ENNReal.ofReal (max (((2 : ℝ) ^ j) ^ (ν - (η₁ + η₂)))
                    (lowDyadicScale T ^ (ν - (η₁ + η₂)))) *
                  eLpNorm (fun z : ℝ × Torus2 =>
                      z.1 ^ (-η₁ / 2) • covD (yAct S) (B z.1) i (φ z.1) z.2) ⊤
                    ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) *
                  eLpNorm (fun z : ℝ × Torus2 => z.1 ^ (-η₂ / 2) • ψ z.1 z.2) ⊤
                    ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) +
                ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
                  ENNReal.ofReal (max (((2 : ℝ) ^ j) ^ (ν - (η₁' + η₂')))
                    (lowDyadicScale T ^ (ν - (η₁' + η₂')))) *
                  ENNReal.ofReal ((2 : ℝ) ^ j) *
                  eLpNorm (fun z : ℝ × Torus2 => z.1 ^ (-η₁' / 2) • φ z.1 z.2) ⊤
                    ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) *
                  eLpNorm (fun z : ℝ × Torus2 => z.1 ^ (-η₂' / 2) • ψ z.1 z.2) ⊤
                    ((volume.restrict (Ioc (0 : ℝ) T)).prod volume)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Section7.weighted_covariant_schauder_four S
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Section7Draft

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
