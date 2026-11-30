/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Analysis.TestDual
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.LocalTheory.SchauderInterfaces

import Mathlib.Tactic.NormNum
import YangMillsGlobal.LocalTheory.SchauderKernelRows
import YangMillsGlobal.LocalTheory.WeightedSchauder

/-!
# Provider for the frozen anchor `covariant_schauder_two_v1`

Exports `YangMillsGlobal.Proofs.Section7.covariant_schauder_two`.
The frozen declaration uses this provider at its approved type.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs.Section7

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- TeX L8385–8386. Apply the temporal forcing bounds to both kernel forms. -/
theorem covariant_schauder_two (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ α β : ℝ, -2 < β → β ≤ 0 →
      ∀ r : ℝ≥0∞, 1 ≤ r → ∀ χ ∈ dyadicCutoffClass, ∃ C : ℝ,
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {j : ℕ}
          {φ : ℝ → Torus2 → NoiseSpace 𝔤 V},
          0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
          lowDyadicScale T ≤ (2 : ℝ) ^ j →
          (∀ q, IsCovHeatKernelCurv S S.bracket T B q →
            ((0 : ℝ) < 2 + β →
              Integrable (Function.uncurry φ) ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) →
              ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-α)) *
                  nlBlockNorm (yAct S) B (yKernel q p) χ T α 0 ((2 : ℝ) ^ j) φ ≤
                ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
                  ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-β + 2 / r.toReal)) *
                  timeRegLrENorm T (β / 2) r φ) ∧
            ((1 : ℝ) < 2 + β →
              (∀ t ∈ Ioc (0 : ℝ) T, ContDiff ℝ 1 (fun ξ : Fin 2 → ℝ => φ t (torusProj ξ))) →
              Integrable (Function.uncurry φ) ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) →
              ∀ i : Fin 2,
                Integrable (fun z : ℝ × Torus2 => covD (yAct S) (B z.1) i (φ z.1) z.2)
                  ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) →
                ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-α - 1)) *
                    nlBlockNorm (yAct S) B (yKernel q p) χ T α 0 ((2 : ℝ) ^ j)
                      (fun t => covD (yAct S) (B t) i (φ t)) ≤
                  ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
                    ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-β + 2 / r.toReal)) *
                    timeRegLrENorm T (β / 2) r φ)) ∧
          (∀ p', IsCovHeatKernel (oneFormAct S.bracket) T B p' →
            ((0 : ℝ) < 2 + β →
              Integrable (Function.uncurry φ) ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) →
              ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-α)) *
                  nlBlockNorm (yAct S) B (yKernel p' p) χ T α 0 ((2 : ℝ) ^ j) φ ≤
                ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
                  ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-β + 2 / r.toReal)) *
                  timeRegLrENorm T (β / 2) r φ) ∧
            ((1 : ℝ) < 2 + β →
              (∀ t ∈ Ioc (0 : ℝ) T, ContDiff ℝ 1 (fun ξ : Fin 2 → ℝ => φ t (torusProj ξ))) →
              Integrable (Function.uncurry φ) ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) →
              ∀ i : Fin 2,
                Integrable (fun z : ℝ × Torus2 => covD (yAct S) (B z.1) i (φ z.1) z.2)
                  ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) →
                ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-α - 1)) *
                    nlBlockNorm (yAct S) B (yKernel p' p) χ T α 0 ((2 : ℝ) ^ j)
                      (fun t => covD (yAct S) (B t) i (φ t)) ≤
                  ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
                    ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-β + 2 / r.toReal)) *
                    timeRegLrENorm T (β / 2) r φ)) := by
  filter_upwards [schauderBothKernels_localizedRows S 0 (by decide),
    schauderBothKernels_localizedRows S 1 (by decide)] with C₀ h₀ h₁
  filter_upwards [h₀.2, h₁.2] with ϰ hrows₀ hrows₁
  intro α β hβ hβ' r hr χ hχ
  obtain ⟨D₀, c₀, hD₀, hc₀, hK₀⟩ := hrows₀ χ hχ
  obtain ⟨D₁, c₁, hD₁, hc₁, hK₁⟩ := hrows₁ χ hχ
  obtain ⟨C, _, hBound⟩ := schauderTemporalBound_of_localizedRows S hχ α hβ hβ'
    hr hD₀ hc₀ hD₁ hc₁
  refine ⟨C, ?_⟩
  intro T A₀ B p j φ hT hT' hB hp hj
  have hΛ := one_le_lossFactor S h₀.1 ϰ T B
  have hN : 0 < (2 : ℝ) ^ j := pow_pos (by norm_num) _
  obtain ⟨hq₀, hp₀⟩ := hK₀ hT hT' hB hp hj
  obtain ⟨hq₁, hp₁⟩ := hK₁ hT hT' hB hp hj
  constructor
  · intro q hq
    have h := hBound hT hN hB.2.1 hΛ (hq₀ q hq).1 (hq₀ q hq).2 (fun _ => (hq₁ q hq).2) φ
    simp only [schauderScaledBlockNorm, schauderTemporalScale, sub_zero] at h
    exact h
  · intro p' hp'
    have h := hBound hT hN hB.2.1 hΛ (hp₀ p' hp').1 (hp₀ p' hp').2
      (fun _ => (hp₁ p' hp').2) φ
    simp only [schauderScaledBlockNorm, schauderTemporalScale, sub_zero] at h
    exact h

end YangMillsGlobal.Proofs.Section7

end
