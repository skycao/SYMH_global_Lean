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
import YangMillsGlobal.LocalTheory.WeightedSchauderAssembly

/-!
# Provider for the frozen anchor `covariant_schauder_one_v1`

Exports `YangMillsGlobal.Proofs.Section7.covariant_schauder_one`.
The frozen declaration uses this provider at its approved type.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs.Section7

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- TeX L8383–8384. Apply the endpoint forcing bounds to both kernel forms. -/
theorem covariant_schauder_one (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ α : ℝ, ∀ χ ∈ dyadicCutoffClass, ∃ C : ℝ,
      ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
        {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {j : ℕ}
        {φ : ℝ → Torus2 → NoiseSpace 𝔤 V},
        0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        lowDyadicScale T ≤ (2 : ℝ) ^ j →
        (∀ q, IsCovHeatKernelCurv S S.bracket T B q →
          (ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-α)) *
              nlBlockNorm (yAct S) B (yKernel q p) χ T α 0 ((2 : ℝ) ^ j) φ ≤
            ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
              eLpNorm (Function.uncurry φ) ⊤ ((volume.restrict (Ioc (0 : ℝ) T)).prod volume)) ∧
          ((∀ t ∈ Ioc (0 : ℝ) T, ContDiff ℝ 1 (fun ξ : Fin 2 → ℝ => φ t (torusProj ξ))) →
            ∀ i : Fin 2,
              Integrable (fun z : ℝ × Torus2 => covD (yAct S) (B z.1) i (φ z.1) z.2)
                ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) →
              ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-α - 1)) *
                  nlBlockNorm (yAct S) B (yKernel q p) χ T α 0 ((2 : ℝ) ^ j)
                    (fun t => covD (yAct S) (B t) i (φ t)) ≤
                ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
                  eLpNorm (Function.uncurry φ) ⊤
                    ((volume.restrict (Ioc (0 : ℝ) T)).prod volume))) ∧
        (∀ p', IsCovHeatKernel (oneFormAct S.bracket) T B p' →
          (ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-α)) *
              nlBlockNorm (yAct S) B (yKernel p' p) χ T α 0 ((2 : ℝ) ^ j) φ ≤
            ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
              eLpNorm (Function.uncurry φ) ⊤ ((volume.restrict (Ioc (0 : ℝ) T)).prod volume)) ∧
          ((∀ t ∈ Ioc (0 : ℝ) T, ContDiff ℝ 1 (fun ξ : Fin 2 → ℝ => φ t (torusProj ξ))) →
            ∀ i : Fin 2,
              Integrable (fun z : ℝ × Torus2 => covD (yAct S) (B z.1) i (φ z.1) z.2)
                ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) →
              ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-α - 1)) *
                  nlBlockNorm (yAct S) B (yKernel p' p) χ T α 0 ((2 : ℝ) ^ j)
                    (fun t => covD (yAct S) (B t) i (φ t)) ≤
                ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
                  eLpNorm (Function.uncurry φ) ⊤
                    ((volume.restrict (Ioc (0 : ℝ) T)).prod volume))) := by
  filter_upwards [schauderBothKernels_endpoint S] with C₀ hC₀
  filter_upwards [hC₀.2] with ϰ hϰ
  intro α χ hχ
  obtain ⟨C, _, hEndpoint⟩ := hϰ α χ hχ
  refine ⟨C, ?_⟩
  intro T A₀ B p j φ hT hT' hB hp hj
  obtain ⟨hq, hp'⟩ := hEndpoint hT hT' hB hp hj
  constructor
  · intro q hqK
    have h := hq q hqK φ
    simp only [schauderScaledBlockNorm, sub_zero] at h
    exact h
  · intro p' hpK
    have h := hp' p' hpK φ
    simp only [schauderScaledBlockNorm, sub_zero] at h
    exact h

end YangMillsGlobal.Proofs.Section7

end
