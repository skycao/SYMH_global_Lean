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
public import YangMillsGlobal.Frozen.Local.IsYEquivariant
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.LocalTheory.SchauderInterfaces

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import YangMillsGlobal.LocalTheory.WeightedSchauderAssembly

/-!
# Provider for the frozen anchor `covariant_schauder_three_v1`

Exports `YangMillsGlobal.Proofs.Section7.covariant_schauder_three`.
The frozen declaration uses this provider at its approved type.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs.Section7

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- TeX L8388–8390 and L8519–8525. Apply the zero-input-order endpoint bound
to the bilinear forcing. A zero factor gives an almost everywhere zero product. -/
theorem schauderBilinearDirect_of_endpoint (S : YMHSetting n 𝔤 V) (Q : SchauderBilinear 𝔤 V)
    {C : ℝ} (hC : 0 < C) :
    ∃ D : ℝ, ∀ {T α N : ℝ} {χ : ℝ → ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
      {K : OperatorKernel (NoiseSpace 𝔤 V)} {Λ : ℝ≥0∞},
      endpointBounds (yAct S) B K χ T α N Λ C →
      ∀ (φ ψ : ℝ → Torus2 → NoiseSpace 𝔤 V) (i : Fin 2),
        schauderScaledBlockNorm (yAct S) B K χ T α N 0 (schauderProductInput S Q B i φ ψ) ≤
          ENNReal.ofReal D * Λ * schauderJointSup T φ *
            schauderJointSup T (schauderSpatialInput (yAct S) B i ψ) := by
  let q := Q.toContinuousBilinearMap
  obtain ⟨M, hM, hBound⟩ := q.isBoundedBilinearMap.bound
  refine ⟨C * M, ?_⟩
  intro T α N χ B K Λ hEndpoint φ ψ i
  let dψ := schauderSpatialInput (yAct S) B i ψ
  have hProduct : schauderJointSup T (schauderProductInput S Q B i φ ψ) ≤
      ENNReal.ofReal M * schauderJointSup T φ * schauderJointSup T dψ := by
    refine eLpNorm_le_eLpNorm_top_mul_eLpNorm_of_enorm_of_pos (μ := schauderCylinder T)
      ⊤ (fun u v => Q u v) (ENNReal.ofReal M) (f := Function.uncurry φ)
      (g := Function.uncurry dψ) ?_ ?_ ENNReal.zero_lt_top
    · intro hf hg
      simpa only [q, LinearMap.toContinuousBilinearMap_apply] using
        q.continuous₂.comp_aestronglyMeasurable₂ hf hg
    · refine Filter.Eventually.of_forall fun z => ?_
      dsimp only [Function.uncurry]
      rw [← ofReal_norm (Q (φ z.1 z.2) (dψ z.1 z.2)), ← ofReal_norm (φ z.1 z.2),
        ← ofReal_norm (dψ z.1 z.2), ← ENNReal.ofReal_mul hM.le,
        ← ENNReal.ofReal_mul (mul_nonneg hM.le (norm_nonneg _))]
      exact ENNReal.ofReal_le_ofReal (hBound (φ z.1 z.2) (dψ z.1 z.2))
  calc
    _ ≤ ENNReal.ofReal C * Λ * schauderJointSup T (schauderProductInput S Q B i φ ψ) :=
      (hEndpoint _).1
    _ ≤ ENNReal.ofReal C * Λ * (ENNReal.ofReal M * schauderJointSup T φ * schauderJointSup T dψ) :=
      mul_le_mul_right hProduct _
    _ = _ := by rw [ENNReal.ofReal_mul hC.le]; ac_rfl

/-- TeX L8388–8390. Bound the bilinear forcing directly for both kernel forms. -/
theorem covariant_schauder_three (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ α : ℝ,
      ∀ Q : NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V, IsYEquivariant S Q →
      ∀ χ ∈ dyadicCutoffClass, ∃ C : ℝ,
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {j : ℕ}
          {φ ψ : ℝ → Torus2 → NoiseSpace 𝔤 V},
          0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
          lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ i : Fin 2,
          (∀ q, IsCovHeatKernelCurv S S.bracket T B q →
            ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-α)) *
                nlBlockNorm (yAct S) B (yKernel q p) χ T α 0 ((2 : ℝ) ^ j)
                  (fun t y => Q (φ t y) (covD (yAct S) (B t) i (ψ t) y)) ≤
              ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
                eLpNorm (Function.uncurry φ) ⊤ ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) *
                eLpNorm (fun z : ℝ × Torus2 => covD (yAct S) (B z.1) i (ψ z.1) z.2) ⊤
                  ((volume.restrict (Ioc (0 : ℝ) T)).prod volume)) ∧
          (∀ p', IsCovHeatKernel (oneFormAct S.bracket) T B p' →
            ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-α)) *
                nlBlockNorm (yAct S) B (yKernel p' p) χ T α 0 ((2 : ℝ) ^ j)
                  (fun t y => Q (φ t y) (covD (yAct S) (B t) i (ψ t) y)) ≤
              ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
                eLpNorm (Function.uncurry φ) ⊤ ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) *
                eLpNorm (fun z : ℝ × Torus2 => covD (yAct S) (B z.1) i (ψ z.1) z.2) ⊤
                  ((volume.restrict (Ioc (0 : ℝ) T)).prod volume)) := by
  filter_upwards [schauderBothKernels_endpoint S] with C₀ hC₀
  filter_upwards [hC₀.2] with ϰ hϰ
  intro α Q _ χ hχ
  obtain ⟨C, hC, hEndpoint⟩ := hϰ α χ hχ
  obtain ⟨D, hProduct⟩ := schauderBilinearDirect_of_endpoint S Q hC
  refine ⟨D, ?_⟩
  intro T A₀ B p j φ ψ hT hT' hB hp hj i
  obtain ⟨hq, hp'⟩ := hEndpoint hT hT' hB hp hj
  constructor
  · intro q hqK
    have h := hProduct (hq q hqK) φ ψ i
    simp only [schauderScaledBlockNorm, sub_zero] at h
    exact h
  · intro p' hpK
    have h := hProduct (hp' p' hpK) φ ψ i
    simp only [schauderScaledBlockNorm, sub_zero] at h
    exact h

end YangMillsGlobal.Proofs.Section7

end
