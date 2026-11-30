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
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.LocalTheory.SolutionNormSeries
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.LocalTheory.WeightedSchauderAssembly

/-!
# Provider for the frozen anchor `covariant_schauder_four_v1`

Exports `YangMillsGlobal.Proofs.Section7.covariant_schauder_four`.
The frozen declaration uses this provider at its approved type.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs.Section7

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- TeX L8392–8394 and L8526–8534. Use yAct_bilin_of_equivariant and covD_bilin_apply.
Bound the complementary product and then apply the two endpoint bounds to
the difference. Use slice continuity when one norm vanishes. -/
theorem schauderBilinearTransfer_of_endpoint (S : YMHSetting n 𝔤 V) (Q : SchauderBilinear 𝔤 V)
    (hQ : IsYEquivariant S Q) {C : ℝ} (hC : 0 < C) :
    ∃ D : ℝ, ∀ {T α N : ℝ} {χ : ℝ → ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
      {K : OperatorKernel (NoiseSpace 𝔤 V)} {Λ : ℝ≥0∞},
      0 < N → 1 ≤ Λ → endpointBounds (yAct S) B K χ T α N Λ C →
      ∀ (φ ψ : ℝ → Torus2 → NoiseSpace 𝔤 V),
        schauderSliceC1 T φ → schauderSliceC1 T ψ → ∀ i : Fin 2,
        Integrable (Function.uncurry (schauderProductInput S Q B i φ ψ)) (schauderCylinder T) →
        schauderScaledBlockNorm (yAct S) B K χ T α N 0 (schauderProductInput S Q B i φ ψ) ≤
          ENNReal.ofReal D * Λ *
            (ENNReal.ofReal N * schauderJointSup T φ +
              schauderJointSup T (schauderSpatialInput (yAct S) B i φ)) *
              schauderJointSup T ψ := by
  let q := Q.toContinuousBilinearMap
  obtain ⟨M, hM, hBound⟩ := q.isBoundedBilinearMap.bound
  refine ⟨C * M, ?_⟩
  intro T α N χ B K Λ hN hΛ hEndpoint φ ψ hφ hψ i hIntegrable
  let dφ := schauderSpatialInput (yAct S) B i φ
  let P := schauderProductInput S Q B i φ ψ
  let A := ENNReal.ofReal N * schauderJointSup T φ + schauderJointSup T dφ
  change schauderScaledBlockNorm (yAct S) B K χ T α N 0 P ≤
    ENNReal.ofReal (C * M) * Λ * A * schauderJointSup T ψ
  have hZero (hP : Function.uncurry P =ᵐ[schauderCylinder T] 0) :
      schauderScaledBlockNorm (yAct S) B K χ T α N 0 P ≤ 0 := by
    have hSup : schauderJointSup T P = 0 := (eLpNorm_eq_zero_iff ENNReal.top_ne_zero).2 hP
    simpa only [hSup, mul_zero] using (hEndpoint P).1
  by_cases hψZero : schauderJointSup T ψ = 0
  · apply (hZero ?_).trans bot_le
    have hψEq := (eLpNorm_eq_zero_iff ENNReal.top_ne_zero).1 hψZero
    filter_upwards [schauderAeZero_spatialInput (yAct S) B hψ hψEq i] with z hz
    change Q (φ z.1 z.2) (schauderSpatialInput (yAct S) B i ψ z.1 z.2) = 0
    change schauderSpatialInput (yAct S) B i ψ z.1 z.2 = 0 at hz
    rw [hz, map_zero]
  by_cases hφZero : schauderJointSup T φ = 0
  · apply (hZero ?_).trans bot_le
    filter_upwards [(eLpNorm_eq_zero_iff ENNReal.top_ne_zero).1 hφZero] with z hz
    change φ z.1 z.2 = 0 at hz
    change Q (φ z.1 z.2) (schauderSpatialInput (yAct S) B i ψ z.1 z.2) = 0
    rw [hz, map_zero, LinearMap.zero_apply]
  by_cases hTop : ENNReal.ofReal (C * M) * Λ * A * schauderJointSup T ψ = ⊤
  · rw [hTop]
    exact le_top
  have hNφ : ENNReal.ofReal N * schauderJointSup T φ ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hN) hφZero
  have hA : A ≠ 0 := fun h => hNφ (add_eq_zero.mp h).1
  have hCoeff : ENNReal.ofReal (C * M) * Λ ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (mul_pos hC hM))
      (ne_of_gt (zero_lt_one.trans_le hΛ))
  have hLeftFinite := ENNReal.lt_top_of_mul_ne_top_left hTop hψZero
  have hAFinite : A ≠ ⊤ := (ENNReal.lt_top_of_mul_ne_top_right hLeftFinite.ne hCoeff).ne
  have hψFinite : schauderJointSup T ψ ≠ ⊤ :=
    (ENNReal.lt_top_of_mul_ne_top_right hTop (mul_ne_zero hCoeff hA)).ne
  have hdφFinite : schauderJointSup T dφ ≠ ⊤ := (ENNReal.add_ne_top.mp hAFinite).2
  have hProduct (f : SchauderCylinderField (NoiseSpace 𝔤 V)) :
      schauderJointSup T (fun t x => Q (f t x) (ψ t x)) ≤
        ENNReal.ofReal M * schauderJointSup T f * schauderJointSup T ψ := by
    refine eLpNorm_le_eLpNorm_top_mul_eLpNorm_of_enorm_of_pos (μ := schauderCylinder T)
      ⊤ (fun u v => Q u v) (ENNReal.ofReal M) (f := Function.uncurry f)
      (g := Function.uncurry ψ) ?_ ?_ ENNReal.zero_lt_top
    · intro hf hg
      simpa only [q, LinearMap.toContinuousBilinearMap_apply] using
        q.continuous₂.comp_aestronglyMeasurable₂ hf hg
    · refine Filter.Eventually.of_forall fun z => ?_
      dsimp only [Function.uncurry]
      rw [← ofReal_norm (Q (f z.1 z.2) (ψ z.1 z.2)), ← ofReal_norm (f z.1 z.2),
        ← ofReal_norm (ψ z.1 z.2), ← ENNReal.ofReal_mul hM.le,
        ← ENNReal.ofReal_mul (mul_nonneg hM.le (norm_nonneg _))]
      exact ENNReal.ofReal_le_ofReal (hBound (f z.1 z.2) (ψ z.1 z.2))
  let F : SchauderCylinderField (NoiseSpace 𝔤 V) := fun t x => Q (φ t x) (ψ t x)
  let G : SchauderCylinderField (NoiseSpace 𝔤 V) := fun t x => Q (dφ t x) (ψ t x)
  let dF := schauderSpatialInput (yAct S) B i F
  -- The complementary product is integrable because the cylinder has finite measure.
  have hGFinite : schauderJointSup T G ≠ ⊤ :=
    ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hdφFinite) hψFinite)
      (hProduct dφ)
  have hGMem : MemLp (Function.uncurry G) ⊤ (schauderCylinder T) :=
    memLp_iff.mpr (lt_top_iff_ne_top.mpr hGFinite)
  have hGIntegrable := hGMem.integrable (by simp : (1 : ℝ≥0∞) ≤ ⊤)
  have hF : schauderSliceC1 T F := by
    intro t ht
    exact q.isBoundedBilinearMap.contDiff.comp₂ (hφ t ht) (hψ t ht)
  have hTime : ∀ᵐ z ∂schauderCylinder T, z.1 ∈ Ioc (0 : ℝ) T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hRule : Function.uncurry dF =ᵐ[schauderCylinder T] Function.uncurry (G + P) := by
    filter_upwards [hTime] with z hz
    exact covD_bilin_apply (yAct S) (yAct S) (yAct S) q (yAct_bilin_of_equivariant S Q hQ)
      (B z.1) ((hφ z.1 hz).differentiable one_ne_zero) ((hψ z.1 hz).differentiable one_ne_zero)
      i z.2
  have hdFIntegrable : Integrable (Function.uncurry dF) (schauderCylinder T) :=
    (hGIntegrable.add hIntegrable).congr hRule.symm
  have hDiff : Function.uncurry P =ᵐ[schauderCylinder T] Function.uncurry (dF + -G) := by
    filter_upwards [hRule] with z hz
    change dF z.1 z.2 = G z.1 z.2 + P z.1 z.2 at hz
    change P z.1 z.2 = dF z.1 z.2 + -G z.1 z.2
    rw [hz, add_comm (G z.1 z.2), add_assoc, add_neg_cancel, add_zero]
  have hNeg : nlBlockNorm (yAct S) B K χ T α 0 N (-G) =
      nlBlockNorm (yAct S) B K χ T α 0 N G := by
    simpa only [neg_one_smul, enorm_neg, enorm_one, one_mul] using
      nlBlockNorm_smul (act := yAct S) (B := B) (T := T) K χ α 0 N (-1) G
  have hSplit : schauderScaledBlockNorm (yAct S) B K χ T α N 0 P ≤
      schauderScaledBlockNorm (yAct S) B K χ T α N 0 dF +
        schauderScaledBlockNorm (yAct S) B K χ T α N 0 G := by
    rw [schauderScaledBlockNorm, schauderScaledBlockNorm, schauderScaledBlockNorm,
      nlBlockNorm_congr_ae_cylinder (yAct S) B K χ α 0 N hDiff, ← mul_add, ← hNeg]
    exact mul_le_mul_right (nlBlockNorm_add_le K χ α 0 N dF (-G)) _
  have hScale : ENNReal.ofReal (N ^ (-α - (0 : ℝ))) =
      ENNReal.ofReal N * ENNReal.ofReal (N ^ (-α - (1 : ℝ))) := by
    rw [← ENNReal.ofReal_mul hN.le]
    congr 1
    calc
      _ = N ^ (1 + (-α - 1)) := by
        congr 1
        ring
      _ = _ := by rw [Real.rpow_add hN, Real.rpow_one]
  have hdFBound : schauderScaledBlockNorm (yAct S) B K χ T α N 0 dF ≤
      ENNReal.ofReal N * (ENNReal.ofReal C * Λ * schauderJointSup T F) := by
    change ENNReal.ofReal (N ^ (-α - (0 : ℝ))) * nlBlockNorm (yAct S) B K χ T α 0 N dF ≤ _
    rw [hScale, mul_assoc]
    exact mul_le_mul_right ((hEndpoint F).2 hF i hdFIntegrable) _
  calc
    _ ≤ _ := hSplit
    _ ≤ ENNReal.ofReal N * (ENNReal.ofReal C * Λ * schauderJointSup T F) +
        ENNReal.ofReal C * Λ * schauderJointSup T G := add_le_add hdFBound (hEndpoint G).1
    _ ≤ ENNReal.ofReal N * (ENNReal.ofReal C * Λ *
          (ENNReal.ofReal M * schauderJointSup T φ * schauderJointSup T ψ)) +
        ENNReal.ofReal C * Λ *
          (ENNReal.ofReal M * schauderJointSup T dφ * schauderJointSup T ψ) :=
      add_le_add (mul_le_mul_right (mul_le_mul_right (hProduct φ) _) _)
        (mul_le_mul_right (hProduct dφ) _)
    _ = _ := by
      dsimp only [A]
      rw [ENNReal.ofReal_mul hC.le, mul_add, add_mul]
      congr 1 <;> ac_rfl

/-- TeX L8392–8394. Transfer the covariant derivative for both kernel forms. -/
theorem covariant_schauder_four (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ α : ℝ,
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
                nlBlockNorm (yAct S) B (yKernel q p) χ T α 0 ((2 : ℝ) ^ j)
                  (fun t y => Q (φ t y) (covD (yAct S) (B t) i (ψ t) y)) ≤
              ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
                (ENNReal.ofReal ((2 : ℝ) ^ j) *
                    eLpNorm (Function.uncurry φ) ⊤
                      ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) +
                  eLpNorm (fun z : ℝ × Torus2 => covD (yAct S) (B z.1) i (φ z.1) z.2) ⊤
                    ((volume.restrict (Ioc (0 : ℝ) T)).prod volume)) *
                eLpNorm (Function.uncurry ψ) ⊤
                  ((volume.restrict (Ioc (0 : ℝ) T)).prod volume)) ∧
          (∀ p', IsCovHeatKernel (oneFormAct S.bracket) T B p' →
            ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-α)) *
                nlBlockNorm (yAct S) B (yKernel p' p) χ T α 0 ((2 : ℝ) ^ j)
                  (fun t y => Q (φ t y) (covD (yAct S) (B t) i (ψ t) y)) ≤
              ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
                (ENNReal.ofReal ((2 : ℝ) ^ j) *
                    eLpNorm (Function.uncurry φ) ⊤
                      ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) +
                  eLpNorm (fun z : ℝ × Torus2 => covD (yAct S) (B z.1) i (φ z.1) z.2) ⊤
                    ((volume.restrict (Ioc (0 : ℝ) T)).prod volume)) *
                eLpNorm (Function.uncurry ψ) ⊤
                  ((volume.restrict (Ioc (0 : ℝ) T)).prod volume)) := by
  filter_upwards [schauderBothKernels_endpoint S] with C₀ hC₀
  filter_upwards [hC₀.2] with ϰ hϰ
  intro α Q hQ χ hχ
  obtain ⟨C, hC, hEndpoint⟩ := hϰ α χ hχ
  obtain ⟨D, hProduct⟩ := schauderBilinearTransfer_of_endpoint S Q hQ hC
  refine ⟨D, ?_⟩
  intro T A₀ B p j φ ψ hT hT' hB hp hj hφ hψ i hF
  have hΛ := one_le_lossFactor S hC₀.1 ϰ T B
  have hN : 0 < (2 : ℝ) ^ j := pow_pos (by norm_num) _
  obtain ⟨hq, hp'⟩ := hEndpoint hT hT' hB hp hj
  constructor
  · intro q hqK
    have h := hProduct hN hΛ (hq q hqK) φ ψ hφ hψ i hF
    simp only [schauderScaledBlockNorm, sub_zero] at h
    exact h
  · intro p' hpK
    have h := hProduct hN hΛ (hp' p' hpK) φ ψ hφ hψ i hF
    simp only [schauderScaledBlockNorm, sub_zero] at h
    exact h

end YangMillsGlobal.Proofs.Section7

end
