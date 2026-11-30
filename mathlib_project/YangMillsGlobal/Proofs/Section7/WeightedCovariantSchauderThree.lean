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

import Mathlib.Tactic.Linarith
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.LocalTheory.WeightedSchauderAssembly

/-!
# Provider for the frozen anchor `weighted_covariant_schauder_three_v1`

Exports `YangMillsGlobal.Proofs.Section7.weighted_covariant_schauder_three`.
The frozen declaration uses this provider at its approved type.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs.Section7

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

/-- TeX L8634–8636 and L8648–8650. Apply the weighted joint estimate to the bilinear
forcing at input order zero and bound its weighted norm by the product of the two norms. -/
theorem weighted_bilinear_covD_of_joint (S : YMHSetting n 𝔤 V)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (B : SchauderCylinderField (OneFormVal 𝔤))
    (K : OperatorKernel Y) (χ : ℝ → ℝ) {T N η₁ η₂ ν α : ℝ} {A : ℝ≥0∞}
    (hη : -2 < η₁ + η₂)
    (h : WeightedJointEstimate (yAct S) B K χ T N (η₁ + η₂) ν A)
    (φ ψ : SchauderCylinderField Y) (i : Fin 2) :
    ENNReal.ofReal (N ^ (-α)) *
      nlBlockNorm (yAct S) B K χ T α ν N (fun t y => Q (φ t y) (covD (yAct S) (B t) i (ψ t) y)) ≤
      ENNReal.ofReal (schauderBilinearBound Q) * A * schauderWeightedScale T N (η₁ + η₂) ν *
        schauderWeightedJointENorm T η₁ φ *
        schauderWeightedJointENorm T η₂ (fun t => covD (yAct S) (B t) i (ψ t)) := by
  let _ : SeminormedAddCommGroup (Y →L[ℝ] Y) := ContinuousLinearMap.toSeminormedAddCommGroup
  let _ : NormedSpace ℝ (Y →L[ℝ] Y) := ContinuousLinearMap.toNormedSpace
  let dψ := schauderSpatialInput (yAct S) B i ψ
  let F : SchauderCylinderField Y := fun t x => Q (φ t x) (dψ t x)
  have hOrder : schauderInputOrder none < 2 + (η₁ + η₂) := by
    change 0 < 2 + (η₁ + η₂)
    linarith
  have hBound : ENNReal.ofReal (schauderBilinearBound Q) = 1 + ‖Q.toContinuousBilinearMap‖ₑ := by
    rw [schauderBilinearBound, ENNReal.ofReal_add zero_le_one (norm_nonneg _),
      ENNReal.ofReal_one, ofReal_norm]
  have hProduct : schauderWeightedJointENorm T (η₁ + η₂) F ≤
      ENNReal.ofReal (schauderBilinearBound Q) *
        (schauderWeightedJointENorm T η₁ φ * schauderWeightedJointENorm T η₂ dψ) := by
    rw [hBound]
    exact weightedJointENorm_bilinear_le Q.toContinuousBilinearMap φ dψ
  calc
    _ ≤ A * schauderWeightedScale T N (η₁ + η₂) ν * schauderWeightedJointENorm T (η₁ + η₂) F :=
      h α none F hOrder trivial
    _ ≤ A * schauderWeightedScale T N (η₁ + η₂) ν *
        (ENNReal.ofReal (schauderBilinearBound Q) *
          (schauderWeightedJointENorm T η₁ φ * schauderWeightedJointENorm T η₂ dψ)) :=
      mul_le_mul' le_rfl hProduct
    _ = _ := by ac_rfl

/-- TeX L8634–8636 and L8649. Combine the order-zero weighted estimate with the bilinear
bound in the joint essential supremum. -/
theorem weighted_covariant_schauder_three (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ α η₁ η₂ ν : ℝ, -2 < η₁ → η₁ ≤ 0 → -2 < η₂ →
      η₂ ≤ 0 → -2 < ν → ν ≤ 0 → -2 < η₁ + η₂ →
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
                nlBlockNorm (yAct S) B (yKernel q p) χ T α ν ((2 : ℝ) ^ j)
                  (fun t y => Q (φ t y) (covD (yAct S) (B t) i (ψ t) y)) ≤
              ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
                ENNReal.ofReal (max (((2 : ℝ) ^ j) ^ (ν - (η₁ + η₂)))
                  (lowDyadicScale T ^ (ν - (η₁ + η₂)))) *
                eLpNorm (fun z : ℝ × Torus2 => z.1 ^ (-η₁ / 2) • φ z.1 z.2) ⊤
                  ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) *
                eLpNorm (fun z : ℝ × Torus2 =>
                    z.1 ^ (-η₂ / 2) • covD (yAct S) (B z.1) i (ψ z.1) z.2) ⊤
                  ((volume.restrict (Ioc (0 : ℝ) T)).prod volume)) ∧
          (∀ p', IsCovHeatKernel (oneFormAct S.bracket) T B p' →
            ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-α)) *
                nlBlockNorm (yAct S) B (yKernel p' p) χ T α ν ((2 : ℝ) ^ j)
                  (fun t y => Q (φ t y) (covD (yAct S) (B t) i (ψ t) y)) ≤
              ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
                ENNReal.ofReal (max (((2 : ℝ) ^ j) ^ (ν - (η₁ + η₂)))
                  (lowDyadicScale T ^ (ν - (η₁ + η₂)))) *
                eLpNorm (fun z : ℝ × Torus2 => z.1 ^ (-η₁ / 2) • φ z.1 z.2) ⊤
                  ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) *
                eLpNorm (fun z : ℝ × Torus2 =>
                    z.1 ^ (-η₂ / 2) • covD (yAct S) (B z.1) i (ψ z.1) z.2) ⊤
                  ((volume.restrict (Ioc (0 : ℝ) T)).prod volume)) := by
  filter_upwards [eventually_section7_dyadic_weighted_joint S] with C₀ hC₀
  filter_upwards [hC₀] with ϰ hϰ
  intro α η₁ η₂ ν _ hη₁ _ hη₂ hν hν₀ hη Q _ χ hχ
  obtain ⟨C, _, hC⟩ := hϰ (η₁ + η₂) ν hη (add_nonpos hη₁ hη₂) hν hν₀ χ hχ
  let _ : SeminormedAddCommGroup (Y →L[ℝ] Y) := ContinuousLinearMap.toSeminormedAddCommGroup
  let _ : NormedSpace ℝ (Y →L[ℝ] Y) := ContinuousLinearMap.toNormedSpace
  have hQ₀ : 0 ≤ schauderBilinearBound Q := add_nonneg zero_le_one (norm_nonneg _)
  refine ⟨schauderBilinearBound Q * C, ?_⟩
  intro T A₀ B p j φ ψ hT hT₀ hB hp hj i
  refine ⟨fun q hq => ?_, fun p' hp' => ?_⟩
  · have H := hC hT hT₀ hB hp hj (.inl ⟨q, hq, rfl⟩)
    have bound := weighted_bilinear_covD_of_joint S Q B (yKernel q p) χ (α := α) hη H φ ψ i
    simpa only [ENNReal.ofReal_mul hQ₀, mul_assoc, schauderWeightedScale,
      schauderWeightedJointENorm] using! bound
  · have H := hC hT hT₀ hB hp hj (.inr ⟨p', hp', rfl⟩)
    have bound := weighted_bilinear_covD_of_joint S Q B (yKernel p' p) χ (α := α) hη H φ ψ i
    simpa only [ENNReal.ofReal_mul hQ₀, mul_assoc, schauderWeightedScale,
      schauderWeightedJointENorm] using! bound

end YangMillsGlobal.Proofs.Section7

end
