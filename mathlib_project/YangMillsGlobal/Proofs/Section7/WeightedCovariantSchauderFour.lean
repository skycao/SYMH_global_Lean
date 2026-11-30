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

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.LocalTheory.WeightedSchauderAssembly

/-!
# Provider for the frozen anchor `weighted_covariant_schauder_four_v1`

Exports `YangMillsGlobal.Proofs.Section7.weighted_covariant_schauder_four`.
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

/-- TeX L8637–8641 and L8648–8650. The equivariant product rule splits the forcing into
an input derivative and a product with the derivative on the other factor.
Use orders one and zero with the two corresponding weights. -/
theorem weighted_bilinear_covD_of_joint_product_rule (S : YMHSetting n 𝔤 V)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (hQ : IsYEquivariant S Q) (B : SchauderCylinderField (OneFormVal 𝔤))
    (K : OperatorKernel Y) (χ : ℝ → ℝ) {T N η₁ η₂ η₁' η₂' ν α : ℝ} {A : ℝ≥0∞}
    (hT : 0 < T) (hN : 0 < N) (hA : 1 ≤ A)
    (hη : -2 < η₁ + η₂) (hη' : -1 < η₁' + η₂')
    (h : WeightedJointEstimate (yAct S) B K χ T N (η₁ + η₂) ν A)
    (h' : WeightedJointEstimate (yAct S) B K χ T N (η₁' + η₂') ν A)
    (φ ψ : SchauderCylinderField Y) (hφ : schauderSliceC1 T φ) (hψ : schauderSliceC1 T ψ)
    (i : Fin 2)
    (hforce : Integrable
      (fun z : ℝ × Torus2 => Q (φ z.1 z.2) (covD (yAct S) (B z.1) i (ψ z.1) z.2))
      (schauderCylinder T)) :
    ENNReal.ofReal (N ^ (-α)) *
      nlBlockNorm (yAct S) B K χ T α ν N (fun t y => Q (φ t y) (covD (yAct S) (B t) i (ψ t) y)) ≤
      ENNReal.ofReal (schauderBilinearBound Q) * A * schauderWeightedScale T N (η₁ + η₂) ν *
          schauderWeightedJointENorm T η₁ (fun t => covD (yAct S) (B t) i (φ t)) *
          schauderWeightedJointENorm T η₂ ψ +
        ENNReal.ofReal (schauderBilinearBound Q) * A * schauderWeightedScale T N (η₁' + η₂') ν *
          ENNReal.ofReal N * schauderWeightedJointENorm T η₁' φ *
          schauderWeightedJointENorm T η₂' ψ := by
  let _ : SeminormedAddCommGroup (Y →L[ℝ] Y) := ContinuousLinearMap.toSeminormedAddCommGroup
  let _ : NormedSpace ℝ (Y →L[ℝ] Y) := ContinuousLinearMap.toNormedSpace
  let q := Q.toContinuousBilinearMap
  let C := ENNReal.ofReal (schauderBilinearBound Q)
  let L := A * schauderWeightedScale T N (η₁ + η₂) ν
  let L' := A * schauderWeightedScale T N (η₁' + η₂') ν
  let W := schauderWeightedJointENorm (E := Y) T
  let dφ := schauderSpatialInput (yAct S) B i φ
  let F : SchauderCylinderField Y := fun t x => Q (φ t x) (ψ t x)
  let G : SchauderCylinderField Y := fun t x => Q (dφ t x) (ψ t x)
  let P : SchauderCylinderField Y := fun t x => Q (φ t x) (covD (yAct S) (B t) i (ψ t) x)
  let dF := schauderSpatialInput (yAct S) B i F
  let block := nlBlockNorm (yAct S) B K χ T α ν N
  let M := ENNReal.ofReal (N ^ (-α))
  change M * block P ≤
    C * A * schauderWeightedScale T N (η₁ + η₂) ν * W η₁ dφ * W η₂ ψ +
      C * A * schauderWeightedScale T N (η₁' + η₂') ν * ENNReal.ofReal N * W η₁' φ * W η₂' ψ
  rw [mul_assoc C A _, mul_assoc C A _]
  change M * block P ≤ C * L * W η₁ dφ * W η₂ ψ + C * L' * ENNReal.ofReal N * W η₁' φ * W η₂' ψ
  by_cases hTop : C * L * W η₁ dφ * W η₂ ψ +
      C * L' * ENNReal.ofReal N * W η₁' φ * W η₂' ψ = ⊤
  · rw [hTop]
    exact le_top
  have hC : C = 1 + ‖q‖ₑ := by
    change ENNReal.ofReal (schauderBilinearBound Q) = _
    rw [schauderBilinearBound, ENNReal.ofReal_add zero_le_one (norm_nonneg _),
      ENNReal.ofReal_one, ofReal_norm]
  have hProduct {a b : ℝ} (f g : SchauderCylinderField Y) :
      W (a + b) (fun t x => Q (f t x) (g t x)) ≤ C * (W a f * W b g) := by
    rw [hC]
    exact weightedJointENorm_bilinear_le q f g
  have hG : W (η₁ + η₂) G ≤ C * (W η₁ dφ * W η₂ ψ) := hProduct dφ ψ
  -- Finiteness of the complementary product gives the integrability for the product rule.
  have hC₀ : C ≠ 0 := by
    rw [hC]
    exact ne_of_gt (zero_lt_one.trans_le le_self_add)
  have hScale₀ : schauderWeightedScale T N (η₁ + η₂) ν ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr
      ((Real.rpow_pos_of_pos hN _).trans_le (le_max_left _ _))
  have hL₀ : L ≠ 0 := mul_ne_zero (ne_of_gt (zero_lt_one.trans_le hA)) hScale₀
  have hFirstFinite : C * L * (W η₁ dφ * W η₂ ψ) ≠ ⊤ := by
    rw [← mul_assoc]
    exact (ENNReal.add_ne_top.mp hTop).1
  have hNormsFinite : W η₁ dφ * W η₂ ψ < ⊤ :=
    ENNReal.lt_top_of_mul_ne_top_right hFirstFinite (mul_ne_zero hC₀ hL₀)
  have hGIntegrable : Integrable (Function.uncurry G) (schauderCylinder T) :=
    integrable_of_weightedJointENorm_lt_top hT hη
      (hG.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hNormsFinite))
  have hF : schauderSliceC1 T F := by
    intro t ht
    exact q.isBoundedBilinearMap.contDiff.comp₂ (hφ t ht) (hψ t ht)
  have hRule (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
      dF t x = G t x + P t x :=
    covD_bilin_apply (yAct S) (yAct S) (yAct S) q (yAct_bilin_of_equivariant S Q hQ)
      (B t) ((hφ t ht).differentiable one_ne_zero) ((hψ t ht).differentiable one_ne_zero) i x
  have hdFIntegrable : Integrable (Function.uncurry dF) (schauderCylinder T) := by
    refine (hGIntegrable.add hforce).congr ?_
    have hTime : ∀ᵐ z ∂schauderCylinder T, z.1 ∈ Ioc (0 : ℝ) T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hTime] with z hz
    exact (hRule z.1 hz z.2).symm
  -- On the integration horizon the forcing is the difference of the two terms.
  have hDiff (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) : P t = (dF + -G) t := by
    funext x
    change P t x = dF t x + -G t x
    rw [hRule t ht x, add_comm (G t x), add_assoc, add_neg_cancel, add_zero]
  have hNeg : block (-G) = block G := by
    simpa only [neg_one_smul, enorm_neg, enorm_one, one_mul] using
      nlBlockNorm_smul (act := yAct S) (B := B) (T := T) K χ α ν N (-1) G
  have hSplit : M * block P ≤ M * block dF + M * block G := by
    have hEq : block P = block (dF + -G) := nlBlockNorm_congr_Ioc K χ α ν N hDiff
    rw [hEq, ← hNeg, ← mul_add]
    exact mul_le_mul' le_rfl (nlBlockNorm_add_le K χ α ν N dF (-G))
  -- The order-one normalization contributes one extra factor of N to its estimate.
  have hOrderZero : schauderInputOrder none < 2 + (η₁ + η₂) := by
    change 0 < 2 + (η₁ + η₂)
    linarith
  have hOrderOne : schauderInputOrder (some i) < 2 + (η₁' + η₂') := by
    change 1 < 2 + (η₁' + η₂')
    linarith
  have hNormalization : M = ENNReal.ofReal N * ENNReal.ofReal (N ^ (-α - 1)) := by
    rw [← ENNReal.ofReal_mul hN.le]
    apply congrArg ENNReal.ofReal
    calc
      N ^ (-α) = N ^ ((1 : ℝ) + (-α - 1)) := congrArg (fun a : ℝ => N ^ a) (by linarith)
      _ = N * N ^ (-α - 1) := by rw [Real.rpow_add hN, Real.rpow_one]
  have hZeroBound : M * block G ≤ C * L * W η₁ dφ * W η₂ ψ := by
    calc
      _ ≤ L * W (η₁ + η₂) G := h α none G hOrderZero trivial
      _ ≤ L * (C * (W η₁ dφ * W η₂ ψ)) := mul_le_mul' le_rfl hG
      _ = _ := by ac_rfl
  have hOneBound : M * block dF ≤ C * L' * ENNReal.ofReal N * W η₁' φ * W η₂' ψ := by
    have hOne : ENNReal.ofReal (N ^ (-α - 1)) * block dF ≤ L' * W (η₁' + η₂') F :=
      h' α (some i) F hOrderOne ⟨hF, hdFIntegrable⟩
    rw [hNormalization, mul_assoc]
    calc
      _ ≤ ENNReal.ofReal N * (L' * W (η₁' + η₂') F) := mul_le_mul' le_rfl hOne
      _ ≤ ENNReal.ofReal N * (L' * (C * (W η₁' φ * W η₂' ψ))) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (hProduct φ ψ))
      _ = _ := by ac_rfl
  calc
    _ ≤ M * block dF + M * block G := hSplit
    _ ≤ _ := by
      rw [add_comm (M * block dF) (M * block G)]
      exact add_le_add hZeroBound hOneBound

/-- TeX L8637–8641 and L8649. Enlarging the constant preserves the estimate used for
either term of the covariant product rule. -/
private lemma weightedJointEstimate_mono {𝔤 E : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {B : SchauderCylinderField (OneFormVal 𝔤)}
    {K : OperatorKernel E} {χ : ℝ → ℝ} {T N η ν : ℝ} {A A' : ℝ≥0∞}
    (h : WeightedJointEstimate act B K χ T N η ν A) (hA : A ≤ A') :
    WeightedJointEstimate act B K χ T N η ν A' := by
  intro α m f hm hf
  exact (h α m f hm hf).trans (mul_le_mul_left (mul_le_mul_left hA _) _)

/-- TeX L8637–8641 and L8649. Use the equivariant product rule and both input orders of
the weighted joint estimate, with one constant for the two weights and both kernels. -/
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
                    ((volume.restrict (Ioc (0 : ℝ) T)).prod volume)) := by
  filter_upwards [eventually_section7_dyadic_weighted_joint S, eventually_ge_atTop (0 : ℝ)] with
    C₀ hC₀ hC₀pos
  filter_upwards [hC₀] with ϰ hϰ
  intro α η₁ η₂ η₁' η₂' ν _ hη₁ _ hη₂ _ hη₁' _ hη₂' hν hν₀ hη hη' Q hQ χ hχ
  have hη'' : -2 < η₁' + η₂' := by linarith
  obtain ⟨C, hC, e⟩ := hϰ (η₁ + η₂) ν hη (add_nonpos hη₁ hη₂) hν hν₀ χ hχ
  obtain ⟨C', _, e'⟩ := hϰ (η₁' + η₂') ν hη'' (add_nonpos hη₁' hη₂') hν hν₀ χ hχ
  let _ : SeminormedAddCommGroup (Y →L[ℝ] Y) := ContinuousLinearMap.toSeminormedAddCommGroup
  let _ : NormedSpace ℝ (Y →L[ℝ] Y) := ContinuousLinearMap.toNormedSpace
  have hQ₀ : 0 ≤ schauderBilinearBound Q := add_nonneg zero_le_one (norm_nonneg _)
  refine ⟨schauderBilinearBound Q * max C C', ?_⟩
  intro T A₀ B p j φ ψ hT hT₀ hB hp hj hφ hψ i hforce
  let A : ℝ≥0∞ := ENNReal.ofReal (max C C') * lossFactor S C₀ ϰ T B
  have hA : 1 ≤ A := by
    have hCmax : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (max C C') := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hC.trans (le_max_left C C'))
    exact (one_mul (1 : ℝ≥0∞)).ge.trans
      (mul_le_mul' hCmax (one_le_lossFactor S hC₀pos ϰ T B))
  have hN : 0 < (2 : ℝ) ^ j := by positivity
  have hbound (K : OperatorKernel (NoiseSpace 𝔤 V)) (hK : SchauderKernelChoice S T B p K) :=
    weighted_bilinear_covD_of_joint_product_rule S Q hQ B K χ (α := α) hT hN hA hη hη'
      (weightedJointEstimate_mono (e hT hT₀ hB hp hj hK)
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left C C')) _))
      (weightedJointEstimate_mono (e' hT hT₀ hB hp hj hK)
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right C C')) _))
      φ ψ hφ hψ i hforce
  constructor
  · intro q hq
    simpa only [A, ENNReal.ofReal_mul hQ₀, mul_assoc, schauderWeightedScale,
      schauderWeightedJointENorm] using! hbound (yKernel q p) (.inl ⟨q, hq, rfl⟩)
  · intro p' hp'
    simpa only [A, ENNReal.ofReal_mul hQ₀, mul_assoc, schauderWeightedScale,
      schauderWeightedJointENorm] using! hbound (yKernel p' p) (.inr ⟨p', hp', rfl⟩)

end YangMillsGlobal.Proofs.Section7

end
