/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Section5.DeterministicIterationCurvatureDerivativeBound
public import YangMillsGlobal.Frozen.Section5.DeterministicIterationEnergyBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import YangMillsGlobal.Deterministic.IterationCurvatureDerivative
import YangMillsGlobal.Deterministic.IterationEnergy
import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatPropagation
import YangMillsGlobal.Frozen.Section5.RoughBackgroundHeatComparison
import YangMillsGlobal.Gauge.HiggsActionLimit
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.InvNorm.HolderGaugeOperations
import YangMillsGlobal.InvNorm.RelativeGaugeActionTrace
import YangMillsGlobal.InvNorm.RelativeGaugeChartInitial
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.RoughBackgroundAdjointRepresentation
import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon
import YangMillsGlobal.YMFlow.RoughBackgroundRestartIdentification

/-! # The common deterministic iteration step -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Matrix.Norms.Elementwise Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem iterationStep_energy_mono (S : YMHSetting n 𝔤 V)
    {κ r γ₁ c₄ cᵣ K K' t : ℝ} {Bs A L : ℝ → Torus2 → OneFormVal 𝔤}
    {h₀ : Torus2 → V} {H h P Q : ℝ → Torus2 → V} (ht : 0 < t) (hK : K ≤ K')
    (hBound : deterministicIterationEnergyBounds S κ r γ₁ c₄ cᵣ K t Bs A L h₀ H h P Q) :
    deterministicIterationEnergyBounds S κ r γ₁ c₄ cᵣ K' t Bs A L h₀ H h P Q := by
  unfold deterministicIterationEnergyBounds at hBound ⊢
  dsimp only at hBound ⊢
  rcases hBound with ⟨hInitial, hFinal, hMain, hCrude, hExcess, hDrop⟩
  have hError := mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg ht.le (-1 + κ))
  have hTime := mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg ht.le (-(7 / 4 : ℝ)))
  have hPairing := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK
      (Real.rpow_nonneg (ENNReal.toReal_nonneg (a := eLpNorm h₀ 4 volume)) (γ₁ - 4)))
    (abs_nonneg (∫ x, ‖P t x‖ ^ 2 * inner ℝ (P t x) (Q t x)))
  refine ⟨hInitial, hFinal, hMain.trans ?_, hCrude.trans (add_le_add le_rfl hTime),
    hExcess.trans (add_le_add le_rfl hTime), hDrop⟩
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add le_rfl hError) le_rfl) le_rfl) le_rfl) hPairing

private theorem iterationStep_derivative_mono (S : YMHSetting n 𝔤 V)
    {r γ₀ γ₁ a K K' T t : ℝ} {Bs A : ℝ → Torus2 → OneFormVal 𝔤}
    {h₀ : Torus2 → V} {h : ℝ → Torus2 → V}
    (ht : 0 < t) (hK₀ : 0 ≤ K) (hK : K ≤ K')
    (hBound : deterministicIterationCurvatureDerivativeBound S r γ₀ γ₁ a K T t Bs A h₀ h) :
    deterministicIterationCurvatureDerivativeBound S r γ₀ γ₁ a K' T t Bs A h₀ h := by
  unfold deterministicIterationCurvatureDerivativeBound at hBound ⊢
  dsimp only at hBound ⊢
  refine ⟨hBound.1, hBound.2.trans ?_⟩
  have hPower (b : ℝ) : K * t ^ b ≤ K' * t ^ b :=
    mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg ht.le b)
  refine add_le_add (add_le_add ?_ (hPower _)) ?_
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hPower _) (add_nonneg zero_le_one ENNReal.toReal_nonneg))
      (Real.sqrt_nonneg _)
  · refine mul_le_mul (hPower _) (add_le_add le_rfl ?_)
      (add_nonneg ENNReal.toReal_nonneg (mul_nonneg hK₀ (Real.sqrt_nonneg _)))
      (mul_nonneg (hK₀.trans hK) (Real.rpow_nonneg ht.le _))
    exact mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg _)

private theorem iterationStep_referencePropagation (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} (hκ : 0 < κ) (hκhalf : κ < 1 / 2) (hT : T ∈ Ioc (0 : ℝ) 1)
    {Bs : ℝ → Torus2 → OneFormVal 𝔤} (hSmooth : IsSmoothYMFlowFrom S (Bs 0) Bs)
    {g₀ : Torus2 → S.G} (hg₀ : IsHolderGauge S (1 - κ) g₀)
    {D₀ : TestDual V} (hD₀ : D₀ ∈ negHolderSpace (-κ)) :
    ∃ (P₀ : TestDual V) (P : ℝ → Torus2 → V),
      IsGaugeActionHiggs S κ g₀ P₀ D₀ ∧ IsCovHeatPropagation (higgsAct S) κ T Bs P₀ P := by
  obtain ⟨P₀, hInv, hP₀⟩ :=
    exists_isGaugeActionHiggs_and_mem_negHolderSpace S (S.isHolderGauge_inv hg₀) hD₀
  have hOne : IsHolderGauge S (1 - κ) (fun _ => 1) :=
    S.isHolderGauge_of_isSmoothGauge hg₀.1 hg₀.2.1 (by
      unfold IsSmoothGauge gaugeMatrix
      exact contDiff_const)
  have hAct : IsGaugeActionHiggs S κ g₀ P₀ D₀ := by
    have hRel := S.isGaugeActionHiggs_relative hκ hInv (isGaugeActionHiggs_one S hOne hD₀)
      hP₀ hD₀
    change IsGaugeActionHiggs S κ (1 * g₀⁻¹⁻¹) P₀ D₀ at hRel
    simpa only [one_mul, inv_inv] using hRel
  have hBs : IsYMFlowOn S (Icc 0 T) Bs := IsYMFlowOn.mono hSmooth.1 Icc_subset_Ici_self
  obtain ⟨W, _, hRep⟩ := exists_contNegHolderOn_of_contDiffOn_torusLift (neg_lt_zero.mpr hκ) hBs.1
  have hInitial := restart_isInitialClassFlow_of_smooth_slab S hκ hT hBs
    (hRep 0 ⟨le_rfl, hT.1.le⟩)
  obtain ⟨A, hA, _, hARep⟩ := hInitial.1.2.2
  obtain ⟨P, hP⟩ := (existsUnique_isCovHeatPropagation S hκ hκhalf hT.1 hInitial.1.2.1
    ⟨A, hA, hARep⟩ hInitial.2.1 hInitial.2.2 hP₀).1
  exact ⟨P₀, P, hAct, hP⟩

/-- Internal. Every admissible witness has the deterministic background trace and admits one
path with both terminal estimates for each choice of Higgs data. -/
theorem iterationStep_bounds_internal (S : YMHSetting n 𝔤 V) :
    ∃ c : ℝ → ℝ → ℝ, (∀ γ p, 0 < γ → 2 ≤ p → 0 < c γ p) ∧
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] (2 : ℝ), ∀ᶠ γ₁ : ℝ in 𝓝[>] (4 : ℝ),
    ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let r := rOf ϰ
      ∀ {Krough : ℝ}, 0 < Krough →
      ∃ T₀ ∈ Ioc (0 : ℝ) 1, ∃ K > (0 : ℝ),
        ∀ {T : ℝ}, T ∈ Ioc 0 T₀ →
        ∀ {Bs : ℝ → Torus2 → OneFormVal 𝔤}, IsSmoothYMFlowFrom S (Bs 0) Bs →
        ∀ {u₀ : TestDual (OneFormVal 𝔤)}, u₀ ∈ negHolderSpace (-κ) →
        gronwallPertLoss S C₀ T Bs 100 ≤ ENNReal.ofReal (T ^ (-a)) →
        covariantHeatJetOrderTwoNormCurv S κ (-κ) T Bs u₀ ≤ ENNReal.ofReal (T ^ (-2 * a)) →
        ∀ {B U L : ℝ → Torus2 → OneFormVal 𝔤} {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G},
          (RoughAdmissibleWitness S κ C₀ T (T ^ (-2 * a)) Krough Bs u₀ B U L g g₀ ∧
            RoughSameGaugeHeatBounds S κ C₀ T (T ^ (-2 * a)) Krough Bs B g g₀) →
          (∃ B₀ : TestDual (OneFormVal 𝔤), IsDeterministicBackground S κ T B₀ B) ∧
          ∀ {H₀ Hrough₀ Q₀ : TestDual V} {h₀ : Torus2 → V} {Q : ℝ → Torus2 → V},
          IsHiggsDataSplit r H₀ h₀ Hrough₀ → IsGaugeActionHiggs S κ g₀ Q₀ Hrough₀ →
          IsCovHeatPropagation (higgsAct S) κ T Bs Q₀ Q →
          ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * eLpNorm h₀ (ENNReal.ofReal r) volume ≤
            ENNReal.ofReal (T ^ ((γ₀ - 2) / 100)) →
          weightedDerivativeMixedNorm (higgsAct S) Bs T ⊤ 4 (fun s => s ^ (κ / 2)) Q 0 ≤
            ENNReal.ofReal (T ^ (-a)) →
          covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀ ≤ ENNReal.ofReal (T ^ (-2 * a)) →
          ∃ (C : ℝ → Torus2 → OneFormVal 𝔤) (H h P : ℝ → Torus2 → V) (P₀ : TestDual V),
            IsDeterministicSystemSol S T B C H H₀ ∧ IsLargeHiggs S r T B C h₀ h ∧ h 0 = h₀ ∧
            deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ ∧
            deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ ∧
            IsGaugeActionHiggs S κ g₀ P₀ (H₀ - Hrough₀) ∧
            IsCovHeatPropagation (higgsAct S) κ T Bs P₀ P ∧
            ∀ t ∈ Ioc 0 T,
              deterministicIterationEnergyBounds S κ r γ₁ (c γ₁ 4) (c 3 r) K t
                Bs (B + C) L h₀ H h P Q ∧
              deterministicIterationCurvatureDerivativeBound S r γ₀ γ₁ a K T t Bs (B + C) h₀ h := by
  obtain ⟨c, hc, hEnergy⟩ := iterationEnergyBounds_of_path_internal S
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    exists_iterationSystemBounds_of_background_internal S, hEnergy] with C₀ hC₀ hSystem hEnergy
  filter_upwards [eventually_iterationParameterBounds_internal, hEnergy]
    with γ₀ hParameters hEnergy
  filter_upwards [hParameters, hEnergy] with γ₁ hParameters hEnergy
  filter_upwards [hParameters, hEnergy] with a hParameters hEnergy
  filter_upwards [hParameters, hSystem, hEnergy] with ϰ hp hSystem hEnergy
  intro κ r Krough hKrough
  obtain ⟨KB, hKB, hBackground⟩ :=
    exists_iterationBackgroundBounds_of_admissible_witness_internal S hC₀ hp hKrough
  obtain ⟨TS, hTS, KS, hKS, hSystem⟩ := hSystem hp hKB
  obtain ⟨TE, hTE, KE, hKE, hEnergy⟩ := hEnergy hKrough hKS
  obtain ⟨KD, hKD, hDerivative⟩ :=
    iterationCurvatureDerivativeBound_of_path_internal S hC₀ hp hKrough hKS
  refine ⟨min TS TE, ⟨lt_min hTS.1 hTE.1, (min_le_right _ _).trans hTE.2⟩,
    max KE KD, hKE.trans_le (le_max_left _ _), ?_⟩
  intro T hT Bs hSmooth u₀ hu₀ hLoss hDatum B U L g g₀ hWitness
  have hTS' : T ∈ Ioc 0 TS := ⟨hT.1, hT.2.trans (min_le_left _ _)⟩
  have hTE' : T ∈ Ioc 0 TE := ⟨hT.1, hT.2.trans (min_le_right _ _)⟩
  have hSmall : T ∈ Ioc 0 (1 / 128) := ⟨hT.1, hTS'.2.trans hTS.2⟩
  have hBg := hBackground hSmall hSmooth hu₀ hLoss hDatum hWitness
  refine ⟨hBg.background, ?_⟩
  intro H₀ Hrough₀ Q₀ h₀ Q hSplit hActQ hQ hRegBudget hQBudget hRoughBudget
  obtain ⟨C, H, h, Rlin, Plin, hPath⟩ := hSystem hTS' hLoss hBg hSplit hRegBudget hRoughBudget
  have hPlin := hPath.2.2.2.2.2.2.1
  obtain ⟨W, hW, hW₀, _⟩ := hPlin.2.1
  have hD₀ : H₀ - Hrough₀ ∈ negHolderSpace (-κ) :=
    hW₀ ▸ hW.1 0 ⟨le_rfl, hT.1.le⟩
  have hg₀ : IsHolderGauge S (1 - κ) g₀ :=
    hWitness.1.1 ▸ hWitness.1.2.1 0 ⟨le_rfl, hT.1.le⟩
  obtain ⟨P₀, P, hActP, hP⟩ := iterationStep_referencePropagation S hp.kappa_pos
    hp.kappa_lt_half ⟨hT.1, hTE'.2.trans hTE.2⟩ hSmooth hg₀ hD₀
  have hE := hEnergy hTE' hSmooth hu₀ hLoss hDatum hWitness hSplit hActQ hActP hQ hP
    hRegBudget hQBudget hRoughBudget hPath
  have hD := hDerivative hSmall hSmooth hu₀ hLoss hDatum hWitness hSplit hPath
  rcases hPath with ⟨hSol, hh, hh₀, hC, hH, _⟩
  exact ⟨C, H, h, P, P₀, hSol, hh, hh₀, hC, hH, hActP, hP, fun t ht =>
    ⟨iterationStep_energy_mono S ht.1 (le_max_left KE KD) (hE t ht),
      iterationStep_derivative_mono S ht.1 hKD.le (le_max_right KE KD) (hD t ht)⟩⟩

/-- Internal. Select the common admissible witness for the two deterministic iteration bounds. -/
theorem iterationStep_exists_witness_internal (S : YMHSetting n 𝔤 V) :
    ∃ c : ℝ → ℝ → ℝ, (∀ γ p, 0 < γ → 2 ≤ p → 0 < c γ p) ∧
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] (2 : ℝ), ∀ᶠ γ₁ : ℝ in 𝓝[>] (4 : ℝ),
    ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let r := rOf ϰ
      ∃ T₀ ∈ Ioc (0 : ℝ) 1, ∃ K > (0 : ℝ), ∃ Krough > (0 : ℝ),
        ∀ {T : ℝ}, T ∈ Ioc 0 T₀ →
        ∀ {Bs : ℝ → Torus2 → OneFormVal 𝔤}, IsSmoothYMFlowFrom S (Bs 0) Bs →
        ∀ {u₀ : TestDual (OneFormVal 𝔤)}, u₀ ∈ negHolderSpace (-κ) →
        gronwallPertLoss S C₀ T Bs 100 ≤ ENNReal.ofReal (T ^ (-a)) →
        covariantHeatJetOrderTwoNormCurv S κ (-κ) T Bs u₀ ≤ ENNReal.ofReal (T ^ (-2 * a)) →
        ∃ (B U L : ℝ → Torus2 → OneFormVal 𝔤) (g : ℝ → Torus2 → S.G) (g₀ : Torus2 → S.G),
          RoughAdmissibleWitness S κ C₀ T (T ^ (-2 * a)) Krough Bs u₀ B U L g g₀ ∧
          RoughSameGaugeHeatBounds S κ C₀ T (T ^ (-2 * a)) Krough Bs B g g₀ ∧
          (∃ B₀ : TestDual (OneFormVal 𝔤), IsDeterministicBackground S κ T B₀ B) ∧
          ∀ {H₀ Hrough₀ Q₀ : TestDual V} {h₀ : Torus2 → V} {Q : ℝ → Torus2 → V},
          IsHiggsDataSplit r H₀ h₀ Hrough₀ → IsGaugeActionHiggs S κ g₀ Q₀ Hrough₀ →
          IsCovHeatPropagation (higgsAct S) κ T Bs Q₀ Q →
          ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * eLpNorm h₀ (ENNReal.ofReal r) volume ≤
            ENNReal.ofReal (T ^ ((γ₀ - 2) / 100)) →
          weightedDerivativeMixedNorm (higgsAct S) Bs T ⊤ 4 (fun s => s ^ (κ / 2)) Q 0 ≤
            ENNReal.ofReal (T ^ (-a)) →
          covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀ ≤ ENNReal.ofReal (T ^ (-2 * a)) →
          ∃ (C : ℝ → Torus2 → OneFormVal 𝔤) (H h P : ℝ → Torus2 → V) (P₀ : TestDual V),
            IsDeterministicSystemSol S T B C H H₀ ∧ IsLargeHiggs S r T B C h₀ h ∧ h 0 = h₀ ∧
            deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ ∧
            deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ ∧
            IsGaugeActionHiggs S κ g₀ P₀ (H₀ - Hrough₀) ∧
            IsCovHeatPropagation (higgsAct S) κ T Bs P₀ P ∧
            ∀ t ∈ Ioc 0 T,
              deterministicIterationEnergyBounds S κ r γ₁ (c γ₁ 4) (c 3 r) K t
                Bs (B + C) L h₀ H h P Q ∧
              deterministicIterationCurvatureDerivativeBound S r γ₀ γ₁ a K T t Bs (B + C) h₀ h := by
  obtain ⟨c, hc, hStep⟩ := iterationStep_bounds_internal S
  have hCompare := roughBackground_heat_comparison S (adjointRepresentation S)
    (continuous_adjointRepresentation S) (adjointRepresentationDeriv S)
    (adjointRepresentation_exp S)
  refine ⟨c, hc, ?_⟩
  filter_upwards [hStep, hCompare] with C₀ hStep hCompare
  filter_upwards [eventually_iterationParameterBounds_internal, hStep] with γ₀ hParameters hStep
  filter_upwards [hParameters, hStep] with γ₁ hParameters hStep
  filter_upwards [hParameters, hStep] with a hParameters hStep
  filter_upwards [hParameters, hStep, hCompare] with ϰ hp hStep hCompare
  intro κ r
  obtain ⟨c₀, hc₀, Krough, hKrough, hCompare⟩ := hCompare
  obtain ⟨TS, hTS, K, hK, hStep⟩ := hStep hKrough
  obtain ⟨TR, hTR, hCutoff⟩ := exists_iteration_cutoff_internal (m := 1)
    (fun _ => (1 - κ) / 2 - 3 * a) (fun _ => 1) (fun _ => c₀)
    (fun _ => hp.rough_cutoff_gain) (fun _ => zero_le_one) (fun _ => hc₀.1)
  refine ⟨min TS TR, ⟨lt_min hTS.1 hTR.1, (min_le_left _ _).trans hTS.2⟩,
    K, hK, Krough, hKrough, ?_⟩
  intro T hT Bs hSmooth u₀ hu₀ hLoss hDatum
  have hTS' : T ∈ Ioc 0 TS := ⟨hT.1, hT.2.trans (min_le_left _ _)⟩
  have hTR' : T ∈ Ioc 0 TR := ⟨hT.1, hT.2.trans (min_le_right _ _)⟩
  have hT₁ : T ∈ Ioc 0 1 := ⟨hT.1, hTS'.2.trans hTS.2⟩
  have hBs : IsYMFlowOn S (Icc 0 T) Bs := IsYMFlowOn.mono hSmooth.1 Icc_subset_Ici_self
  have hRoughScale : 1 ≤ T ^ (-2 * a) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hT.1 hT₁.2 (by linarith [hp.a_pos])
  have hSmall :
      gronwallPertLoss S C₀ T Bs 2 * ENNReal.ofReal (T ^ ((1 - κ) / 2) * T ^ (-2 * a)) ≤
        ENNReal.ofReal c₀ := calc
    _ ≤ ENNReal.ofReal (T ^ (-a)) * ENNReal.ofReal (T ^ ((1 - κ) / 2) * T ^ (-2 * a)) :=
      mul_le_mul' ((gronwallPertLoss_mono_k S C₀ T Bs (by decide : 2 ≤ 100)).trans hLoss) le_rfl
    _ = ENNReal.ofReal (T ^ ((1 - κ) / 2 - 3 * a)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT.1.le _), ← mul_assoc,
        ← Real.rpow_add hT.1, ← Real.rpow_add hT.1]
      congr 2
      ring
    _ ≤ ENNReal.ofReal c₀ := ENNReal.ofReal_le_ofReal
      (by simpa only [one_mul] using hCutoff T hTR' 0)
  obtain ⟨B, U, L, g, g₀, hWitness, hSameGauge, _⟩ :=
    hCompare T hT₁ Bs hBs u₀ hu₀ (T ^ (-2 * a)) hRoughScale hSmall hDatum
  exact ⟨B, U, L, g, g₀, hWitness, hSameGauge,
    hStep hTS' hSmooth hu₀ hLoss hDatum ⟨hWitness, hSameGauge⟩⟩

end YangMillsGlobal.Proofs

end
