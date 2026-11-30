/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Initial.CovariantHeatJetOrderTwoNormCurv
public import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureEnergy
public import YangMillsGlobal.YMFlow.RoughBackgroundLinearJetBounds

import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Heat.BackwardRegularity
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CovariantRoughPropagation
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.InvNorm.GaugeInvariance
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.DeTurck.RoughDifference
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.Gauge.BackgroundGaugeYangMills
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantComparison
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison
import YangMillsGlobal.YMFlow.RoughBackgroundLateHessianLimit
import YangMillsGlobal.YMFlow.RoughBackgroundRemainderRunningHessian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rough Yang–Mills flow on an admissible horizon -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Matrix.Norms.Elementwise Topology

namespace YangMillsGlobal

open Proofs.RoughDeTurckResearch

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem covariantHeatJetOrderTwoNormOf_congr_Ioc
    (S : YMHSetting n 𝔤 V) {α T : ℝ} {B v w : ℝ → Torus2 → OneFormVal 𝔤}
    (h : ∀ t ∈ Ioc 0 T, v t = w t) :
    covariantHeatJetOrderTwoNormOf S α T B v = covariantHeatJetOrderTwoNormOf S α T B w := by
  unfold covariantHeatJetOrderTwoNormOf
  refine congrArg₂ (max : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) ?_ ?_
  · exact covHolderNormOf_congr_Ioc _ α T h
  · exact iSup_congr fun t => iSup_congr fun ht => by rw [h t ht]

/-- A jointly smooth connection path has continuous negative Hölder
representatives throughout its slab, including both endpoints. -/
theorem exists_contNegHolderOn_of_contDiffOn_torusLift {α : ℝ} (hα : α < 0) {I : Set ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (I ×ˢ univ)) :
    ∃ A : ℝ → TestDual (OneFormVal 𝔤), IsContNegHolderOn α I A ∧
      ∀ t ∈ I, IsRepresentedBy (A t) (B t) := by
  let F := roughDeTurckPathSlice B
  let P := torusContinuousTestDual (E := OneFormVal 𝔤)
  have hF : ContinuousOn F I := by
    rw [continuousOn_iff_continuous_domRestrict]
    let G : C(I × Torus2, OneFormVal 𝔤) :=
      ⟨_, continuous_torusLift_slab hB.continuousOn⟩
    apply G.curry.continuous.congr
    intro t
    exact ContinuousMap.ext fun x => (roughDeTurckPathSlice_apply (G.curry t).continuous x).symm
  have hRep (t : ℝ) : IsRepresentedBy (P (F t)) (F t) :=
    isRepresentedBy_torusContinuousTestDual _
  refine ⟨fun t => P (F t), ⟨fun t _ => torusContinuousTestDual_mem_negHolderSpace hα _, ?_⟩, ?_⟩
  · intro t ht
    exact tendsto_negHolderNorm_sub_of_isRepresentedBy hα (hF t ht).tendsto hRep (hRep t)
  · intro t ht
    have hFc := continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hB ht).continuous
    have heq : ⇑(F t) = B t := funext (roughDeTurckPathSlice_apply hFc)
    rw [← heq]
    exact hRep t

/-- Curvature and covariant divergence are bounded on a smooth closed
Yang–Mills slab. -/
theorem exists_uniform_curvature_covDiv_bounds_of_isYMFlowOn_Icc
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B) :
    ∃ M N : ℝ, 0 ≤ M ∧ 0 ≤ N ∧ ∀ t ∈ Icc 0 T, ∀ x,
      twoFormNorm (curvature S (B t) x) ≤ M ∧ ‖covDivCurvature S (B t) x‖ ≤ N := by
  obtain ⟨hFc, hDc, _⟩ := continuousOn_curvatureJetNorms_of_isYMFlowOn S hT hB
  obtain ⟨hF, hD, _⟩ := curvatureJet_norm_le_iSup_of_isYMFlowOn S hT hB
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hFc
  obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hDc
  have hBndF (t : ℝ) (ht : t ∈ Icc 0 T) (x : Torus2) :
      ‖curvature S (B t) x 0 1‖ ≤ M :=
    (hF t ht x).trans ((Real.le_norm_self _).trans (hM t ht))
  have hBndD (t : ℝ) (ht : t ∈ Icc 0 T) (x : Torus2) (i : Fin 2) :
      ‖covD S.bracket (B t) i (fun z => curvature S (B t) z 0 1) x‖ ≤ N :=
    (hD t ht x 0 1 i).trans ((Real.le_norm_self _).trans (hN t ht))
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hBndF 0 ⟨le_rfl, hT.le⟩ 0)
  have hN₀ : 0 ≤ N := (norm_nonneg _).trans (hBndD 0 ⟨le_rfl, hT.le⟩ 0 0)
  refine ⟨M, 2 * N, hM₀, by positivity, fun t ht x => ⟨?_, ?_⟩⟩
  · rw [twoFormNorm_curvature_eq_norm]
    exact hBndF t ht x
  · rw [Proofs.norm_covDivCurvature_eq_norm_covariantGradient_curvature01]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have ha := pow_le_pow_left₀ (norm_nonneg _) (hBndD t ht x 0) 2
    have hb := pow_le_pow_left₀ (norm_nonneg _) (hBndD t ht x 1) 2
    change ‖covD S.bracket (B t) 0 (fun z => curvature S (B t) z 0 1) x‖ ^ 2 +
      ‖covD S.bracket (B t) 1 (fun z => curvature S (B t) z 0 1) x‖ ^ 2 ≤ (2 * N) ^ 2
    nlinarith only [ha, hb, sq_nonneg N]

/-- The curvature-coupled propagation exists and is unique for a smooth
closed-slab background. The negative trace and weighted curvature bounds
follow from the given background. -/
theorem existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc
    (S : YMHSetting n 𝔤 V) {κ T : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    (hT : 0 < T) (hT₁ : T ≤ 1) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B) {u₀ : TestDual (OneFormVal 𝔤)}
    (hu₀ : u₀ ∈ negHolderSpace (-κ)) :
    (∃ v, IsCovHeatPropagationCurv S S.bracket κ T B u₀ v) ∧
      ∀ v w, IsCovHeatPropagationCurv S S.bracket κ T B u₀ v →
        IsCovHeatPropagationCurv S S.bracket κ T B u₀ w → ∀ t ∈ Ioc 0 T, v t = w t := by
  have hBpos : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (prod_mono_left Ioc_subset_Icc_self),
      fun t ht => hB.2 t (interior_mono Ioc_subset_Icc_self ht)⟩
  obtain ⟨M, N, _, _, hBounds⟩ := exists_uniform_curvature_covDiv_bounds_of_isYMFlowOn_Icc S hT hB
  obtain ⟨W, hW, hRep⟩ := exists_contNegHolderOn_of_contDiffOn_torusLift (neg_neg_of_pos hκ) hB.1
  refine existsUnique_isCovHeatPropagationCurv_of_roughEvolution S hκ hκ' hT hBpos
    ⟨W, hW, fun t ht => hRep t (Ioc_subset_Icc_self ht)⟩ ⟨M, ?_⟩ ⟨N, ?_⟩ hu₀
  · intro t ht x
    have hf : 0 ≤ twoFormNorm (curvature S (B t) x) := Real.sqrt_nonneg _
    refine (mul_le_mul_of_nonneg_right (Real.rpow_le_one ht.1.le (ht.2.trans hT₁)
      (by positivity)) hf).trans ?_
    simpa only [one_mul] using (hBounds t (Ioc_subset_Icc_self ht) x).1
  · intro t ht x
    refine (mul_le_mul_of_nonneg_right (Real.rpow_le_one ht.1.le (ht.2.trans hT₁)
      (by positivity)) (norm_nonneg _)).trans ?_
    simpa only [one_mul] using (hBounds t (Ioc_subset_Icc_self ht) x).2

/-- The order-two norm bound of the datum holds for its unique linear
propagation on the prescribed slab. -/
theorem covariantHeatJetOrderTwoNormCurv_eq_of_isCovHeatPropagationCurv
    (S : YMHSetting n 𝔤 V) {κ α T : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    (hT : 0 < T) (hT₁ : T ≤ 1) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B) {u₀ : TestDual (OneFormVal 𝔤)}
    (hu₀ : u₀ ∈ negHolderSpace (-κ)) {v : ℝ → Torus2 → OneFormVal 𝔤}
    (hv : IsCovHeatPropagationCurv S S.bracket κ T B u₀ v) :
    covariantHeatJetOrderTwoNormCurv S κ α T B u₀ = covariantHeatJetOrderTwoNormOf S α T B v := by
  have huniq := (existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc
    S hκ hκ' hT hT₁ hB hu₀).2
  unfold covariantHeatJetOrderTwoNormCurv
  refine le_antisymm (iInf_le_of_le v (iInf_le_of_le hv le_rfl)) ?_
  refine le_iInf fun w => le_iInf fun hw => ?_
  exact (covariantHeatJetOrderTwoNormOf_congr_Ioc S (huniq v w hv hw)).le

private theorem weighted_norm_le_two_mul_of_sub {E : Type*} [NormedAddCommGroup E]
    (a b : E) {w K : ℝ} (hw : 0 ≤ w) (hb : w * ‖b‖ ≤ K) (hr : w * ‖a - b‖ ≤ K) :
    w * ‖a‖ ≤ 2 * K := calc
  _ ≤ w * (‖a - b‖ + ‖b‖) :=
    mul_le_mul_of_nonneg_left (by simpa only [sub_add_cancel] using norm_add_le (a - b) b) hw
  _ ≤ _ := by rw [mul_add, two_mul]; exact add_le_add hr hb

local notation "GaugeMatrixDerivWithinAt" =>
  @HasDerivWithinAt ℝ _ (GaugeMatrixSpace _)
    Matrix.linftyOpNormedAddCommGroup.toAddCommGroup Matrix.linftyOpNormedSpace.toModule
    (@UniformSpace.toTopologicalSpace _
      Matrix.linftyOpNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace) _

namespace YMHSetting

/-- Internal (#100; H7 measurable preparation). Retain the flat mild history and its perturbation
trace alongside the gauge velocity and estimates on the admissible horizon. -/
theorem exists_rough_yangMills_on_admissible_horizon_with_gauge_velocity_and_flatMildJet_internal
    (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) :
    ∃ c₀ Cstar Cenergy : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 ≤ Cstar ∧ 0 ≤ Cenergy ∧
    ∀ {T : ℝ} (hT : 0 < T), T ≤ 1 →
    ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) B →
    ∀ {u₀ : TestDual (OneFormVal 𝔤)}, u₀ ∈ negHolderSpace (-κ) →
    ∀ {C₀ K : ℝ}, 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ → 1 ≤ K →
    covariantHeatJetOrderTwoNormCurv S κ (-κ) T B u₀ ≤ ENNReal.ofReal K →
    (gronwallPertLoss S C₀ T B 2).toReal * T ^ ((1 - κ) / 2) * K ≤ c₀ →
    ∃ v : ℝ → Torus2 → OneFormVal 𝔤, ∃ u : ℝ → C(Torus2, OneFormVal 𝔤),
    ∃ g : ℝ → Torus2 → S.G, ∃ B₀ : C(Torus2, OneFormVal 𝔤),
    ∃ Z : ℝ → TestDual (OneFormVal 𝔤),
    ∃ W : ℝ → TestDual (OneFormVal 𝔤),
      let B_g (t : ℝ) := S.matrixGaugeActionConn (g t) (B t + ⇑(u t))
      HasBackgroundRoughFlatMildJet_internal S κ T hT B u₀ (fun t => u t) ∧
      IsContNegHolderOn (-κ) (Icc 0 T) W ∧ W 0 = u₀ ∧
      (∀ t ∈ Ioc 0 T, IsRepresentedBy (W t) (u t)) ∧
      IsCovHeatPropagationCurv S S.bracket κ T B u₀ v ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
        (Ioc 0 T ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1) (torusProj z.2))
        (Ioc 0 T ×ˢ univ) ∧
      (∀ x, g T x = 1) ∧
      (∀ t ∈ Ioc 0 T, ∀ x, GaugeMatrixDerivWithinAt (fun s => S.matrixOf (g s x))
        (S.matrixOf (g t x) * S.ι (backgroundCovDivergence S (B t) (u t) x)) (Ioc 0 T) t) ∧
      (∀ t ∈ Icc 0 T, IsHolderGauge S (1 - κ) (g t)) ∧
      (∀ t ∈ Icc 0 T, Tendsto
        (fun s => holderNormLtOne (1 - κ) (gaugeMatrix S (g s) - gaugeMatrix S (g t)))
        (𝓝[Icc 0 T] t) (𝓝 0)) ∧
      IsYMFlowOn S (Ioc 0 T) B_g ∧ ⇑B₀ = B 0 ∧ IsContNegHolderOn (-κ) (Icc 0 T) Z ∧
      IsGaugeActionConn S κ (g 0) (torusContinuousTestDual B₀ + u₀) (Z 0) ∧
      (∀ t ∈ Ioc 0 T, IsRepresentedBy (Z t) (B_g t)) ∧
      (∃ Y : ℝ → TestDual (OneFormVal 𝔤), IsContNegHolderOn (-κ) (Icc 0 T) Y ∧
        Y 0 = torusContinuousTestDual B₀ + u₀ ∧
        ∀ t ∈ Ioc 0 T, IsRepresentedBy (Y t) (B t + ⇑(u t))) ∧
      (∀ t ∈ Ioc 0 T, ∀ x : Torus2,
        t ^ (κ / 2) * ‖u t x‖ ≤ 2 * K ∧
        (∀ i j : Fin 2,
          t ^ ((1 + κ) / 2) * ‖covD S.bracket (B t) i (fun y => u t y j) x‖ ≤ 2 * K) ∧
        ∀ i j k : Fin 2, t ^ ((2 + κ) / 2) * ‖covD S.bracket (B t) i
          (covD S.bracket (B t) j (fun y => u t y k)) x‖ ≤ 2 * K) ∧
      (∀ t ∈ Ioc 0 T, ∀ x : Torus2,
        let R := 12 * (Cstar * (gronwallPertLoss S C₀ T B 2).toReal) *
          t ^ ((1 - κ) / 2) * K ^ 2
        t ^ (κ / 2) * ‖u t x - v t x‖ ≤ R ∧
        t ^ ((1 + κ) / 2) *
          ‖covariantGradientOneForm S.bracket (B t) (fun y => u t y - v t y) x‖ ≤ R ∧
        t ^ (κ / 2) * (t *
          ‖covariantHessianOneForm S.bracket (B t) (fun y => u t y - v t y) x‖) ≤ R) ∧
      (∀ t₀ ∈ Ioc 0 T,
        covariantHeatJetOrderTwoNormOf S (-κ) t₀ B (fun s x => u s x - v s x) ≤
          ENNReal.ofReal (48 * (Cstar * (gronwallPertLoss S C₀ T B 2).toReal) *
            t₀ ^ ((1 - κ) / 2) * K ^ 2)) ∧
      (∀ t ∈ Ioc 0 T,
        let C := ‖S.bracket.toContinuousBilinearMap‖
        let e₀ := (2 + C) * ((2 * K) * t ^ (-((1 + κ) / 2)))
        let e₁ := 2 * ((2 + 4 * C + C ^ 2) * ((2 * K) * t ^ (-((2 + κ) / 2))))
        let e₂ := 2 * (C * ((2 * K) * t ^ (-(κ / 2))))
        let F₀ (x : Torus2) := curvature S (B t) x 0 1
        let F₁ (x : Torus2) := curvature S (B_g t) x 0 1
        let D₀ := covariantGradient S.bracket (B t) F₀
        let D₁ := covariantGradient S.bracket (B_g t) F₁
        (∀ x, ‖F₁ x‖ ≤ ‖F₀ x‖ + e₀ ∧ ‖D₁ x‖ ≤ ‖D₀ x‖ + e₁ + e₂ * ‖F₀ x‖) ∧
        ∀ p : ℝ≥0∞, 1 ≤ p →
          let vₚ := eLpNorm (fun _ : Torus2 => (1 : ℝ)) p volume
          eLpNorm F₁ p volume ≤ eLpNorm F₀ p volume + ENNReal.ofReal e₀ * vₚ ∧
          eLpNorm D₁ p volume ≤ eLpNorm D₀ p volume +
            ENNReal.ofReal e₁ * vₚ + ENNReal.ofReal e₂ * eLpNorm F₀ p volume) ∧
      (∀ t ∈ Ioc 0 T, ∀ p : ℝ≥0∞, 1 ≤ p →
        let C := ‖S.bracket.toContinuousBilinearMap‖
        let d₁ := (2 + 4 * C + C ^ 2) * ((2 * K) * t ^ (-((2 + κ) / 2)))
        let d₂ := C * ((2 * K) * t ^ (-(κ / 2)))
        let F₀ (x : Torus2) := curvature S (B t) x 0 1
        let F₁ (x : Torus2) := curvature S (B_g t) x 0 1
        ∑ i : Fin 2, eLpNorm (covD S.bracket (B_g t) i F₁) p volume ≤
          (∑ i : Fin 2, eLpNorm (covD S.bracket (B t) i F₀) p volume) +
            2 * (ENNReal.ofReal d₁ * eLpNorm (fun _ : Torus2 => (1 : ℝ)) p volume +
              ENNReal.ofReal d₂ * eLpNorm F₀ p volume)) ∧
      ∀ t ∈ Ioc 0 T,
        let F (x : Torus2) := curvature S (B t) x 0 1
        let L := covariantCurl S (B t) (v t)
        let Q (x : Torus2) := S.bracket (v t x 0) (v t x 1)
        let U (s : ℝ) := covariantGradient S.bracket (B s) (fun y => curvature S (B s) y 0 1)
        |(∫ x, ‖curvature S (B_g t) x 0 1‖ ^ 2) - (∫ x, ‖F x‖ ^ 2) -
            (∫ x, ‖L x‖ ^ 2) - 2 * (∫ x, inner ℝ (F x) (L x + Q x))| ≤
          Cenergy * (gronwallPertLoss S C₀ T B 3).toReal *
            (K ^ 2 * t ^ (-κ) * Real.sqrt (∫ s in 0..t, ∫ x, ‖U s x‖ ^ 2) +
              K ^ 3 * t ^ (-(1 + 3 * κ) / 2) +
              K ^ 3 * t ^ ((1 - 3 * κ) / 2) * Real.sqrt (∫ x, ‖F x‖ ^ 2)) := by
  obtain ⟨Cstar, hCstar, hSolve⟩ :=
    S.exists_rough_yangMills_with_curvature_bounds_on_prescribed_horizon_with_flatMildJet_internal
      hκ hκ'
  obtain ⟨Cenergy, hCe, hEnergy⟩ :=
    exists_constant_abs_integral_curvature_energy_error_gauge_le S
      (hκ'.trans (by norm_num)) hCstar
  let c₀ := (1 / 10000 : ℝ) / (Cstar + 1)
  have hc₀ : 0 < c₀ := div_pos (by norm_num) (by positivity)
  have hc₀₁ : c₀ ≤ 1 := (div_le_iff₀ (by positivity : 0 < Cstar + 1)).2 (by linarith)
  refine ⟨c₀, Cstar, Cenergy, hc₀, hc₀₁, hCstar, hCe, ?_⟩
  intro T hT hT₁ B hB u₀ hu₀ C₀ K hC₀ hK hNorm hSmall
  have hBpos : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (prod_mono_left Ioc_subset_Icc_self),
      fun t ht => hB.2 t (interior_mono Ioc_subset_Icc_self ht)⟩
  obtain ⟨q, hq⟩ := (existsUnique_isCovHeatKernelCurv_of_liftedEvolution S hT hBpos).1
  obtain ⟨v, hv⟩ := (existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc
    S hκ hκ' hT hT₁ hB hu₀).1
  rw [covariantHeatJetOrderTwoNormCurv_eq_of_isCovHeatPropagationCurv
    S hκ hκ' hT hT₁ hB hu₀ hv] at hNorm
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hJets := weighted_linear_jets_le_of_covariantHeatJetOrderTwoNormOf_le
    S hκ.le hT₁ hK₀.le hNorm
  have hSmall' : (Cstar + 1) * (gronwallPertLoss S C₀ T B 2).toReal *
      T ^ ((1 - κ) / 2) * K ≤ 1 / 10000 := by
    have h := (le_div_iff₀ (by positivity : 0 < Cstar + 1)).1 hSmall
    calc
      _ = ((gronwallPertLoss S C₀ T B 2).toReal * T ^ ((1 - κ) / 2) * K) * (Cstar + 1) := by
        ring
      _ ≤ _ := h
  obtain ⟨u, W, G, g, B₀, Z, hFlat, hu, hW, hW₀, hG, hInt, hForce, hMild, hRem, hg, hEnd,
    hODE, hHolder, hCont, hYM, hDeriv, hB₀, hZ, hGauge, hRep, hCurv⟩ :=
    hSolve hT hT₁ hB hq hu₀ hv hC₀ hK₀
      (fun t ht x => (hJets t ht x).1) (fun t ht x => (hJets t ht x).2.1)
      (fun t ht x => (hJets t ht x).2.2) hSmall'
  have hC₀pos : 0 ≤ C₀ :=
    (show 0 ≤ 108 * ‖S.bracket.toContinuousBilinearMap‖ by positivity).trans hC₀
  have hU : ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ (κ / 2) * ‖u t x‖ ≤ 2 * K ∧
      (∀ i j : Fin 2,
        t ^ ((1 + κ) / 2) * ‖covD S.bracket (B t) i (fun y => u t y j) x‖ ≤ 2 * K) ∧
      ∀ i j k : Fin 2, t ^ ((2 + κ) / 2) * ‖covD S.bracket (B t) i
        (covD S.bracket (B t) j (fun y => u t y k)) x‖ ≤ 2 * K := by
    intro t ht x
    have htpos : 0 < t := ht.1
    have hB₂ : ContDiff ℝ 2 (B t ∘ torusProj) :=
      (contDiff_torusLift_slice hB.1 (Ioc_subset_Icc_self ht)).of_le (by simp)
    have hU₂ : ContDiff ℝ 2 (u t ∘ torusProj) := (hMild t ht).2.1
    have hV₂ : ContDiff ℝ 2 (v t ∘ torusProj) :=
      (contDiff_torusLift_slice hv.1.1 ht).of_le (by simp)
    let m := (gronwallPertLoss S C₀ T B 2).toReal
    let w := t ^ ((1 - κ) / 2)
    let R := 12 * (Cstar * m) * w * K ^ 2
    have hw : w ≤ T ^ ((1 - κ) / 2) := Real.rpow_le_rpow htpos.le ht.2 (by linarith)
    have hm : 0 ≤ m := ENNReal.toReal_nonneg
    have hScaled : Cstar * m * w * K ≤ 1 / 10000 := calc
      _ ≤ (Cstar + 1) * m * T ^ ((1 - κ) / 2) * K := by
        gcongr
        linarith
      _ ≤ _ := hSmall'
    have hRK : R ≤ K := calc
      R = 12 * (Cstar * m * w * K) * K := by dsimp only [R]; ring
      _ ≤ 12 * (1 / 10000) * K := by gcongr
      _ ≤ _ := by linarith
    refine ⟨weighted_norm_le_two_mul_of_sub (u t x) (v t x) (Real.rpow_nonneg htpos.le _)
      (hJets t ht x).1 ((hRem t ht x).1.trans hRK), ?_, ?_⟩
    · intro i j
      let D := covariantGradientOneForm S.bracket (B t) (u t) x
      have hSub := (hRem t ht x).2.1
      rw [covariantGradientOneForm_sub_of_contDiff S.bracket (B t)
        (hU₂.of_le (by simp)) (hV₂.of_le (by simp))] at hSub
      change t ^ ((1 + κ) / 2) * ‖D j i‖ ≤ 2 * K
      exact (mul_le_mul_of_nonneg_left
        ((PiLp.norm_apply_le (D j) i).trans (PiLp.norm_apply_le D j))
        (Real.rpow_nonneg htpos.le _)).trans
          (weighted_norm_le_two_mul_of_sub _ _ (Real.rpow_nonneg htpos.le _)
            (hJets t ht x).2.1 (hSub.trans hRK))
    · intro i j k
      let H := covariantHessianOneForm S.bracket (B t) (u t) x
      have hSub := (hRem t ht x).2.2
      have hPow : t ^ (1 + κ / 2) = t ^ (κ / 2) * t := by
        rw [add_comm 1, Real.rpow_add htpos, Real.rpow_one]
      rw [covariantHessianOneForm_sub_of_contDiff S.bracket (hB₂.of_le (by simp)) hU₂ hV₂,
        ← mul_assoc, ← hPow] at hSub
      change t ^ ((2 + κ) / 2) * ‖H k j i‖ ≤ 2 * K
      rw [show (2 + κ) / 2 = 1 + κ / 2 by ring]
      exact (mul_le_mul_of_nonneg_left
        (((PiLp.norm_apply_le (H k j) i).trans (PiLp.norm_apply_le (H k) j)).trans
          (PiLp.norm_apply_le H k)) (Real.rpow_nonneg htpos.le _)).trans
            (weighted_norm_le_two_mul_of_sub _ _ (Real.rpow_nonneg htpos.le _)
              (hJets t ht x).2.2 (hSub.trans hRK))
  have hTrace : ∃ Y : ℝ → TestDual (OneFormVal 𝔤), IsContNegHolderOn (-κ) (Icc 0 T) Y ∧
      Y 0 = torusContinuousTestDual B₀ + u₀ ∧
      ∀ t ∈ Ioc 0 T, IsRepresentedBy (Y t) (B t + ⇑(u t)) := by
    obtain ⟨Y, hY, hY₀, hRepY⟩ := YMHSetting.exists_backgroundSum_negHolderTrace hT hκ hB.1 hu
      hB₀ hW (fun t ht => (hMild t ht).1)
    refine ⟨Y, hY, ?_, hRepY⟩
    rw [hY₀, hW₀, add_comm]
  refine ⟨v, u, g, B₀, Z, W, hFlat, hW, hW₀, (fun t ht => (hMild t ht).1), hv, hu, hg, hEnd,
    hODE, hHolder, hCont, hYM, hB₀, hZ, hGauge, hRep, hTrace, hU, hRem, ?_, hCurv, ?_, ?_⟩
  · intro t₀ ht₀
    have ht₀pos : 0 < t₀ := ht₀.1
    let R (s : ℝ) := 12 * (Cstar * (gronwallPertLoss S C₀ T B 2).toReal) *
      s ^ ((1 - κ) / 2) * K ^ 2
    have hR₀ : 0 ≤ R t₀ := by positivity
    have hR (s : ℝ) (hs : s ∈ Ioc 0 t₀) : R s ≤ R t₀ := by
      have h := Real.rpow_le_rpow hs.1.le hs.2 (show 0 ≤ (1 - κ) / 2 by linarith)
      dsimp only [R]
      gcongr
    have hJetsR (s : ℝ) (hs : s ∈ Ioc 0 t₀) (x : Torus2) :=
      hRem s (Ioc_subset_Ioc_right ht₀.2 hs) x
    have h := covariantHeatJetOrderTwoNormOf_le_of_weighted_jets S hR₀ (B := B)
      (κ := κ) (v := fun s x => u s x - v s x) (fun s hs x => by
        obtain ⟨h₀, h₁, h₂⟩ := hJetsR s hs x
        refine ⟨h₀.trans (hR s hs), h₁.trans (hR s hs), ?_⟩
        rw [Real.rpow_add hs.1, Real.rpow_one, mul_comm s, mul_assoc]
        exact h₂.trans (hR s hs))
    refine h.trans_eq (congrArg ENNReal.ofReal ?_)
    dsimp only [R]
    ring
  · intro t ht p hp
    have hκ₁ : κ < 1 := hκ'.trans (by norm_num)
    have hB₂ : ContDiff ℝ 2 (B t ∘ torusProj) :=
      (contDiff_torusLift_slice hB.1 (Ioc_subset_Icc_self ht)).of_le (by simp)
    have hU₂ : ContDiff ℝ 2 (u t ∘ torusProj) := (hMild t ht).2.1
    have hG : IsSmoothGauge S (g t) :=
      contDiff_torus_slice (f := fun s => gaugeMatrix S (g s)) hg ht
    have hM : ContDiff ℝ 2 (S.matrixGaugeActionConn (g t) (B t + ⇑(u t)) ∘ torusProj) :=
      (contDiff_torusLift_slice
        (f := fun s => S.matrixGaugeActionConn (g s) (B s + ⇑(u s))) hYM.1 ht).of_le (by simp)
    exact sum_eLpNorm_covariantCurvatureDirections_le_of_weighted_jets S hB₂ hU₂ hG hM ht.1
      (by positivity) (two_mul_roughSize_rpow_le_one S hκ₁ hCstar hC₀pos hK₀.le hT hB hSmall' ht)
      (fun x => (hU t ht x).1) (fun x => (hU t ht x).2.1) (fun x => (hU t ht x).2.2) hp
  · intro t ht
    have hUs : ContDiff ℝ 1 (u t ∘ torusProj) := ((hMild t ht).2.1).of_le (by simp)
    have hVs : ContDiff ℝ 1 (v t ∘ torusProj) :=
      (contDiff_torusLift_slice hv.1.1 ht).of_le (by simp)
    have hGs : IsSmoothGauge S (g t) :=
      contDiff_torus_slice (f := fun s => gaugeMatrix S (g s)) hg ht
    exact hEnergy ht hC₀pos hK₀.le hB hUs hVs hGs hSmall'
      (fun x => (hJets t ht x).1) (fun x => (hJets t ht x).2.1)
      (fun x => (hRem t ht x).1) (fun x => (hRem t ht x).2.1)

end YMHSetting

/-- An order-two covariant Hölder bound on the rough datum gives an
admissible Yang–Mills horizon. The trace, perturbation estimates, spatial
curvature bounds, squared-energy comparison and gauge equation all use the same
flow and gauge. -/
theorem YMHSetting.exists_rough_yangMills_on_admissible_horizon_with_gauge_velocity
    (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) :
    ∃ c₀ Cstar Cenergy : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 ≤ Cstar ∧ 0 ≤ Cenergy ∧
    ∀ {T : ℝ}, 0 < T → T ≤ 1 →
    ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) B →
    ∀ {u₀ : TestDual (OneFormVal 𝔤)}, u₀ ∈ negHolderSpace (-κ) →
    ∀ {C₀ K : ℝ}, 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ → 1 ≤ K →
    covariantHeatJetOrderTwoNormCurv S κ (-κ) T B u₀ ≤ ENNReal.ofReal K →
    (gronwallPertLoss S C₀ T B 2).toReal * T ^ ((1 - κ) / 2) * K ≤ c₀ →
    ∃ v : ℝ → Torus2 → OneFormVal 𝔤, ∃ u : ℝ → C(Torus2, OneFormVal 𝔤),
    ∃ g : ℝ → Torus2 → S.G, ∃ B₀ : C(Torus2, OneFormVal 𝔤),
    ∃ Z : ℝ → TestDual (OneFormVal 𝔤),
      let B_g (t : ℝ) := S.matrixGaugeActionConn (g t) (B t + ⇑(u t))
      IsCovHeatPropagationCurv S S.bracket κ T B u₀ v ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
        (Ioc 0 T ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1) (torusProj z.2))
        (Ioc 0 T ×ˢ univ) ∧
      (∀ x, g T x = 1) ∧
      (∀ t ∈ Ioc 0 T, ∀ x, GaugeMatrixDerivWithinAt (fun s => S.matrixOf (g s x))
        (S.matrixOf (g t x) * S.ι (backgroundCovDivergence S (B t) (u t) x)) (Ioc 0 T) t) ∧
      (∀ t ∈ Icc 0 T, IsHolderGauge S (1 - κ) (g t)) ∧
      (∀ t ∈ Icc 0 T, Tendsto
        (fun s => holderNormLtOne (1 - κ) (gaugeMatrix S (g s) - gaugeMatrix S (g t)))
        (𝓝[Icc 0 T] t) (𝓝 0)) ∧
      IsYMFlowOn S (Ioc 0 T) B_g ∧ ⇑B₀ = B 0 ∧ IsContNegHolderOn (-κ) (Icc 0 T) Z ∧
      IsGaugeActionConn S κ (g 0) (torusContinuousTestDual B₀ + u₀) (Z 0) ∧
      (∀ t ∈ Ioc 0 T, IsRepresentedBy (Z t) (B_g t)) ∧
      (∃ Y : ℝ → TestDual (OneFormVal 𝔤), IsContNegHolderOn (-κ) (Icc 0 T) Y ∧
        Y 0 = torusContinuousTestDual B₀ + u₀ ∧
        ∀ t ∈ Ioc 0 T, IsRepresentedBy (Y t) (B t + ⇑(u t))) ∧
      (∀ t ∈ Ioc 0 T, ∀ x : Torus2,
        t ^ (κ / 2) * ‖u t x‖ ≤ 2 * K ∧
        (∀ i j : Fin 2,
          t ^ ((1 + κ) / 2) * ‖covD S.bracket (B t) i (fun y => u t y j) x‖ ≤ 2 * K) ∧
        ∀ i j k : Fin 2, t ^ ((2 + κ) / 2) * ‖covD S.bracket (B t) i
          (covD S.bracket (B t) j (fun y => u t y k)) x‖ ≤ 2 * K) ∧
      (∀ t ∈ Ioc 0 T, ∀ x : Torus2,
        let R := 12 * (Cstar * (gronwallPertLoss S C₀ T B 2).toReal) *
          t ^ ((1 - κ) / 2) * K ^ 2
        t ^ (κ / 2) * ‖u t x - v t x‖ ≤ R ∧
        t ^ ((1 + κ) / 2) *
          ‖covariantGradientOneForm S.bracket (B t) (fun y => u t y - v t y) x‖ ≤ R ∧
        t ^ (κ / 2) * (t *
          ‖covariantHessianOneForm S.bracket (B t) (fun y => u t y - v t y) x‖) ≤ R) ∧
      (∀ t₀ ∈ Ioc 0 T,
        covariantHeatJetOrderTwoNormOf S (-κ) t₀ B (fun s x => u s x - v s x) ≤
          ENNReal.ofReal (48 * (Cstar * (gronwallPertLoss S C₀ T B 2).toReal) *
            t₀ ^ ((1 - κ) / 2) * K ^ 2)) ∧
      (∀ t ∈ Ioc 0 T,
        let C := ‖S.bracket.toContinuousBilinearMap‖
        let e₀ := (2 + C) * ((2 * K) * t ^ (-((1 + κ) / 2)))
        let e₁ := 2 * ((2 + 4 * C + C ^ 2) * ((2 * K) * t ^ (-((2 + κ) / 2))))
        let e₂ := 2 * (C * ((2 * K) * t ^ (-(κ / 2))))
        let F₀ (x : Torus2) := curvature S (B t) x 0 1
        let F₁ (x : Torus2) := curvature S (B_g t) x 0 1
        let D₀ := covariantGradient S.bracket (B t) F₀
        let D₁ := covariantGradient S.bracket (B_g t) F₁
        (∀ x, ‖F₁ x‖ ≤ ‖F₀ x‖ + e₀ ∧ ‖D₁ x‖ ≤ ‖D₀ x‖ + e₁ + e₂ * ‖F₀ x‖) ∧
        ∀ p : ℝ≥0∞, 1 ≤ p →
          let vₚ := eLpNorm (fun _ : Torus2 => (1 : ℝ)) p volume
          eLpNorm F₁ p volume ≤ eLpNorm F₀ p volume + ENNReal.ofReal e₀ * vₚ ∧
          eLpNorm D₁ p volume ≤ eLpNorm D₀ p volume +
            ENNReal.ofReal e₁ * vₚ + ENNReal.ofReal e₂ * eLpNorm F₀ p volume) ∧
      (∀ t ∈ Ioc 0 T, ∀ p : ℝ≥0∞, 1 ≤ p →
        let C := ‖S.bracket.toContinuousBilinearMap‖
        let d₁ := (2 + 4 * C + C ^ 2) * ((2 * K) * t ^ (-((2 + κ) / 2)))
        let d₂ := C * ((2 * K) * t ^ (-(κ / 2)))
        let F₀ (x : Torus2) := curvature S (B t) x 0 1
        let F₁ (x : Torus2) := curvature S (B_g t) x 0 1
        ∑ i : Fin 2, eLpNorm (covD S.bracket (B_g t) i F₁) p volume ≤
          (∑ i : Fin 2, eLpNorm (covD S.bracket (B t) i F₀) p volume) +
            2 * (ENNReal.ofReal d₁ * eLpNorm (fun _ : Torus2 => (1 : ℝ)) p volume +
              ENNReal.ofReal d₂ * eLpNorm F₀ p volume)) ∧
      ∀ t ∈ Ioc 0 T,
        let F (x : Torus2) := curvature S (B t) x 0 1
        let L := covariantCurl S (B t) (v t)
        let Q (x : Torus2) := S.bracket (v t x 0) (v t x 1)
        let U (s : ℝ) := covariantGradient S.bracket (B s) (fun y => curvature S (B s) y 0 1)
        |(∫ x, ‖curvature S (B_g t) x 0 1‖ ^ 2) - (∫ x, ‖F x‖ ^ 2) -
            (∫ x, ‖L x‖ ^ 2) - 2 * (∫ x, inner ℝ (F x) (L x + Q x))| ≤
          Cenergy * (gronwallPertLoss S C₀ T B 3).toReal *
            (K ^ 2 * t ^ (-κ) * Real.sqrt (∫ s in 0..t, ∫ x, ‖U s x‖ ^ 2) +
              K ^ 3 * t ^ (-(1 + 3 * κ) / 2) +
              K ^ 3 * t ^ ((1 - 3 * κ) / 2) * Real.sqrt (∫ x, ‖F x‖ ^ 2)) := by
  obtain ⟨c₀, Cstar, Cenergy, hc₀, hc₁, hCstar, hCenergy, hSolve⟩ :=
    S.exists_rough_yangMills_on_admissible_horizon_with_gauge_velocity_and_flatMildJet_internal
      hκ hκ'
  refine ⟨c₀, Cstar, Cenergy, hc₀, hc₁, hCstar, hCenergy, ?_⟩
  intro T hT hT₁ B hB u₀ hu₀ C₀ K hC₀ hK hNorm hSmall
  obtain ⟨v, u, g, B₀, Z, W, _, _, _, _, h⟩ := hSolve hT hT₁ hB hu₀ hC₀ hK hNorm hSmall
  exact ⟨v, u, g, B₀, Z, h⟩

/-- The admissible-horizon existence estimate with the original curvature,
energy and trace conclusions. -/
theorem YMHSetting.exists_rough_yangMills_on_admissible_horizon
    (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) :
    ∃ c₀ Cstar Cenergy : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 ≤ Cstar ∧ 0 ≤ Cenergy ∧
    ∀ {T : ℝ}, 0 < T → T ≤ 1 →
    ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) B →
    ∀ {u₀ : TestDual (OneFormVal 𝔤)}, u₀ ∈ negHolderSpace (-κ) →
    ∀ {C₀ K : ℝ}, 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ → 1 ≤ K →
    covariantHeatJetOrderTwoNormCurv S κ (-κ) T B u₀ ≤ ENNReal.ofReal K →
    (gronwallPertLoss S C₀ T B 2).toReal * T ^ ((1 - κ) / 2) * K ≤ c₀ →
    ∃ v : ℝ → Torus2 → OneFormVal 𝔤, ∃ u : ℝ → C(Torus2, OneFormVal 𝔤),
    ∃ g : ℝ → Torus2 → S.G, ∃ B₀ : C(Torus2, OneFormVal 𝔤),
    ∃ Z : ℝ → TestDual (OneFormVal 𝔤),
      let B_g (t : ℝ) := S.matrixGaugeActionConn (g t) (B t + ⇑(u t))
      IsCovHeatPropagationCurv S S.bracket κ T B u₀ v ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
        (Ioc 0 T ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1) (torusProj z.2))
        (Ioc 0 T ×ˢ univ) ∧
      (∀ x, g T x = 1) ∧ (∀ t ∈ Icc 0 T, IsHolderGauge S (1 - κ) (g t)) ∧
      (∀ t ∈ Icc 0 T, Tendsto
        (fun s => holderNormLtOne (1 - κ) (gaugeMatrix S (g s) - gaugeMatrix S (g t)))
        (𝓝[Icc 0 T] t) (𝓝 0)) ∧
      IsYMFlowOn S (Ioc 0 T) B_g ∧ ⇑B₀ = B 0 ∧ IsContNegHolderOn (-κ) (Icc 0 T) Z ∧
      IsGaugeActionConn S κ (g 0) (torusContinuousTestDual B₀ + u₀) (Z 0) ∧
      (∀ t ∈ Ioc 0 T, IsRepresentedBy (Z t) (B_g t)) ∧
      (∀ t ∈ Ioc 0 T, ∀ x : Torus2,
        let R := 12 * (Cstar * (gronwallPertLoss S C₀ T B 2).toReal) *
          t ^ ((1 - κ) / 2) * K ^ 2
        t ^ (κ / 2) * ‖u t x - v t x‖ ≤ R ∧
        t ^ ((1 + κ) / 2) *
          ‖covariantGradientOneForm S.bracket (B t) (fun y => u t y - v t y) x‖ ≤ R ∧
        t ^ (κ / 2) * (t *
          ‖covariantHessianOneForm S.bracket (B t) (fun y => u t y - v t y) x‖) ≤ R) ∧
      (∀ t₀ ∈ Ioc 0 T,
        covariantHeatJetOrderTwoNormOf S (-κ) t₀ B (fun s x => u s x - v s x) ≤
          ENNReal.ofReal (48 * (Cstar * (gronwallPertLoss S C₀ T B 2).toReal) *
            t₀ ^ ((1 - κ) / 2) * K ^ 2)) ∧
      (∀ t ∈ Ioc 0 T,
        let C := ‖S.bracket.toContinuousBilinearMap‖
        let e₀ := (2 + C) * ((2 * K) * t ^ (-((1 + κ) / 2)))
        let e₁ := 2 * ((2 + 4 * C + C ^ 2) * ((2 * K) * t ^ (-((2 + κ) / 2))))
        let e₂ := 2 * (C * ((2 * K) * t ^ (-(κ / 2))))
        let F₀ (x : Torus2) := curvature S (B t) x 0 1
        let F₁ (x : Torus2) := curvature S (B_g t) x 0 1
        let D₀ := covariantGradient S.bracket (B t) F₀
        let D₁ := covariantGradient S.bracket (B_g t) F₁
        (∀ x, ‖F₁ x‖ ≤ ‖F₀ x‖ + e₀ ∧ ‖D₁ x‖ ≤ ‖D₀ x‖ + e₁ + e₂ * ‖F₀ x‖) ∧
        ∀ p : ℝ≥0∞, 1 ≤ p →
          let vₚ := eLpNorm (fun _ : Torus2 => (1 : ℝ)) p volume
          eLpNorm F₁ p volume ≤ eLpNorm F₀ p volume + ENNReal.ofReal e₀ * vₚ ∧
          eLpNorm D₁ p volume ≤ eLpNorm D₀ p volume +
            ENNReal.ofReal e₁ * vₚ + ENNReal.ofReal e₂ * eLpNorm F₀ p volume) ∧
      (∀ t ∈ Ioc 0 T, ∀ p : ℝ≥0∞, 1 ≤ p →
        let C := ‖S.bracket.toContinuousBilinearMap‖
        let d₁ := (2 + 4 * C + C ^ 2) * ((2 * K) * t ^ (-((2 + κ) / 2)))
        let d₂ := C * ((2 * K) * t ^ (-(κ / 2)))
        let F₀ (x : Torus2) := curvature S (B t) x 0 1
        let F₁ (x : Torus2) := curvature S (B_g t) x 0 1
        ∑ i : Fin 2, eLpNorm (covD S.bracket (B_g t) i F₁) p volume ≤
          (∑ i : Fin 2, eLpNorm (covD S.bracket (B t) i F₀) p volume) +
            2 * (ENNReal.ofReal d₁ * eLpNorm (fun _ : Torus2 => (1 : ℝ)) p volume +
              ENNReal.ofReal d₂ * eLpNorm F₀ p volume)) ∧
      ∀ t ∈ Ioc 0 T,
        let F (x : Torus2) := curvature S (B t) x 0 1
        let L := covariantCurl S (B t) (v t)
        let Q (x : Torus2) := S.bracket (v t x 0) (v t x 1)
        let U (s : ℝ) := covariantGradient S.bracket (B s) (fun y => curvature S (B s) y 0 1)
        |(∫ x, ‖curvature S (B_g t) x 0 1‖ ^ 2) - (∫ x, ‖F x‖ ^ 2) -
            (∫ x, ‖L x‖ ^ 2) - 2 * (∫ x, inner ℝ (F x) (L x + Q x))| ≤
          Cenergy * (gronwallPertLoss S C₀ T B 3).toReal *
            (K ^ 2 * t ^ (-κ) * Real.sqrt (∫ s in 0..t, ∫ x, ‖U s x‖ ^ 2) +
              K ^ 3 * t ^ (-(1 + 3 * κ) / 2) +
              K ^ 3 * t ^ ((1 - 3 * κ) / 2) * Real.sqrt (∫ x, ‖F x‖ ^ 2)) := by
  obtain ⟨c₀, Cstar, Cenergy, hc₀, hc₁, hCstar, hCenergy, hSolve⟩ :=
    S.exists_rough_yangMills_on_admissible_horizon_with_gauge_velocity hκ hκ'
  refine ⟨c₀, Cstar, Cenergy, hc₀, hc₁, hCstar, hCenergy, ?_⟩
  intro T hT hT₁ B hB u₀ hu₀ C₀ K hC₀ hK hNorm hSmall
  obtain ⟨v, u, g, B₀, Z, hv, hu, hg, hEnd, _hVelocity, hHolder, hCont, hYM, hB₀, hZ,
    hGauge, hRep, _hTrace, _hJets, hRem, hRemNorm, hCurv, hDirs, hEnergy⟩ :=
    hSolve hT hT₁ hB hu₀ hC₀ hK hNorm hSmall
  exact ⟨v, u, g, B₀, Z, hv, hu, hg, hEnd, hHolder, hCont, hYM, hB₀, hZ,
    hGauge, hRep, hRem, hRemNorm, hCurv, hDirs, hEnergy⟩

end YangMillsGlobal

end
