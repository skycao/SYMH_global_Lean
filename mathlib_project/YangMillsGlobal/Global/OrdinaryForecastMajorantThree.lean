/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryForecastMajorantTwo
public import YangMillsGlobal.Global.OrdinaryPreparationSelection
import YangMillsGlobal.Global.OrdinaryForecastMajorant
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import YangMillsGlobal.Deterministic.HiggsEvolution
import YangMillsGlobal.Deterministic.SystemShortTimeRegularity
import YangMillsGlobal.Frozen.Section5.DeterministicSystemExistence
import YangMillsGlobal.Frozen.Section5.DeterministicSystemUniqueness
import YangMillsGlobal.Frozen.Section5.DeterministicSmallness
import YangMillsGlobal.Gauge.HiggsActionLimit
import YangMillsGlobal.Gauge.MatrixRepresentation
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Global.AdmissibleRestartHiggs
import YangMillsGlobal.Global.AdmissibleRestartSmallness
import YangMillsGlobal.Global.AdmissibleRoughLoss
import YangMillsGlobal.Global.MeasurableDeterministicPairGraph
import YangMillsGlobal.Global.MeasurableKernels
import YangMillsGlobal.Global.MeasurableOrdinaryPreparation
import YangMillsGlobal.Global.MeasurableSmoothFlow
import YangMillsGlobal.Global.MeasurableTerminalGauge
import YangMillsGlobal.Global.OrdinaryRestartMeasurability
import YangMillsGlobal.Heat.CovariantHolderNormBounds
import YangMillsGlobal.Heat.BackwardRegularity
import YangMillsGlobal.Heat.CovariantRoughPropagation
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvaturePropagationKernelPairing
import YangMillsGlobal.Heat.HigherCurvatureKernelGradients
import YangMillsGlobal.Heat.IteratedCovariantKernelGradients
import YangMillsGlobal.Heat.KernelCurvGeneralExistence
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.RoughPropagation
import YangMillsGlobal.InvNorm.GaugeInvNormWitnessExistence
import YangMillsGlobal.InvNorm.GaugeInvariance
import YangMillsGlobal.InvNorm.RelativeGaugeDeTurck
import YangMillsGlobal.InvNorm.RelativeGaugeTemporal
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.Gauge.ChartUniqueness
import YangMillsGlobal.YMFlow.GlobalSmooth
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureBounds
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison
import YangMillsGlobal.YMFlow.RoughBackgroundHeatComparisonInternal
import YangMillsGlobal.YMFlow.RoughBackgroundHeatLpBounds
import YangMillsGlobal.YMFlow.RoughBackgroundInitialClass
import YangMillsGlobal.YMFlow.RoughBackgroundLinearJetBounds
import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon
import YangMillsGlobal.YMFlow.RoughBackgroundSameGaugeComparison
import YangMillsGlobal.YMFlow.RoughBackgroundSameGaugeComparisonTwo
import YangMillsGlobal.YMFlow.SmoothUniqueness
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Uniform rough-jump and preparation parameters for the ordinary forecast -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal NNReal Interval Matrix.Norms.Elementwise Topology

namespace YangMillsGlobal

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

/-- Internal (#100; C7). The rough-jump square estimate at a specified Grönwall parameter,
with an ε ceiling uniform in the rough witness coefficient. -/
@[expose] def roughJumpForecastSquare_at_internal (S : YMHSetting n 𝔤 V)
    (C₀ ϰ a γ₀ : ℝ) : Prop :=
  let κ := kappaOf ϰ
  let α := deltaLossOf ϰ
  ∃ ε₀ > (0 : ℝ), ∀ Krough > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ ε ∈ Ioc 0 ε₀, ∀ δcap > (0 : ℝ),
      ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Noise),
      IsCylindricalWiener 𝓕 P W →
      ∀ χ ∈ dyadicCutoffClass, ∀ ρ ∈ mollifierClass,
      ∀ (T t s : ℝ) (z : Split 𝔤 V) (L Lnext : ℕ) (d : Prepared S)
        (A : Torus2 → Conn) (Hnext : Torus2 → V) (Bext Bp : ℝ → Torus2 → Conn),
      T ∈ Ioc 0 (1 / 128) → t ∈ Ioc 0 (1 / 128) → s ∈ Icc 0 (T / 2) →
      T ≤ (capOf S ε δcap (rOf ϰ) γ₀ z.Aplus z.Hplus L : ℝ) →
      t ≤ (capOf S ε δcap (rOf ϰ) γ₀ A Hnext Lnext : ℝ) →
      IsLAdmissible S ϰ a ε δcap γ₀ L z →
      IsCapPreparation S C₀ ϰ (Real.toNNReal T) z d Bext →
      HasIterationWitness S C₀ ϰ a Krough T z d →
      IsSmoothYMFlowFrom S A Bp →
      ∀ (U : Ω → TestDual Conn) (u : Ω → ℝ → Torus2 → Conn),
        (∀ᵐ sample ∂P, ∃ (F : ℝ → TestDual Conn) (Z : ℝ → TestDual V),
          IsLinearLimit ϰ (T - s) χ ρ
            (fun r y v x => d.q (s + r) y (s + v) x)
            (fun r y v x => d.p (s + r) y (s + v) x)
            (fun r => W sample (s + r) - W sample s) F Z ∧
          U sample = F (T - s) ∧
          IsCovHeatPropagationCurv S S.bracket κ t Bp (U sample) (u sample)) →
        let f₀ := fun sample => ∫ y, ‖covariantCurl S (Bp t) (u sample t) y‖ ^ 2
        let f₁ := fun sample => ∫ y, ‖covCodiff S.bracket (Bp t) (u sample t) y‖ ^ 2
        let drop := fun (B : ℝ → Torus2 → Conn) (h : ℝ) =>
          ∫ r in (0 : ℝ)..h, ∫ y, ‖covDivCurvature S (B r) y‖ ^ 2
        let jump := ⨆ y, ‖A y - d.B T y‖
        Integrable f₀ P ∧ Integrable f₁ P ∧
          (∫ sample, f₀ sample + f₁ sample ∂P) ≤ C *
            (t⁻¹ + T ^ (-2 * α + 4 / 3) * t ^ (-1 / 3 : ℝ) * drop d.Bplus T +
              T ^ (-2 * α + 1 / 2) * t ^ (-2 * α + 1 / 2) * drop Bp t +
              T ^ (-2 * α + 1 - κ) * t ^ (-1 + κ) * jump ^ 2 +
              T ^ (-2 * α + 1 / 4) * t ^ (-3 / 8 - 2 * κ) * (T + t) ^ (1 / 8 : ℝ) *
                ((L : ℝ) ^ (2 * a) * T ^ (-α) + (L : ℝ) ^ (4 * a)))

/-- Internal (#100; C7). Reduction of the forecast square bound to the deterministic
glued curl-kernel estimate. -/
private theorem forecastSquare_of_gluedCurlSquareAt_internal (S : YMHSetting n 𝔤 V)
    {C₀ ϰ a γ₀ : ℝ} (hϰ : 0 < ϰ) (hκ : kappaOf ϰ < 1 / 8)
    (hSquare : forecastGluedCurlSquareAt_internal S C₀ ϰ a γ₀) :
    roughJumpForecastSquare_at_internal.{uLaw, _, _} S C₀ ϰ a γ₀ := by
  have hκ₀ : 0 < kappaOf ϰ := by unfold kappaOf; positivity
  have hκ₁ : kappaOf ϰ < 1 := hκ.trans (by norm_num)
  obtain ⟨ε₀, hε₀, hBound⟩ := hSquare
  refine ⟨ε₀, hε₀, ?_⟩
  intro Krough hKrough
  obtain ⟨C, hC, hBound⟩ := hBound Krough hKrough
  refine ⟨2 * C, by positivity, ?_⟩
  intro ε hε δcap hδ Ω mΩ P pProb 𝓕 W hW χ hχ ρ hρ T t s z L Lnext d A Hnext Bext Bp
    hT ht hs hcap₀ hcap₁ hAd hPrep hWitness hBp U u hU
  have hsT : s < T := hs.2.trans_lt (half_lt_self hT.1)
  have hFlow := hBp.1.mono (show Icc 0 (s + 2 - T) ⊆ Ici 0 from fun _ h => h.1)
  obtain ⟨qp, hqp⟩ := (Proofs.exists_isCovHeatKernelCurv_and_unique_on_of_smooth_skewAction
    S S.bracket S.inner_bracket_left (hFlow.1.mono (prod_mono_left Ioc_subset_Icc_self))).1
  classical
  have hSlice (b : ℝ) (hb : b ∈ Ioc T (s + 2)) (x : Torus2) :
      ∃ K : Torus2 → Conn →L[ℝ] Conn,
        ∀ y, Tendsto (fun r => qp r y (b - T) x) (𝓝[>] 0) (𝓝 (K y)) := by
    obtain ⟨K, _, hK⟩ := exists_tendsto_isCovHeatKernelCurv_sourceSlice S hFlow hqp
      (sub_pos.mpr hb.1) (sub_le_sub_right hb.2 T) x
    exact ⟨K, hK⟩
  let Kp b x y := if hb : b ∈ Ioc T (s + 2) then (hSlice b hb x).choose y else 0
  have hKp (b : ℝ) (hb : b ∈ Ioc T (s + 2)) (x y : Torus2) :
      Tendsto (fun r => qp r y (b - T) x) (𝓝[>] 0) (𝓝 (Kp b x y)) := by
    simpa only [Kp, dite_eq_left hb] using (hSlice b hb x).choose_spec y
  have hEq := roughJump_forecast_moment_eq_glued_internal S hW hκ₀ hκ₁ hT ht hs.1 hsT
    hPrep.1 hBp hqp hKp hχ hρ U u hU
  have hEst := hBound ε hε δcap hδ T t s z L Lnext d A Hnext Bext Bp hT ht hs
    hcap₀ hcap₁ hAd hPrep hWitness hBp qp hqp Kp hKp
  refine ⟨hEq.1, hEq.2.1, hEq.2.2.trans_le ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hEst (by norm_num)

/-- Internal (#100; C7). The rough-jump square estimate holds above one threshold
depending only on the bracket norm of the setting. -/
theorem roughJumpForecastSquare_at_internal_thm (S : YMHSetting n 𝔤 V)
    {C₀ ϰ a γ₀ : ℝ} (hC₀ : 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    (hϰ : 0 < ϰ) (hκ : kappaOf ϰ < 1 / 8) (ha : 0 < a)
    (hGap : 4 * a + deltaLossOf ϰ / 4 < (1 - kappaOf ϰ) / 2) :
    roughJumpForecastSquare_at_internal.{uLaw, _, _} S C₀ ϰ a γ₀ := by
  exact forecastSquare_of_gluedCurlSquareAt_internal S hϰ hκ
    (forecastGluedCurlSquare_at_internal_thm S hC₀ hϰ hκ ha hGap)

/-- Internal (#100; C7). The rough-jump estimate in the ordinary packet parameter order. -/
theorem roughJumpForecastSquare_uniform_internal_thm (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, ∀ᶠ _γ₁ : ℝ in 𝓝[>] 4,
      ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
        roughJumpForecastSquare_at_internal.{uLaw, _, _} S C₀ ϰ a γ₀ := by
  filter_upwards [eventually_ge_atTop (108 * ‖S.bracket.toContinuousBilinearMap‖)] with C₀ hC₀
  refine Eventually.of_forall fun γ₀ => Eventually.of_forall fun _ => ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 16 by norm_num)] with a ha
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ϰ hϰ
  have hκ : kappaOf ϰ < 1 / 8 :=
    ((pow_le_pow_left₀ hϰ.1.le hϰ.2.le 64 : ϰ ^ (64 : ℕ) ≤ (1 / 2 : ℝ) ^ (64 : ℕ))).trans_lt
      (by norm_num)
  have hα : deltaLossOf ϰ ≤ 1 / 16 :=
    ((pow_le_pow_left₀ hϰ.1.le hϰ.2.le 256 : ϰ ^ (256 : ℕ) ≤ (1 / 2 : ℝ) ^ (256 : ℕ))).trans
      (by norm_num)
  exact roughJumpForecastSquare_at_internal_thm S hC₀ hϰ.1 hκ ha.1
    (by linarith [ha.2])

/-- Internal (#100; C7). A single rough coefficient serves the measurable preparations
for every ε below the chosen ceiling and every cap parameter in `Ioc 0 1`. -/
@[expose] def selectPreparationForIteration_uniform_internal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, ∀ᶠ a : ℝ in 𝓝[>] 0,
    ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ Krough > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ δ ∈ Ioc (0 : ℝ) 1,
    ∃ (d : RestartState S ϰ a ε δ γ₀ → Prepared S)
      (Bext : RestartState S ϰ a ε δ γ₀ → ℝ → Torus2 → Conn),
      MeasurablePreparation S d Bext ∧
      (∀ φ, Measurable[_, borel V] (fun b => (d b).Hrough φ)) ∧
      ∀ b, let T := stateCap S ϰ a ε δ γ₀ b
        IsCapPreparation S C₀ ϰ T b.val.1 (d b) (Bext b) ∧
        PreparedSlabBounds S C₀ ϰ a γ₀ T b.val.1 (d b) ∧
        HasIterationWitness S C₀ ϰ a Krough T b.val.1 (d b)

/-- Internal (#100; C7). Choose the smooth forecast and measure the resulting cap. -/
private theorem measurable_preparation_cap_internal (S : YMHSetting n 𝔤 V)
    {ε δ r γ₀ : ℝ} (hε : 0 ≤ ε) {X : Type*} [MeasurableSpace X]
    (z : X → Split 𝔤 V) (L : X → ℕ) (hLm : Measurable L)
    (hA : ∀ x, ContDiff ℝ (⊤ : ℕ∞) ((z x).Aplus ∘ torusProj))
    (hH : ∀ x, ContDiff ℝ (⊤ : ℕ∞) ((z x).Hplus ∘ torusProj))
    (hm : ∀ y, Measurable[_, borel Conn] (fun x => (z x).Aplus y) ∧
      Measurable[_, borel V] (fun x => (z x).Hplus y)) :
    Measurable (fun x => capOf S ε δ r γ₀ (z x).Aplus (z x).Hplus (L x)) ∧
    ∃ Bs : X → ℝ → Torus2 → Conn, (∀ x, IsSmoothYMFlowFrom S (z x).Aplus (Bs x)) ∧
      Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => Bs p.1 p.2.1 p.2.2) := by
  obtain ⟨Bs, hBs, hBsm⟩ := measurable_smoothYMFlow_internal S _ hA (fun y => (hm y).1)
  have h₁ := measurable_timeScale1_internal S ε δ r γ₀ _ _ hA hH
    (fun y => (hm y).1) (fun y => (hm y).2)
  have h₂ := measurable_timeScale2_of_smooth_family_internal S ε hε _ Bs hBs hBsm
  exact ⟨measurable_capOf_of_timeScales_internal S ε δ r γ₀ _ _ L h₁ h₂ hLm, Bs, hBs, hBsm⟩

/-- Internal (#100; C7). The admissible cap is positive for smooth forecast data. -/
private theorem preparation_cap_pos_internal (S : YMHSetting n 𝔤 V)
    {ε δ r γ₀ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {L : ℕ} (hL : 1 ≤ L)
    {z : Split 𝔤 V} (hA : ContDiff ℝ (⊤ : ℕ∞) (z.Aplus ∘ torusProj))
    (hH : Continuous z.Hplus) :
    0 < (capOf S ε δ r γ₀ z.Aplus z.Hplus L : ℝ) := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLp := hH.memLp_of_hasCompactSupport (μ := volume) (p := ENNReal.ofReal r)
    (HasCompactSupport.of_compactSpace _)
  rw [capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg]
  exact AdmissibleRestart.restartHorizon_pos S r γ₀ hε hδ (zero_lt_one.trans_le hL') hA
    hLp.eLpNorm_lt_top.ne

/-- Internal (#100; C7). Curvature loss controls the order-zero curvature norm. -/
private theorem preparation_curvature_zero_le_loss_internal (S : YMHSetting n 𝔤 V)
    {C₀ ϰ T : ℝ} (hC₀ : 0 ≤ C₀) (B : ℝ → Torus2 → Conn) :
    1 + curvNorm S B (fun t => curvature S (B t)) 0 T 0 ≤ lossFactor S C₀ ϰ T B := by
  let F := fun t => curvature S (B t)
  let Q := 1 + curvNorm S B F 0 T 2
  have hQ : 1 ≤ Q := le_self_add
  calc
    _ ≤ Q := add_le_add_right (curvNorm_mono_k S B F 0 T (by decide : (0 : ℕ) ≤ 2)) _
    _ ≤ Q ^ 10 := by
      simpa only [pow_one] using pow_le_pow_right₀ hQ (show (1 : ℕ) ≤ 10 by decide)
    _ ≤ gronwallPertLoss S C₀ T B 10 :=
      le_mul_of_one_le_left' (one_le_gronwallFactor hC₀ F 0 T)
    _ ≤ _ := AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ T B

/-- Internal (#100; C7). Transfer initial-class bounds to the chosen continuation. -/
private theorem preparation_initialClass_extend_internal (S : YMHSetting n 𝔤 V)
    {κ T T' : ℝ} (hκ : 0 < κ) (hTT' : T ≤ T') {A₀ : TestDual Conn}
    {B Bext : ℝ → Torus2 → Conn} (hB : IsInitialClassFlow S κ T A₀ B)
    (hext : IsYMFlowOn S (Ioc 0 T') Bext) (hEq : EqOn Bext B (Ioc 0 T)) :
    IsInitialClassFlow S κ T' A₀ Bext := by
  obtain ⟨U, hU, hUeq⟩ := hB.exists_extend S hκ hTT'
  have hTU : Icc T T' ⊆ Ioc 0 T' := fun _ ht => ⟨hB.1.1.trans_le ht.1, ht.2⟩
  have hAgree := isYMFlowOn_Icc_unique S
    (S.isYMFlowOn_mono_chart hext hTU) (S.isYMFlowOn_mono_chart hU.1.2.1 hTU)
    ((hEq (show T ∈ Ioc 0 T from ⟨hB.1.1, le_rfl⟩)).trans
      (hUeq (show T ∈ Ioc 0 T from ⟨hB.1.1, le_rfl⟩)).symm)
  have hSame : EqOn Bext U (Ioc 0 T') := fun t ht => by
    by_cases h : t ≤ T
    · exact (hEq ⟨ht.1, h⟩).trans (hUeq ⟨ht.1, h⟩).symm
    · exact hAgree t ⟨(lt_of_not_ge h).le, ht.2⟩
  obtain ⟨⟨hT', _, W, hW, hW₀, hRep⟩, ⟨M, hM⟩, N, hN⟩ := hU
  exact ⟨⟨hT', hext, W, hW, hW₀, fun t ht => hSame ht ▸ hRep t ht⟩,
    ⟨M, fun t ht => hSame ht ▸ hM t ht⟩, N, fun t ht => hSame ht ▸ hN t ht⟩

/-- Internal (#100; C7). Convert the initial-class curvature weights. -/
private theorem preparation_deterministicBackground_internal (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {A₀ : TestDual Conn} {B : ℝ → Torus2 → Conn}
    (hB : IsInitialClassFlow S κ T A₀ B) : IsDeterministicBackground S κ T A₀ B := by
  obtain ⟨hFlow, ⟨M, hM⟩, N, hN⟩ := hB
  refine ⟨hFlow, ?_, ?_⟩
  · apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := M))
    refine iSup₂_le fun t ht => iSup_le fun x => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [twoFormNorm_curvature_eq_norm] using hM t ht x
  · apply ENNReal.sum_lt_top.mpr
    intro i _
    apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := N))
    refine iSup₂_le fun t ht => iSup_le fun x => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _),
      show 1 + κ / 2 = (2 + κ) / 2 by ring]
    apply ENNReal.ofReal_le_ofReal
    have h := hN t ht x
    rw [Proofs.norm_covDivCurvature_eq_norm_covariantGradient_curvature01] at h
    exact (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le
      (covariantGradient S.bracket (B t) (fun y => curvature S (B t) y 0 1) x) i)
      (Real.rpow_nonneg ht.1.le _)).trans h

/-- Internal (#100; C7). Bound the rough jets by the linear and remainder jets. -/
private theorem preparation_rough_jets_internal (S : YMHSetting n 𝔤 V)
    {κ C₀ T K C : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    (hT : T ∈ Ioc 0 1) (hK : 0 ≤ K) (hC : 0 ≤ C)
    {Bs B U v : ℝ → Torus2 → Conn} {u₀ : TestDual Conn} {g : ℝ → Torus2 → S.G}
    (hBs : IsYMFlowOn S (Icc 0 T) Bs) (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (hW : RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U v g (g 0))
    (hDatum : covariantHeatJetOrderTwoNormCurv S κ (-κ) T Bs u₀ ≤ ENNReal.ofReal K)
    (hSmall : gronwallPertLoss S C₀ T Bs 2 * ENNReal.ofReal (T ^ ((1 - κ) / 2) * K) ≤ 1) :
    ∀ t ∈ Ioc 0 T, ∀ x,
      t ^ (κ / 2) * ‖U t x‖ ≤ (1 + C) * K ∧
      (∀ i j : Fin 2, t ^ ((1 + κ) / 2) *
        ‖covD S.bracket (Bs t) i (fun y => U t y j) x‖ ≤ (1 + C) * K) ∧
      ∀ i j k : Fin 2, t ^ ((2 + κ) / 2) *
        ‖covD S.bracket (Bs t) i (covD S.bracket (Bs t) j (fun y => U t y k)) x‖ ≤
          (1 + C) * K := by
  obtain ⟨_, _, _, _, _, _, hU, _, hv, hR, _⟩ := hW
  rw [covariantHeatJetOrderTwoNormCurv_eq_of_isCovHeatPropagationCurv
    S hκ hκ' hT.1 hT.2 hBs hu₀ hv] at hDatum
  have hL := weighted_linear_jets_le_of_covariantHeatJetOrderTwoNormOf_le
    S hκ.le hT.2 hK hDatum
  have hJ := weighted_linear_jets_le_of_covariantHeatJetOrderTwoNormOf_le S hκ.le hT.2
    (mul_nonneg hC hK) ((hR T ⟨hT.1, le_rfl⟩).trans (by
      calc
        _ = ENNReal.ofReal (C * K) *
            (gronwallPertLoss S C₀ T Bs 2 * ENNReal.ofReal (T ^ ((1 - κ) / 2) * K)) := by
          rw [show C * K ^ 2 * T ^ ((1 - κ) / 2) =
            (C * K) * (T ^ ((1 - κ) / 2) * K) by ring,
            ENNReal.ofReal_mul (mul_nonneg hC hK), ← mul_assoc]
          exact mul_right_comm _ _ _
        _ ≤ _ := mul_le_of_le_one_right' hSmall))
  intro t ht x
  have hs := contDiff_torusLift_slice hBs.1 (Ioc_subset_Icc_self ht)
  have hu := contDiff_torusLift_slice hU ht
  have hv' := contDiff_torusLift_slice hv.1.1 ht
  have hcombine {p : ℝ} {u w r : 𝔤} (he : r = u - w)
      (hr : t ^ p * ‖r‖ ≤ C * K) (hw : t ^ p * ‖w‖ ≤ K) :
      t ^ p * ‖u‖ ≤ (1 + C) * K := by
    have h := mul_le_mul_of_nonneg_left (norm_add_le r w) (Real.rpow_nonneg ht.1.le p)
    rw [he, sub_add_cancel, mul_add] at h
    rw [he] at hr
    linarith
  have hsub (i j : Fin 2) :
      covD S.bracket (Bs t) i (fun y => (U - v) t y j) =
        covD S.bracket (Bs t) i (fun y => U t y j) -
          covD S.bracket (Bs t) i (fun y => v t y j) := by
    let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
    exact covD_sub_of_contDiff S.bracket (Bs t)
      (proj.contDiff.comp (hu.of_le (by simp))) (proj.contDiff.comp (hv'.of_le (by simp))) i
  have hsub₂ (i j k : Fin 2) :
      covD S.bracket (Bs t) i (covD S.bracket (Bs t) j (fun y => (U - v) t y k)) =
        covD S.bracket (Bs t) i (covD S.bracket (Bs t) j (fun y => U t y k)) -
          covD S.bracket (Bs t) i (covD S.bracket (Bs t) j (fun y => v t y k)) := by
    rw [hsub]
    let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) k
    have hdiff {f : Torus2 → Conn} (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj)) :
        ContDiff ℝ 1 (covD S.bracket (Bs t) j (fun y => f y k) ∘ torusProj) :=
      contDiff_covD_comp_torusProj S.bracket (hs.of_le (by simp))
        (proj.contDiff.comp (hf.of_le (by simp))) j
    exact covD_sub_of_contDiff S.bracket (Bs t) (hdiff hu) (hdiff hv') i
  have hgrad (f : Torus2 → Conn) (i j : Fin 2) :
      ‖covD S.bracket (Bs t) i (fun y => f y j) x‖ ≤
        ‖covariantGradientOneForm S.bracket (Bs t) f x‖ :=
    (PiLp.norm_apply_le (covariantGradientOneForm S.bracket (Bs t) f x j) i).trans
      (PiLp.norm_apply_le (covariantGradientOneForm S.bracket (Bs t) f x) j)
  have hhess (f : Torus2 → Conn) (i j k : Fin 2) :
      ‖covD S.bracket (Bs t) i (covD S.bracket (Bs t) j (fun y => f y k)) x‖ ≤
        ‖covariantHessianOneForm S.bracket (Bs t) f x‖ := by
    let H := covariantHessianOneForm S.bracket (Bs t) f x
    exact (PiLp.norm_apply_le (H k j) i).trans
      ((PiLp.norm_apply_le (H k) j).trans (PiLp.norm_apply_le H k))
  refine ⟨?_, fun i j => ?_, fun i j k => ?_⟩
  · have h := mul_le_mul_of_nonneg_left (norm_add_le (U t x - v t x) (v t x))
      (Real.rpow_nonneg ht.1.le (κ / 2))
    rw [sub_add_cancel, mul_add] at h
    have h₁ := (hL t ht x).1
    have h₂ := (hJ t ht x).1
    change t ^ (κ / 2) * ‖U t x - v t x‖ ≤ C * K at h₂
    linarith
  · exact hcombine (congrFun (hsub i j) x)
      ((mul_le_mul_of_nonneg_left (hgrad ((U - v) t) i j)
        (Real.rpow_nonneg ht.1.le _)).trans (hJ t ht x).2.1)
      ((mul_le_mul_of_nonneg_left (hgrad (v t) i j)
        (Real.rpow_nonneg ht.1.le _)).trans (hL t ht x).2.1)
  · rw [show (2 + κ) / 2 = 1 + κ / 2 by ring]
    exact hcombine (congrFun (hsub₂ i j k) x)
      ((mul_le_mul_of_nonneg_left (hhess ((U - v) t) i j k)
        (Real.rpow_nonneg ht.1.le _)).trans (hJ t ht x).2.2)
      ((mul_le_mul_of_nonneg_left (hhess (v t) i j k)
        (Real.rpow_nonneg ht.1.le _)).trans (hL t ht x).2.2)

/-- Internal (#100; C7). Recover the forward matrix action from its inverse. -/
private theorem preparation_matrixGauge_eq_internal (S : YMHSetting n 𝔤 V)
    {B A : Torus2 → Conn} {g : Torus2 → S.G} (hg : IsSmoothGauge S g)
    (h : IsSmoothGaugeActionConn S g⁻¹ B A) :
    S.matrixGaugeActionConn g A = B := by
  have heq : A = S.matrixGaugeActionConn g⁻¹ B := by
    funext y
    refine PiLp.ext fun j => S.ι_injective ?_
    exact (h.2 y j).trans (S.isSmoothGaugeActionConn_matrixGaugeActionConn _ h.1 B |>.2 y j).symm
  rw [heq]
  exact S.matrixGaugeActionConn_inv (S.isSmoothGauge_inv hg) B

/-- Internal (#100; C7). Transfer curvature and gradient bounds in the chosen gauge. -/
private theorem preparation_pointwise_curvature_internal (S : YMHSetting n 𝔤 V)
    {κ t K : ℝ} (ht : 0 < t) (hK : 0 ≤ K) (hSmall : t ^ ((1 - κ) / 2) * K ≤ 1)
    {Bs U B : Torus2 → Conn} {g : Torus2 → S.G} (hg : IsSmoothGauge S g)
    (hA : IsSmoothGaugeActionConn S g⁻¹ B (Bs + U))
    (hBs : ContDiff ℝ 2 (Bs ∘ torusProj)) (hU : ContDiff ℝ 2 (U ∘ torusProj))
    (x : Torus2) (h₀ : t ^ (κ / 2) * ‖U x‖ ≤ K)
    (h₁ : ∀ i j, t ^ ((1 + κ) / 2) * ‖covD S.bracket Bs i (fun y => U y j) x‖ ≤ K)
    (h₂ : ∀ i j k, t ^ ((2 + κ) / 2) *
      ‖covD S.bracket Bs i (covD S.bracket Bs j (fun y => U y k)) x‖ ≤ K) :
    let c := ‖S.bracket.toContinuousBilinearMap‖
    ‖curvature S B x 0 1‖ ≤ ‖curvature S Bs x 0 1‖ + (2 + c) * (K * t ^ (-((1 + κ) / 2))) ∧
    ‖covariantGradient S.bracket B (fun y => curvature S B y 0 1) x‖ ≤
      ‖covariantGradient S.bracket Bs (fun y => curvature S Bs y 0 1) x‖ +
        2 * ((2 + 4 * c + c ^ 2) * (K * t ^ (-((2 + κ) / 2)))) +
        2 * (c * (K * t ^ (-(κ / 2)))) * ‖curvature S Bs x 0 1‖ := by
  intro c
  obtain ⟨hF, hD⟩ := weighted_curvature_gradient_add_comparison S hBs hU ht hK hSmall h₀ h₁ h₂
  have hB := preparation_matrixGauge_eq_internal S hg hA
  have hsum : ContDiff ℝ 2 ((Bs + U) ∘ torusProj) := hBs.add hU
  constructor
  · rw [← twoFormNorm_curvature_eq_norm S B x, ← hB,
      S.twoFormNorm_curvature_matrixGaugeActionConn _ hg (hsum.differentiable (by simp))]
    simpa only [twoFormNorm_curvature_eq_norm S Bs x] using hF
  · rw [← hB, S.norm_covariantGradient_curvature_matrixGaugeActionConn _ hg hsum]
    simpa only [twoFormNorm_curvature_eq_norm S Bs x, mul_add, mul_assoc, add_assoc] using hD

/-- Internal (#100; C7). Choose exponents for the jet and Higgs bounds. -/
private theorem preparation_parameter_bounds_internal :
    ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, 0 < γ₀ ∧
    ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ 2 * a < γ₀⁻¹ ∧
    ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
      0 < kappaOf ϰ ∧ kappaOf ϰ < 1 / 2 ∧ kappaOf ϰ < roughDataWeightOf ϰ ∧
      roughDataWeightOf ϰ < 1 ∧ 0 < deltaLossOf ϰ ∧ deltaLossOf ϰ < a ∧
      0 < (1 - kappaOf ϰ) / 2 - 3 * a ∧
      0 < 1 / 2 - (rOf ϰ)⁻¹ - γ₀⁻¹ - deltaLossOf ϰ ∧
      0 < (1 - kappaOf ϰ) / 2 - γ₀⁻¹ - deltaLossOf ϰ := by
  have hγ : ∀ᶠ γ : ℝ in 𝓝[>] 2, 2 < γ := self_mem_nhdsWithin
  filter_upwards [hγ] with γ₀ hγ₀
  have hγpos : 0 < γ₀ := by linarith
  have hInv : γ₀⁻¹ < 1 / 2 := by
    simpa using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) hγ₀
  refine ⟨hγpos, ?_⟩
  have ha : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  have haCap : ∀ᶠ a : ℝ in 𝓝[>] 0, a < min (1 / 12) (γ₀⁻¹ / 2) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min (by norm_num) (half_pos (inv_pos.mpr hγpos))))
  filter_upwards [ha, haCap] with a ha haCap
  obtain ⟨ha₁, ha₂⟩ := lt_min_iff.mp haCap
  refine ⟨ha, by linarith, ?_⟩
  have hϰ : ∀ᶠ ϰ : ℝ in 𝓝[>] 0, 0 < ϰ := self_mem_nhdsWithin
  have hϰCap : ∀ᶠ ϰ : ℝ in 𝓝[>] 0, ϰ < min a (min (1 / 2) ((1 / 2 - γ₀⁻¹) / 3)) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min ha (lt_min (by norm_num) (by linarith))))
  filter_upwards [hϰ, hϰCap] with ϰ hϰ hϰCap
  obtain ⟨hϰa, hϰ₁, hϰ₂⟩ := lt_min_iff.mp hϰCap |>.imp_right lt_min_iff.mp
  have hpow (m : ℕ) (hm : m ≠ 0) : ϰ ^ m ≤ ϰ :=
    pow_le_of_le_one hϰ.le (by linarith) hm
  have hκ₀ : 0 < kappaOf ϰ := pow_pos hϰ _
  have hκ : kappaOf ϰ ≤ ϰ := hpow 64 (by decide)
  have hw : roughDataWeightOf ϰ = 2 * kappaOf ϰ := rfl
  have hδ₀ : 0 < deltaLossOf ϰ := pow_pos hϰ _
  have hδ : deltaLossOf ϰ ≤ ϰ := hpow 256 (by decide)
  have hInvR : (rOf ϰ)⁻¹ = ϰ ^ (128 : ℕ) := by
    unfold rOf
    rw [zpow_neg, inv_inv]
    rfl
  have hr : (rOf ϰ)⁻¹ ≤ ϰ := hInvR.le.trans (hpow 128 (by decide))
  exact ⟨hκ₀, hκ.trans_lt hϰ₁, by rw [hw]; linarith, by rw [hw]; linarith,
    hδ₀, hδ.trans_lt hϰa, by linarith, by linarith, by linarith⟩

omit [FiniteDimensional ℝ V] in
/-- Internal (#100; C7). Add a smooth representative to little Hölder data. -/
private theorem preparation_add_smooth_internal {κ : ℝ} {U : TestDual V} {f : C(Torus2, V)}
    (hU : U ∈ negHolderSpace (-κ)) (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj)) :
    torusContinuousTestDual f + U ∈ negHolderSpace (-κ) := by
  obtain ⟨hD, fSeq, vSeq, hfv, hLim⟩ := hU
  refine ⟨(isDistribution_torusContinuousTestDual f).add hD, fun k => ⇑f + fSeq k,
    fun k => torusContinuousTestDual f + vSeq k, fun k => ⟨hf.add (hfv k).1, ?_⟩, ?_⟩
  · let F : C(Torus2, V) := ⟨fSeq k,
      continuous_of_continuous_comp_torusProj (hfv k).1.continuous⟩
    change IsRepresentedBy (torusContinuousTestDual f + vSeq k) (⇑f + fSeq k)
    rw [(hfv k).2.testDual_eq (isRepresentedBy_torusContinuousTestDual F), ← map_add]
    exact isRepresentedBy_torusContinuousTestDual (f + F)
  · exact hLim.congr fun k => by rw [add_sub_add_left_eq_sub]

/-- Internal (#100; C7). Little Hölder convergence gives tested convergence. -/
private theorem preparation_tendsto_test_internal {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2)
    {U : ℕ → TestDual V} {u : TestDual V}
    (h : Tendsto (fun k => negHolderNorm (-κ) (U k - u)) atTop (𝓝 0)) (φ : testFunctions) :
    Tendsto (fun k => U k φ) atTop (𝓝 (u φ)) := by
  have hFin : ∀ᶠ k in atTop, negHolderNorm (-κ) (U k - u) ≠ ⊤ :=
    (h.eventually (Iio_mem_nhds (show (0 : ℝ≥0∞) < ⊤ by simp))).mono fun _ hk => hk.ne
  have hR : Tendsto (fun k => (negHolderNorm (-κ) (U k - u)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
  have hEval : Tendsto (fun k => (U k - u) φ) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun k =>
      negNormOrderConst * (negHolderNorm (-κ) (U k - u)).toReal * cNorm 6 φ)
    · exact hFin.mono fun _ hk => norm_apply_le_negHolderNorm_mul_cNorm hκ hκ₂ hk φ
    · simpa only [mul_zero, zero_mul] using
        (hR.const_mul negNormOrderConst).mul_const (cNorm 6 φ)
  simpa only [LinearMap.sub_apply, sub_add_cancel, zero_add] using
    hEval.add (tendsto_const_nhds (x := u φ))

/-- Internal (#100; C7). At a fixed Hölder gauge, apply the action by testing continuous
approximants of the datum and taking the limit. -/
private theorem preparation_gaugeHiggs_test_internal (S : YMHSetting n 𝔤 V)
    {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2) {g : Torus2 → S.G}
    {u w : TestDual V} (hAct : IsGaugeActionHiggs S κ g u w)
    {f : ℕ → C(Torus2, V)} {F : ℕ → TestDual V}
    (hF : ∀ k, IsRepresentedBy (F k) (f k))
    (hLim : Tendsto (fun k => negHolderNorm (-κ) (F k - u)) atTop (𝓝 0))
    (φ : testFunctions) :
    Tendsto (fun k => ∫ y, (φ : Torus2 → ℝ) y • S.ρ (g y) (f k y))
      atTop (𝓝 (w φ)) := by
  have he : 0 < 1 - κ := by linarith [hAct.1.1]
  obtain ⟨M, hM⟩ := S.exists_holderWith_representationOperator hAct.1
  have hc : Continuous (fun y => S.representationOperator (g y)) :=
    hM.continuous (Real.toNNReal_pos.mpr he)
  have hg : Tendsto (fun _ : ℕ =>
      holderNormLtOne (1 - κ) (gaugeMatrix S g - gaugeMatrix S g)) atTop (𝓝 0) := by
    simp [holderNormLtOne, he, hAct.1.2.1]
  have h := tendsto_negHolderNorm_gaugeActionHiggs_of_tendsto S hAct
    (fun _ => g) (fun _ => hc) hg f F hF hLim
  exact preparation_tendsto_test_internal hκ hκ₂ h φ

/-- Internal (#100; C7). The measured initial gauge acts measurably on the Higgs
pieces and their sum. The gauged regular representative is the difference of the traces. -/
private theorem preparation_gaugedHiggs_internal (S : YMHSetting n 𝔤 V)
    {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2) {X : Type*} [mX : MeasurableSpace X]
    (g : X → Torus2 → S.G) (hg : ∀ x, IsHolderGauge S (1 - κ) (g x))
    (hgm : Measurable[_, borel _] (fun p : X × Torus2 => gaugeMatrix S (g p.1) p.2))
    (f : X → C(Torus2, V)) (hf : ∀ x, ContDiff ℝ (⊤ : ℕ∞) (f x ∘ torusProj))
    (hfm : Measurable[_, borel V] (fun p : X × Torus2 => f p.1 p.2))
    (u w : X → TestDual V) (hu : ∀ x, u x ∈ negHolderSpace (-κ))
    (hum : ∀ φ, Measurable[mX, borel V] fun x => u x φ)
    (hw : ∀ x, IsGaugeActionHiggs S κ (g x) (u x) (w x)) :
    ∃ H₀ : X → TestDual V,
      (∀ x, IsGaugeActionHiggs S κ (g x) (torusContinuousTestDual (f x) + u x) (H₀ x) ∧
        IsRepresentedBy (H₀ x - w x) (fun y => S.ρ (g x y) (f x y)) ∧
        H₀ x ∈ negHolderSpace (-κ)) ∧
      (∀ φ, Measurable[mX, borel V] (fun x => H₀ x φ) ∧
        Measurable[mX, borel V] (fun x => w x φ)) ∧
      Measurable[_, borel V] (fun p : X × Torus2 => S.ρ (g p.1 p.2) (f p.1 p.2)) := by
  borelize V
  let : MeasurableSpace S.G := borel S.G
  let : BorelSpace S.G := ⟨rfl⟩
  let g' (p : X × Torus2) := g p.1 p.2
  have hgm' : Measurable[_, borel S.G] g' := by
    rw [S.isInducing_matrixOf.eq_induced, borel_comap, measurable_comap_iff]
    exact hgm
  have hactm (F : X × Torus2 → V) (hF : Measurable[_, borel V] F) :
      Measurable[_, borel V] (fun p => S.ρ (g' p) (F p)) := by
    exact (S.continuous_ρ.comp continuous_fst |>.clm_apply continuous_snd).measurable.comp
      (hgm'.prodMk hF)
  have hfm' := hactm _ hfm
  choose H₀ hH₀ hH₀neg using fun x => exists_isGaugeActionHiggs_and_mem_negHolderSpace S
    (hg x) (preparation_add_smooth_internal (hu x) (hf x))
  choose U hU hU₀ F _ hFR using fun x =>
    exists_contNegHolderOn_flatHeatTrace hκ zero_le_one le_rfl (hu x)
  let t (k : ℕ) := 1 / ((k : ℝ) + 1)
  have ht (k : ℕ) : t k ∈ Ioc (0 : ℝ) 1 := by
    dsimp [t]
    exact ⟨by positivity,
      (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg k))⟩
  have hTime : Tendsto t atTop (𝓝[Icc (0 : ℝ) 1] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k => Ioc_subset_Icc_self (ht k)⟩
  have hLim (x : X) :
      Tendsto (fun k => negHolderNorm (-κ) (U x (t k) - u x)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hU₀] using ((hU x).2 0 (by simp)).comp hTime
  have hW (x : X) (φ : testFunctions) := preparation_gaugeHiggs_test_internal S hκ hκ₂
    (hw x) (fun k => (hFR x (t k) (ht k)).2) (hLim x) φ
  have hTot (x : X) (φ : testFunctions) :
      Tendsto (fun k => ∫ y, (φ : Torus2 → ℝ) y •
        S.ρ (g x y) ((f x + F x (t k)) y)) atTop (𝓝 (H₀ x φ)) := by
    apply preparation_gaugeHiggs_test_internal S hκ hκ₂ (hH₀ x)
      (F := fun k => torusContinuousTestDual (f x) + U x (t k))
    · intro k
      rw [(hFR x (t k) (ht k)).2.testDual_eq (isRepresentedBy_torusContinuousTestDual _), ← map_add]
      exact isRepresentedBy_torusContinuousTestDual _
    · simpa only [add_sub_add_left_eq_sub] using hLim x
  have hSplit (x : X) : IsRepresentedBy (H₀ x - w x) (fun y => S.ρ (g x y) (f x y)) := by
    intro φ
    have he : 0 < 1 - κ := by linarith [(hg x).1]
    obtain ⟨M, hM⟩ := S.exists_holderWith_representationOperator (hg x)
    have hc : Continuous (fun y => S.representationOperator (g x y)) :=
      hM.continuous (Real.toNNReal_pos.mpr he)
    have hi (v : C(Torus2, V)) :
        Integrable (fun y => (φ : Torus2 → ℝ) y • S.ρ (g x y) (v y)) :=
      integrable_of_continuous_torus ((continuous_testFunction φ).smul
        (hc.clm_apply v.continuous))
    have h := (hW x φ).const_add (∫ y, (φ : Torus2 → ℝ) y • S.ρ (g x y) (f x y))
    have hh := h.congr (f₂ := fun k => ∫ y, (φ : Torus2 → ℝ) y •
        S.ρ (g x y) ((f x + F x (t k)) y)) (fun k => by
      simp only [ContinuousMap.add_apply, map_add, smul_add]
      exact (integral_add (hi (f x)) (hi (F x (t k)))).symm)
    have heq := tendsto_nhds_unique (hTot x φ) hh
    rw [LinearMap.sub_apply, heq, add_sub_cancel_right]
  have hHeatm (k : ℕ) (y : Torus2) :
      Measurable[mX, borel V] (fun x => heatFlow (t k) (u x) y) := by
    unfold heatFlow
    apply Measurable.const_smul
    apply Measurable.tsum
    intro j
    exact (((hum (trigCos j)).const_smul _).add ((hum (trigSin j)).const_smul _)).const_smul _
  have hFm (k : ℕ) : Measurable[_, borel V] (fun p : X × Torus2 => F p.1 (t k) p.2) := by
    have h := measurable_uncurry_of_continuous_of_measurable (u := fun y x => F x (t k) y)
      (fun x => (F x (t k)).continuous) (fun y => by
        convert hHeatm k y using 1
        funext x
        exact (hFR x (t k) (ht k)).1 y)
    exact h.comp (measurable_snd.prodMk measurable_fst)
  refine ⟨H₀, fun x => ⟨hH₀ x, hSplit x, hH₀neg x⟩, fun φ => ⟨?_, ?_⟩, hfm'⟩
  · have hMeas (k : ℕ) : Measurable[mX, borel V] (fun x => ∫ y, (φ : Torus2 → ℝ) y •
        S.ρ (g x y) ((f x + F x (t k)) y)) :=
      (((continuous_testFunction φ).measurable.comp measurable_snd).smul
        (hactm _ (hfm.add (hFm k)))).stronglyMeasurable.integral_prod_right'.measurable
    exact measurable_of_tendsto_metrizable hMeas (tendsto_pi_nhds.mpr fun x => hTot x φ)
  · have hMeas (k : ℕ) :
        Measurable[mX, borel V] (fun x => ∫ y, (φ : Torus2 → ℝ) y • S.ρ (g x y) (F x (t k) y)) :=
      (((continuous_testFunction φ).measurable.comp measurable_snd).smul
        (hactm _ (hFm k))).stronglyMeasurable.integral_prod_right'.measurable
    exact measurable_of_tendsto_metrizable hMeas (tendsto_pi_nhds.mpr fun x => hW x φ)

/-- Internal (#100; C7). The order-zero curvature norm is local to the slab. -/
private theorem preparation_curvNorm_congr_internal (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B B' : ℝ → Torus2 → Conn} (h : EqOn B B' (Ioc 0 T)) :
    curvNorm S B (fun t => curvature S (B t)) 0 T 0 =
      curvNorm S B' (fun t => curvature S (B' t)) 0 T 0 := by
  have hSup (t : ℝ) (ht : t ∈ Ioc 0 T) (w : List (Fin 2)) (c : ℝ) :
      weightedTwoFormSup S B (fun t => curvature S (B t)) w c 0 t =
        weightedTwoFormSup S B' (fun t => curvature S (B' t)) w c 0 t := by
    have hw (x : Torus2) : twoFormDerivativeWord S B (fun t => curvature S (B t)) w t x =
        twoFormDerivativeWord S B' (fun t => curvature S (B' t)) w t x := by
      funext i j
      change covariantDerivativeWord S.bracket (B t) (fun z => curvature S (B t) z i j) w x =
        covariantDerivativeWord S.bracket (B' t) (fun z => curvature S (B' t) z i j) w x
      rw [h ht]
    simp only [weightedTwoFormSup, hw]
  rw [curvNorm_eq_Ioc, curvNorm_eq_Ioc]
  refine Finset.sum_congr rfl fun j _ => congrArg List.sum (List.map_congr_left fun w _ => ?_)
  refine congrArg₂ (· + ·) (congrArg (fun a : ℝ≥0∞ => a ^ (1 / 2 : ℝ)) ?_) ?_
  · exact setLIntegral_congr_fun measurableSet_Ioc fun t ht => by rw [hSup t ht]
  · exact setLIntegral_congr_fun measurableSet_Ioc fun t ht => hSup t ht w _

/-- Internal (#100; C7). The Higgs norm depends only on the positive slab. -/
private theorem preparation_covHolderNorm_congr_internal (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {B B' : ℝ → Torus2 → Conn} (h : EqOn B B' (Ioc 0 T)) (u : TestDual V) :
    covHolderNorm (higgsAct S) κ (-κ) T B u = covHolderNorm (higgsAct S) κ (-κ) T B' u := by
  have hle (B₁ B₂ : ℝ → Torus2 → Conn) (he : EqOn B₁ B₂ (Ioc 0 T)) :
      covHolderNorm (higgsAct S) κ (-κ) T B₂ u ≤ covHolderNorm (higgsAct S) κ (-κ) T B₁ u := by
    unfold covHolderNorm
    refine le_iInf fun v => le_iInf fun hv => ?_
    have hv' : IsCovHeatPropagation (higgsAct S) κ T B₂ u v :=
      ⟨⟨hv.1.1, fun t ht x => by
        change HasDerivAt _ (covLap (higgsAct S) (B₂ t) (v t) x) t
        rw [← he (interior_subset ht)]
        exact hv.1.2 t ht x⟩, hv.2⟩
    refine iInf_le_of_le v (iInf_le_of_le hv' ?_)
    unfold covHolderNormOf
    apply le_of_eq
    congr 1
    refine iSup_congr fun t => iSup_congr fun ht => ?_
    simp only [he ht]
  exact le_antisymm (hle B' B h.symm) (hle B B' h)

/-- Internal (#100; C7). A small cap absorbs a fixed coefficient into a power. -/
private theorem preparation_power_threshold_internal {C a b : ℝ}
    (hC : 0 < C) (hab : a < b) :
    ∃ ε > (0 : ℝ), ∀ {T : ℝ}, 0 < T → T ≤ ε → C * T ^ (-a) ≤ T ^ (-b) := by
  let d := b - a
  have hd : 0 < d := sub_pos.mpr hab
  let ε := (C⁻¹) ^ d⁻¹
  have hCi := inv_pos.mpr hC
  refine ⟨ε, Real.rpow_pos_of_pos hCi _, ?_⟩
  intro T hT hTε
  have hSmall := Real.rpow_le_rpow hT.le hTε hd.le
  rw [show ε ^ d = C⁻¹ from Real.rpow_inv_rpow hCi.le hd.ne'] at hSmall
  calc
    _ = (C * T ^ d) * T ^ (-b) := by
      rw [mul_assoc, ← Real.rpow_add hT, show d + -b = -a by dsimp [d]; ring]
    _ ≤ (C * C⁻¹) * T ^ (-b) := by gcongr
    _ = _ := by rw [mul_inv_cancel₀ hC.ne', one_mul]

/-- Internal (#100; C7). The order-two Gronwall expression bounds the order-one norm. -/
private theorem preparation_smooth_curvature_one_internal (S : YMHSetting n 𝔤 V)
    {C₀ T : ℝ} (hC₀ : 0 ≤ C₀) (B : ℝ → Torus2 → Conn) :
    1 + curvNorm S B (fun t => curvature S (B t)) 0 T 1 ≤ gronwallPertLoss S C₀ T B 2 := by
  let F := fun t => curvature S (B t)
  let Q := 1 + curvNorm S B F 0 T 2
  have hQ : 1 ≤ Q := le_self_add
  calc
    _ ≤ Q := add_le_add_right (curvNorm_mono_k S B F 0 T (by decide : (1 : ℕ) ≤ 2)) _
    _ ≤ Q ^ 2 := by
      simpa only [pow_one] using pow_le_pow_right₀ hQ (show (1 : ℕ) ≤ 2 by decide)
    _ ≤ _ := le_mul_of_one_le_left' (one_le_gronwallFactor hC₀ F 0 T)

/-- Internal (#100; C7). Smooth-background scalar propagation on the cap. -/
private theorem preparation_scalarPropagation_internal
    (S : YMHSetting n 𝔤 V) {κ T : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    (hT : 0 < T) (hT₁ : T ≤ 1) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B) {H₀ : TestDual V}
    (hH₀ : H₀ ∈ negHolderSpace (-κ)) :
    (∃ v, IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B H₀ v) ∧
      ∀ v w, IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B H₀ v →
        IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B H₀ w →
          EqOn v w (Ioc 0 T) := by
  have hBpos : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (prod_mono_left Ioc_subset_Icc_self),
      fun t ht => hB.2 t (interior_mono Ioc_subset_Icc_self ht)⟩
  obtain ⟨M, N, _, _, hBounds⟩ := exists_uniform_curvature_covDiv_bounds_of_isYMFlowOn_Icc S hT hB
  obtain ⟨W, hW, hRep⟩ := exists_contNegHolderOn_of_contDiffOn_torusLift (neg_neg_of_pos hκ) hB.1
  refine existsUnique_isCovHeatPropagation_of_roughEvolution S hκ hκ' hT hBpos
    ⟨W, hW, fun t ht => hRep t (Ioc_subset_Icc_self ht)⟩ ⟨M, ?_⟩ ⟨N, ?_⟩ hH₀
  · intro t ht x
    have hF : 0 ≤ twoFormNorm (curvature S (B t) x) := Real.sqrt_nonneg _
    refine (mul_le_mul_of_nonneg_right (Real.rpow_le_one ht.1.le (ht.2.trans hT₁)
      (by positivity)) hF).trans ?_
    simpa only [one_mul] using (hBounds t (Ioc_subset_Icc_self ht) x).1
  · intro t ht x
    refine (mul_le_mul_of_nonneg_right (Real.rpow_le_one ht.1.le (ht.2.trans hT₁)
      (by positivity)) (norm_nonneg _)).trans ?_
    simpa only [one_mul] using (hBounds t (Ioc_subset_Icc_self ht) x).2

/-- Internal (#100; C7). Evaluate the Hölder norm on the unique propagation. -/
private theorem preparation_scalarNorm_eq_internal
    (S : YMHSetting n 𝔤 V) {κ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {H₀ : TestDual V} {v : ℝ → Torus2 → V}
    (hv : IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B H₀ v)
    (hUnique : ∀ w, IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
      κ T B H₀ w → EqOn v w (Ioc 0 T)) :
    covHolderNorm ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ (-κ) T B H₀ =
      covHolderNormOf (fun s i => covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B s) i)
        (-κ) T v := by
  unfold covHolderNorm
  refine le_antisymm (iInf_le_of_le v (iInf_le_of_le hv le_rfl)) ?_
  refine le_iInf fun w => le_iInf fun hw => ?_
  exact (covHolderNormOf_congr_Ioc _ _ _ (hUnique w hw)).le

/-- Internal (#100; C7). Restrict the admissible Hölder norm to the cap and pass from
the spatial supremum to the unnormalized spatial fourth norm of the same heat solution. -/
private theorem preparation_higgsMixed_internal (S : YMHSetting n 𝔤 V) {κ T a : ℝ}
    {B : ℝ → Torus2 → Conn} {u : TestDual V} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    (hT : T ∈ Ioc 0 1) (hB : IsYMFlowOn S (Icc 0 T) B) (hu : u ∈ negHolderSpace (-κ))
    (hNorm : covHolderNorm (higgsAct S) κ (-κ) T B u ≤ ENNReal.ofReal (T ^ (-a))) :
    ∃ p, IsCovHeatPropagation (higgsAct S) κ T B u p ∧
      weightedDerivativeMixedNorm (higgsAct S) B T ⊤ 4 (fun s => s ^ (κ / 2)) p 0 ≤
        ENNReal.ofReal (Real.sqrt (2 * Real.pi) * T ^ (-a)) := by
  obtain ⟨⟨p, hp⟩, hUniq⟩ := preparation_scalarPropagation_internal S hκ hκ' hT.1 hT.2 hB hu
  have hNormEq := preparation_scalarNorm_eq_internal S hp (fun w hw => hUniq p w hp hw)
  change covHolderNorm (higgsAct S) κ (-κ) T B u = _ at hNormEq
  rw [hNormEq] at hNorm
  refine ⟨p, hp, ?_⟩
  have hCont : Continuous (fun z : Ioc (0 : ℝ) T × Torus2 => p z.1 z.2) :=
    continuous_torusLift_slab (f := p) hp.1.1.continuousOn
  have hw : Continuous (fun z : Ioc (0 : ℝ) T × Torus2 => (z.1 : ℝ) ^ (κ / 2)) :=
    (continuous_subtype_val.comp continuous_fst).rpow_const fun z => Or.inl z.1.2.1.ne'
  simp only [weightedDerivativeMixedNorm, covariantDerivativeWords, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  apply (Proofs.roughHeatLp_weightedWordMixedNorm_le_iff (higgsAct S) B hT.1
    (by norm_num : (1 : ℝ≥0∞) ≤ 4) [] _ p (hw.smul hCont)).2
  intro t ht
  let f : Torus2 → V := fun y => t ^ (κ / 2) • p t y
  have hf : Continuous f := continuous_const.smul
    (continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice hp.1.1 ht).continuous)
  have hPoint (y : Torus2) : ‖f y‖ₑ ≤ ENNReal.ofReal (T ^ (-a)) := by
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    have h := weighted_norm_le_toReal_covHolderNormOf hκ.le ht (ht.2.trans hT.2)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hNorm) y
    simpa only [f, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)] using
      h.trans (ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg hT.1.le _) hNorm)
  have hSup : eLpNorm f ⊤ volume ≤ ENNReal.ofReal (T ^ (-a)) := by
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_enorm_bound (ae_of_all _ hPoint)
  have hVol : volume (univ : Set Torus2) ^ (1 / (4 : ℝ≥0∞).toReal) =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi)) := by
    rw [torus_volume_univ, ENNReal.ofReal_rpow_of_pos (by positivity),
      Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  change eLpNorm f 4 volume ≤ _
  calc
    eLpNorm f 4 volume ≤ eLpNorm f ⊤ volume *
        volume (univ : Set Torus2) ^ (1 / (4 : ℝ≥0∞).toReal) := by
      simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (p := 4) (q := ⊤) (μ := volume) le_top hf.aestronglyMeasurable
    _ ≤ _ := by
      rw [hVol, ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_comm]
      exact mul_le_mul' le_rfl hSup

/-- Internal (#100; C7). The smooth-background loss bounds the order-100 row. -/
private theorem preparation_gronwall_hundred_internal (S : YMHSetting n 𝔤 V)
    (C₀ ϰ T : ℝ) (B : ℝ → Torus2 → Conn) :
    gronwallPertLoss S C₀ T B 100 ≤ lossFactor S C₀ ϰ T B := by
  unfold gronwallPertLoss lossFactor
  apply mul_le_mul'
  · exact le_rfl
  · apply pow_le_pow_left'
    exact (add_le_add le_rfl (curvNorm_mono_k S B _ 0 T (by decide : (2 : ℕ) ≤ 100))).trans
      le_self_add

/-- Internal (#100; C7). Select the same measurable preparations with a rough coefficient
fixed before the ε ceiling. -/
theorem selectPreparationForIteration_uniform_internal_thm (S : YMHSetting n 𝔤 V) :
    selectPreparationForIteration_uniform_internal S := by
  unfold selectPreparationForIteration_uniform_internal
  filter_upwards [eventually_ge_atTop (0 : ℝ), measurable_terminalRoughBackground_internal S,
    measurable_deterministicSystem_internal S,
    eventually_ge_atTop (108 * ‖S.bracket.toContinuousBilinearMap‖),
    Proofs.eventually_exists_roughCurvedSameGaugeComparison S,
    Proofs.eventually_exists_roughAdjointSameGaugeComparison S,
    Proofs.eventually_exists_roughHiggsSameGaugeComparison S]
    with C₀ hC₀ hTerminal hPair hC₀jet hCurved hAdjoint hCompareHiggs
  filter_upwards [preparation_parameter_bounds_internal,
    self_mem_nhdsWithin (a := (2 : ℝ)) (s := Ioi 2),
    nhdsWithin_le_nhds (Iio_mem_nhds (show (2 : ℝ) < 3 by norm_num))]
    with γ₀ hγ₀ hγgt hγlt
  obtain ⟨hγ₀, ha⟩ := hγ₀
  filter_upwards [ha] with a ha
  obtain ⟨ha, haγ, hϰ⟩ := ha
  filter_upwards [hϰ, hPair, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)]
    with ϰ hϰ hPair hϰpos
  obtain ⟨hκ, hκ', hκw, hw, hα, hαa, he, hs, hr⟩ := hϰ
  let κ := kappaOf ϰ
  let r := rOf ϰ
  let α := deltaLossOf ϰ
  obtain ⟨cR, hcR, D, hD, hTerminal⟩ := hTerminal κ hκ hκ'
  obtain ⟨cCurved, hcCurved, DCurved, _, hCurved⟩ := hCurved hκ hκ' hD.le
  obtain ⟨cAdjoint, hcAdjoint, DAdjoint, _, hAdjoint⟩ := hAdjoint hκ hκ' hD.le
  obtain ⟨cHiggs, hcHiggs, DHiggs, _, hCompareHiggs⟩ := hCompareHiggs hκ hκ' hD.le
  let Krough := max D (max DCurved (max DAdjoint DHiggs))
  obtain ⟨cPair, hcPair, hPair⟩ := hPair
  obtain ⟨CH, cH, hCH, hcH, hTransfer⟩ := exists_covHolderNorm_gaugeHiggs_le_on_rough_flow S hκ hκ'
  obtain ⟨CJ, hCJ, hJet⟩ :=
    exists_covariantHeatJetOrderTwoNormCurv_le_gronwallPertLoss_mul_globalCovHolderNormCurv
      (n := n) (𝔤 := 𝔤) (V := V)
  let J := CJ * (max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)) ^ 2
  have hJpos : 0 < J := mul_pos hCJ (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _)
  obtain ⟨εJ, hεJ, hJetPower⟩ :=
    preparation_power_threshold_internal hJpos (a := a + a / 2) (b := 2 * a) (by linarith)
  obtain ⟨εG, hεG, hGr⟩ :=
    IsSmoothYMFlowFrom.exists_gronwallPertLoss_toReal_le_rpow_neg_of_le_restartHorizon S hC₀
      (half_pos ha)
  obtain ⟨ε100, hε100, hSmoothLoss⟩ := IsSmoothYMFlowFrom.exists_lossFactor_le_rpow_neg
    S (α := a) hC₀ hϰpos ha
  obtain ⟨εLoss, hεLoss, hLoss⟩ := exists_lossFactor_le_rpow_neg_of_admissible_comparison S
    (ϰ := ϰ) (a := a) (C := (1 + D) / 2) hκ hκ' hκw hw (by linarith only [he, ha])
    hC₀ hα (by positivity)
  obtain ⟨εH, hεH, hHiggsPower⟩ :=
    preparation_power_threshold_internal hCH (a := a + α) (b := 2 * a)
      (by dsimp [α]; linarith only [haγ, hαa])
  obtain ⟨εPair, hεPair, hSmallPair⟩ := AdmissibleRestart.exists_higgs_smallness_threshold
    hcPair.1 hs hr
  let cCompare := min cCurved (min cAdjoint cHiggs)
  let c := min cR (min cCompare (min ((1 + D)⁻¹) (cH / (1 + D))))
  have hc : 0 < c :=
    lt_min hcR.1 (lt_min (lt_min hcCurved.1 (lt_min hcAdjoint.1 hcHiggs.1))
      (lt_min (by positivity) (by positivity)))
  have hc₁ : c ≤ 1 := (min_le_left ..).trans hcR.2
  have hcCompare : c ≤ cCompare := (min_le_right ..).trans (min_le_left ..)
  have hcHiggs : c ≤ min ((1 + D)⁻¹) (cH / (1 + D)) :=
    (min_le_right ..).trans (min_le_right ..)
  let εT := (c / 1) ^ ((1 - κ) / 2 - 3 * a)⁻¹
  have hεT : 0 < εT := Real.rpow_pos_of_pos (div_pos hc zero_lt_one) _
  let ε₀ := min εJ (min εG (min εLoss (min εH (min εPair (min εT (min ε100 (1 / 2)))))))
  have hε₀ : 0 < ε₀ :=
    lt_min hεJ (lt_min hεG (lt_min hεLoss (lt_min hεH
      (lt_min hεPair (lt_min hεT (lt_min hε100 (by norm_num)))))))
  refine ⟨Krough, hD.trans_le (le_max_left _ _), ε₀, hε₀, ?_⟩
  intro ε hεrange δ hδ
  have hε : 0 < ε := hεrange.1
  have hεbounds : ε ≤ εJ ∧ ε ≤ εG ∧ ε ≤ εLoss ∧ ε ≤ εH ∧ ε ≤ εPair ∧
      ε ≤ εT ∧ ε ≤ ε100 ∧ ε ≤ 1 / 2 := by
    simpa only [ε₀, le_min_iff] using hεrange.2
  obtain ⟨hεJ', hεG', hεLoss', hεH', hεPair', hεT', hε100', hεhalf⟩ := hεbounds
  let X := RestartState S ϰ a ε δ γ₀
  let z (x : X) := x.val.1
  let L (x : X) := x.val.2
  have hAdm (x : X) : IsLAdmissible S ϰ a ε δ γ₀ (L x) (z x) := x.property
  have hm : Measurable L ∧
      (∀ y, Measurable[_, borel Conn] (fun x => (z x).Aplus y) ∧
        Measurable[_, borel V] (fun x => (z x).Hplus y)) ∧
      (∀ φ, Measurable[_, borel Conn] (fun x => (z x).Aminus φ) ∧
        Measurable[_, borel V] (fun x => (z x).Hminus φ)) := by
    let : MeasurableSpace Conn := borel Conn
    let : MeasurableSpace V := borel V
    have hCoords : Measurable (fun x : X =>
        (L x, (z x).Aplus, (z x).Hplus,
          (fun φ : testFunctions => (z x).Aminus φ),
          (fun φ : testFunctions => (z x).Hminus φ))) :=
      comap_measurable _
    exact ⟨hCoords.fst, fun y => ⟨(measurable_pi_apply y).comp hCoords.snd.fst,
      (measurable_pi_apply y).comp hCoords.snd.snd.fst⟩,
      fun φ => ⟨(measurable_pi_apply φ).comp hCoords.snd.snd.snd.fst,
        (measurable_pi_apply φ).comp hCoords.snd.snd.snd.snd⟩⟩
  obtain ⟨hLm, hSm, hRm⟩ := hm
  let cap (x : X) := capOf S ε δ r γ₀ (z x).Aplus (z x).Hplus (L x)
  let T (x : X) : ℝ := cap x
  let Φ (x : X) : C(Torus2, V) := ⟨(z x).Hplus,
    continuous_of_continuous_comp_torusProj (hAdm x).2.2.1.continuous⟩
  have hL (x : X) : (1 : ℝ) ≤ L x := by exact_mod_cast (hAdm x).1
  have hT (x : X) : 0 < T x :=
    preparation_cap_pos_internal S hε hδ.1 (hAdm x).1 (hAdm x).2.1 (Φ x).continuous
  have hTH (x : X) : T x =
      (min (min (timeScale1 S ε δ r γ₀ (z x).Aplus (Φ x)) (timeScale2 S ε (z x).Aplus))
        (ENNReal.ofReal ((L x : ℝ)⁻¹))).toReal :=
    Real.coe_toNNReal _ ENNReal.toReal_nonneg
  have hTε (x : X) : T x ≤ ε := by
    rw [hTH x]
    exact AdmissibleRestart.restartHorizon_le_eps S δ r γ₀ (L x) hε.le _ _
  have hT₁ (x : X) : T x ∈ Ioc 0 1 :=
    ⟨hT x, (hTε x).trans (hεhalf.trans (by norm_num))⟩
  obtain ⟨hCapm, Bs, hBs, hBsm⟩ := measurable_preparation_cap_internal S (r := r) (δ := δ)
    (γ₀ := γ₀) hε.le z L hLm (fun x => (hAdm x).2.1) (fun x => (hAdm x).2.2.1) hSm
  have hTm : Measurable T := measurable_coe_nnreal_real.comp hCapm
  have hWin (x : X) : IsYMFlowOn S (Icc 0 (T x)) (Bs x) :=
    S.isYMFlowOn_mono_chart (hBs x).1 Icc_subset_Ici_self
  have hLpow (x : X) : (L x : ℝ≥0∞) ^ a = ENNReal.ofReal ((L x : ℝ) ^ a) := by
    simpa only [ENNReal.ofReal_natCast] using
      (ENNReal.ofReal_rpow_of_pos (p := a) (zero_lt_one.trans_le (hL x)))
  have hA (x : X) := (hAdm x).2.2.2.1
  have hH (x : X) := (hAdm x).2.2.2.2
  have hAm (x : X) : (z x).Aminus ∈ negHolderSpace (-κ) :=
    mem_negHolderSpace_of_globalCovHolderNormCurv_ne_top S
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((hA x).trans_eq (hLpow x)))
  have hHm (x : X) : (z x).Hminus ∈ negHolderSpace (-κ) :=
    mem_negHolderSpace_of_globalCovHolderNorm_ne_top S
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((hH x).trans_eq (hLpow x)))
  let K (x : X) := T x ^ (-(2 * a))
  have hKm : Measurable K := hTm.pow_const _
  have hK (x : X) : 1 ≤ K x :=
    AdmissibleRestart.one_le_rpow_neg_two_mul (hT x) (hT₁ x).2 ha.le
  have hInv (x : X) : T x ≤ (L x : ℝ)⁻¹ := (hTH x).le.trans
    (AdmissibleRestart.toReal_min_ofReal_inv_le_inv _ (zero_le_one.trans (hL x)))
  let G (x : X) := gronwallPertLoss S C₀ (T x) (Bs x) 2
  have hGr' (x : X) : (G x).toReal ≤ T x ^ (-(a / 2)) :=
    hGr (hBs x) hε hεG' hεhalf (hT x) (hTH x).le
  have hJetBound (x : X) :
      covariantHeatJetOrderTwoNormCurv S κ (-κ) (T x) (Bs x) (z x).Aminus ≤
        ENNReal.ofReal (K x) := by
    have hBelow := (hTH x).le.trans
      (restartHorizon_toReal_le_timeScale_zero S ε δ r γ₀ (L x) (z x).Aplus (Φ x))
    have hRaw := hJet S hκ hκ' (hεhalf.trans (by norm_num)) (hT x) hBelow (hBs x) (hAm x) hC₀jet
    refine hRaw.trans (ENNReal.ofReal_le_ofReal ?_)
    have hDatum := ENNReal.toReal_le_of_le_ofReal
      (Real.rpow_nonneg (zero_lt_one.trans_le (hL x)).le _) ((hA x).trans_eq (hLpow x))
    exact (AdmissibleRestart.le_mul_rpow_neg_add_of_le_inv (hT x) (hInv x)
      ha.le hJpos.le ENNReal.toReal_nonneg (hGr' x) hDatum le_rfl).trans
      (hJetPower (hT x) ((hTε x).trans hεJ'))
  have hGfin (x : X) : G x ≠ ⊤ :=
    gronwallPertLoss_ne_top_of_isYMFlowOn S (hT x) (hWin x)
  have hGsmall (x : X) : (G x).toReal * T x ^ ((1 - κ) / 2) * K x ≤ c :=
    by
      simpa only [K, one_mul] using AdmissibleRestart.mul_rpow_mul_le_of_le (hT x)
        zero_lt_one hc he ((hGr' x).trans
          (Real.rpow_le_rpow_of_exponent_ge (hT x) (hT₁ x).2 (by linarith)))
        ((hTε x).trans hεT')
  have hGsmall' (x : X) : G x * ENNReal.ofReal (T x ^ ((1 - κ) / 2) * K x) ≤ ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_toReal (hGfin x), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (hGsmall x)
  obtain ⟨B, U, v, g, hW, hBm, hgm⟩ := hTerminal T K Bs (fun x => (z x).Aminus) hTm hKm
    (fun x => ⟨hT₁ x, hWin x, hAm x, hK x,
      (hGsmall' x).trans (ENNReal.ofReal_le_ofReal (min_le_left ..)), hJetBound x⟩)
    hBsm (fun φ => (hRm φ).1)
  have hBmeas := hBm B (Or.inl rfl)
  have hgHolder (x : X) := (hW x).1.2.1
  have hgCont (x : X) := (hW x).1.2.2.1
  have hgSmooth (x : X) := (hW x).1.2.2.2.1
  have hgSlice (x : X) (t : ℝ) (ht : t ∈ Ioc 0 (T x)) : IsSmoothGauge S (g x t) :=
    contDiff_torus_slice (f := fun s => gaugeMatrix S (g x s)) (hgSmooth x) ht
  have hU (x : X) := (hW x).1.2.2.2.2.2.2.1
  have hgInv (x : X) := (hW x).1.2.2.2.2.2.2.2.1
  choose As A₀ hAs hA₀ hFlow using fun x => (hW x).1.2.2.2.2.2.1
  have hTrace (x : X) :
      ∃ W : ℝ → TestDual Conn, IsContNegHolderOn (-κ) (Icc 0 (T x)) W ∧
        W 0 = A₀ x ∧ ∀ t ∈ Ioc 0 (T x), IsRepresentedBy (W t) (B x t) := (hFlow x).2.2
  choose W hWcont hW₀ hWrep using hTrace
  have hA₀m (φ : testFunctions) : Measurable[_, borel Conn] (fun x => A₀ x φ) := by
    have hm := measurable_testedTrace_of_negHolder_internal hκ (by linarith) T hTm hT
      B hBmeas W hWcont hWrep φ
    simpa only [hW₀] using hm
  let P (x : X) := (1 + D) * K x
  have hP (x : X) : 0 ≤ P x := by dsimp [P]; positivity [hK x]
  have hRU (x : X) := preparation_rough_jets_internal S hκ hκ' (hT₁ x)
    (zero_le_one.trans (hK x)) hD.le (hWin x) (hAm x) (hW x).1 (hJetBound x)
    ((hGsmall' x).trans (by simpa using ENNReal.ofReal_le_ofReal hc₁))
  have hQ (x : X) := preparation_smooth_curvature_one_internal S (T := T x) hC₀ (Bs x)
  have hQfin (x : X) : curvNorm S (Bs x) (fun t => curvature S (Bs x t)) 0 (T x) 1 ≠ ⊤ :=
    ne_top_of_le_ne_top (hGfin x) ((le_add_self).trans (hQ x))
  have hQreal (x : X) : 1 + (curvNorm S (Bs x) (fun t => curvature S (Bs x t)) 0 (T x) 1).toReal
      ≤ (G x).toReal := by
    simpa only [ENNReal.toReal_add ENNReal.one_ne_top (hQfin x), ENNReal.toReal_one]
      using ENNReal.toReal_mono (hGfin x) (hQ x)
  have hPsmall (x : X) : T x ^ ((1 - κ) / 2) * P x ≤ 1 := by
    have hP' : T x ^ ((1 - κ) / 2) * K x ≤ c := by
      calc
        _ ≤ (G x).toReal * (T x ^ ((1 - κ) / 2) * K x) :=
          le_mul_of_one_le_left
            (mul_nonneg (Real.rpow_nonneg (hT x).le _) (zero_le_one.trans (hK x)))
            ((le_add_of_nonneg_right ENNReal.toReal_nonneg).trans (hQreal x))
        _ = (G x).toReal * T x ^ ((1 - κ) / 2) * K x := (mul_assoc _ _ _).symm
        _ ≤ c := hGsmall x
    calc
      _ = (T x ^ ((1 - κ) / 2) * K x) * (1 + D) := by dsimp [P]; ring
      _ ≤ (1 + D)⁻¹ * (1 + D) :=
        mul_le_mul_of_nonneg_right (hP'.trans (hcHiggs.trans (min_le_left ..)))
          (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hCurv (x : X) (t : ℝ) (ht : t ∈ Ioc 0 (T x)) (y : Torus2) :=
    preparation_pointwise_curvature_internal S ht.1 (hP x)
      ((mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht.1.le ht.2 (by linarith)) (hP x)).trans
        (hPsmall x)) (hgSlice x t ht) (hgInv x t ht)
      ((contDiff_torusLift_slice (hWin x).1 (Ioc_subset_Icc_self ht)).of_le (by simp))
      ((contDiff_torusLift_slice (hU x) ht).of_le (by simp)) y (hRU x t ht y).1
      (hRU x t ht y).2.1 (hRU x t ht y).2.2
  have hTwice (x : X) : 2 * (((1 + D) / 2) * T x ^ (-(2 * a))) = P x := by
    dsimp [P, K]
    ring
  have hInit (x : X) : IsInitialClassFlow S κ (T x) (A₀ x) (B x) := by
    apply isInitialClassFlow_of_rough_curvature_comparison S hκ (hT₁ x).2
      (K := P x / 2) (by positivity [hP x]) (hWin x) (hFlow x)
    simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hCurv x
  have hTmin (x : X) :
      T x ≤ (min (timeScale1 S ε δ r γ₀ (z x).Aplus (Φ x)) (timeScale2 S ε (z x).Aplus)).toReal :=
    (hTH x).le.trans (ENNReal.toReal_mono
      (AdmissibleRestart.min_timeScale_ne_top S ε δ r γ₀ _ _) (min_le_left _ _))
  have hLB (x : X) : lossFactor S C₀ ϰ (T x) (B x) ≤ ENNReal.ofReal (T x ^ (-α)) := by
    apply hLoss (hBs x) (hFlow x).2.1 hε hεLoss' (hT x) (hTε x) (hTmin x)
    simpa only [hTwice x] using hCurv x
  have hHiggs (x : X) :
      ∃ w : TestDual V, IsGaugeActionHiggs S κ (g x 0) (z x).Hminus w ∧
        w ∈ negHolderSpace (-κ) ∧
        covHolderNorm (higgsAct S) κ (-κ) (T x) (B x) w ≤ ENNReal.ofReal (K x) := by
    let B' (t : ℝ) := S.matrixGaugeActionConn (g x t) (Bs x t + U x t)
    have hBe : EqOn B' (B x) (Ioc 0 (T x)) :=
      fun t ht => preparation_matrixGauge_eq_internal S (hgSlice x t ht) (hgInv x t ht)
    have hInitial : IsInitialClassFlow S κ (T x) (A₀ x) B' := by
      obtain ⟨⟨hpos, hflow, W', hW', hW'₀, hrep⟩, ⟨M, hM⟩, N, hN⟩ := hInit x
      have hFlow' : IsYMFlowOn S (Ioc 0 (T x)) B' := by
        apply IsYMFlowOn.of_locally_eqOn
        intro t _
        exact ⟨univ, isOpen_univ, mem_univ t, B x, by simpa only [inter_univ],
          by simpa only [inter_univ] using hBe⟩
      exact ⟨⟨hpos, hFlow', W', hW', hW'₀, fun t ht => hBe ht ▸ hrep t ht⟩,
        ⟨M, fun t ht => hBe ht ▸ hM t ht⟩, N, fun t ht => hBe ht ▸ hN t ht⟩
    let N := curvNorm S (B x) (fun t => curvature S (B x t)) 0 (T x) 0
    have hN : 1 + N ≤ ENNReal.ofReal (T x ^ (-α)) :=
      (preparation_curvature_zero_le_loss_internal S hC₀ (B x)).trans (hLB x)
    have hNfin : N ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans hN)
    have hNreal : 1 + N.toReal ≤ T x ^ (-α) := by
      simpa only [ENNReal.toReal_add ENNReal.one_ne_top hNfin, ENNReal.toReal_one] using
        ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg (hT x).le _) hN
    have hNe := preparation_curvNorm_congr_internal S hBe
    let M := covHolderNorm (higgsAct S) κ (-κ) (T x) (Bs x) (z x).Hminus
    have hM : M ≤ ENNReal.ofReal ((L x : ℝ) ^ a) :=
      (covHolderNorm_le_globalCovHolderNorm_of_restartHorizon S (hBs x) (hTH x).le
        (z x).Hminus).trans ((hH x).trans_eq (hLpow x))
    have hMreal := ENNReal.toReal_le_of_le_ofReal
      (Real.rpow_nonneg (zero_lt_one.trans_le (hL x)).le a) hM
    have hP' : (1 + (curvNorm S (Bs x) (fun t => curvature S (Bs x t)) 0 (T x) 1).toReal) *
        (P x * T x ^ ((1 - κ) / 2)) ≤ cH := by
      calc
        _ ≤ (G x).toReal * (P x * T x ^ ((1 - κ) / 2)) :=
          mul_le_mul_of_nonneg_right (hQreal x) (by positivity [hP x, hT x])
        _ = ((G x).toReal * T x ^ ((1 - κ) / 2) * K x) * (1 + D) := by dsimp [P]; ring
        _ ≤ (cH / (1 + D)) * (1 + D) :=
          mul_le_mul_of_nonneg_right ((hGsmall x).trans (hcHiggs.trans (min_le_right ..)))
            (by positivity)
        _ = cH := div_mul_cancel₀ _ (by positivity)
    have unweight {t e m : ℝ} (ht : 0 < t) (hh : t ^ e * m ≤ P x) : m ≤ P x * t ^ (-e) := by
      rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos ht e), mul_comm]
      exact hh
    obtain ⟨w, hAct, hw, hwNorm⟩ := hTransfer (hT x) (hT₁ x).2 (hWin x) (hU x)
      (hgHolder x) (hgSmooth x) (hgCont x 0 ⟨le_rfl, (hT x).le⟩)
      (hW x).1.2.2.2.2.1 hInitial (hNe.trans_ne hNfin) (hHm x)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hM) (hP x)
      (fun t ht y => unweight ht.1 (hRU x t ht y).1)
      (fun t ht y j => unweight ht.1 ((hRU x t ht y).2.1 j j)) hP'
    refine ⟨w, hAct, hw, ?_⟩
    rw [← preparation_covHolderNorm_congr_internal S (κ := κ) hBe]
    refine hwNorm.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hNe]
    exact (AdmissibleRestart.le_mul_rpow_neg_add_of_le_inv (hT x) (hInv x)
      ha.le hCH.le (by positivity : 0 ≤ 1 + N.toReal) hNreal hMreal le_rfl).trans
      (hHiggsPower (hT x) ((hTε x).trans hεH'))
  choose Hrough hActR hMemR hNormR₂ using hHiggs
  have hNormR (x : X) : covHolderNorm (higgsAct S) κ (-κ) (T x) (B x) (Hrough x) ≤
      ENNReal.ofReal (T x ^ (-γ₀⁻¹)) :=
    (hNormR₂ x).trans (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_ge (hT x) (hT₁ x).2 (by linarith)))
  have hΦm : Measurable[_, borel V] (fun p : X × Torus2 => Φ p.1 p.2) := by
    borelize V
    have h := measurable_uncurry_of_continuous_of_measurable (u := fun y x => Φ x y)
      (fun x => (Φ x).continuous) (fun y => (hSm y).2)
    exact h.comp (measurable_snd.prodMk measurable_fst)
  obtain ⟨H₀, hActH, hH₀m, hRegm⟩ := preparation_gaugedHiggs_internal S hκ (by linarith)
    (fun x => g x 0) (fun x => hgHolder x 0 ⟨le_rfl, (hT x).le⟩)
    (hgm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
    Φ (fun x => (hAdm x).2.2.1) hΦm _ Hrough hHm (fun φ => (hRm φ).2) hActR
  let f (x : X) (y : Torus2) := S.ρ (g x 0 y) (Φ x y)
  have hReg (x : X) : eLpNorm (f x) (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (T x ^ (-γ₀⁻¹)) := by
    have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (AdmissibleRestart.timeScale1_le_ofReal_eps S ε δ r γ₀ (z x).Aplus (Φ x))
    rw [eLpNorm_rho_apply_comp_of_isHolderGauge S (hgHolder x 0 ⟨le_rfl, (hT x).le⟩)]
    exact AdmissibleRestart.eLpNorm_le_of_le_timeScale1 S hγ₀ (hT x)
      ((hTmin x).trans (ENNReal.toReal_mono hfin (min_le_left _ _)))
  have hSplit (x : X) : IsHiggsDataSplit r (H₀ x) (f x) (Hrough x) := by
    have hg₀ := hgHolder x 0 ⟨le_rfl, (hT x).le⟩
    obtain ⟨M, hM⟩ := S.exists_holderWith_representationOperator hg₀
    have hc : Continuous (f x) := (hM.continuous
      (Real.toNNReal_pos.mpr (by linarith : 0 < 1 - κ))).clm_apply (Φ x).continuous
    exact ⟨hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      (hActH x).2.1, (hMemR x).1⟩
  have hHiggsBudget (x : X) :
      ENNReal.ofReal (T x ^ (1 / 2 : ℝ)) * eLpNorm (f x) (ENNReal.ofReal r) volume ≤
        ENNReal.ofReal (T x ^ ((γ₀ - 2) / 100)) := by
    have hExp : (γ₀ - 2) / 100 ≤ 1 / 2 - γ₀⁻¹ := by
      change 2 < γ₀ at hγgt
      change γ₀ < 3 at hγlt
      have hInvγ : γ₀⁻¹ * γ₀ = 1 := inv_mul_cancel₀ hγ₀.ne'
      apply (mul_le_mul_iff_right₀ hγ₀).mp
      calc
        _ ≤ (γ₀ - 2) / 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hγgt.le) (show 0 ≤ 50 - γ₀ by linarith)]
        _ = _ := by linarith [hInvγ]
    refine (mul_le_mul' le_rfl (hReg x)).trans ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (hT x).le _), ← Real.rpow_add (hT x)]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_ge (hT x) (hT₁ x).2 (by linarith))
  have hSameGauge (x : X) :
      RoughSameGaugeHeatBounds S κ C₀ (T x) (K x) Krough (Bs x) (B x) (g x) (g x 0) := by
    intro t ht β hβ p hp
    dsimp only
    have hSmallFor {b : ℝ} (hb : cCompare ≤ b) :=
      (hGsmall' x).trans (ENNReal.ofReal_le_ofReal (hcCompare.trans hb))
    have hCurvedConst : ENNReal.ofReal DCurved ≤ ENNReal.ofReal Krough :=
      ENNReal.ofReal_le_ofReal (le_max_of_le_right (le_max_left _ _))
    have hAdjointConst : ENNReal.ofReal DAdjoint ≤ ENNReal.ofReal Krough :=
      ENNReal.ofReal_le_ofReal (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    have hHiggsConst : ENNReal.ofReal DHiggs ≤ ENNReal.ofReal Krough :=
      ENNReal.ofReal_le_ofReal (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
    refine ⟨?_, ?_, ?_⟩
    · intro v₀ w₀ v' w hAct hv hw
      obtain ⟨hDiff, hSize⟩ := hCompareHiggs (hT₁ x) (hWin x) (hK x)
        (hSmallFor ((min_le_right ..).trans (min_le_right ..))) (hJetBound x)
        (hW x).1 t ht β hβ p hp hAct hv hw
      exact ⟨hDiff.trans (by gcongr), hSize.trans (by gcongr)⟩
    · intro v₀ w₀ v' w hAct hv hw
      obtain ⟨hDiff, hSize⟩ := hAdjoint (hT₁ x) (hWin x) (hK x)
        (hSmallFor ((min_le_right ..).trans (min_le_left ..))) (hJetBound x)
        (hW x).1 t ht β hβ p hp hAct hv hw
      exact ⟨hDiff.trans (by gcongr), hSize.trans (by gcongr)⟩
    · intro v₀ w₀ v' w hAct hv hw
      have hDiff := hCurved (hT₁ x) (hWin x) (hK x)
        (hSmallFor (min_le_left ..)) (hJetBound x) (hW x).1 t ht β hβ p hp hAct hv hw
      exact hDiff.trans (by gcongr)
  obtain ⟨C, H, hDet, hCm, hHm'⟩ := hPair T B A₀ H₀ Hrough f hTm
    (fun x => ⟨hT₁ x, preparation_deterministicBackground_internal S (hInit x), hSplit x, by
      simpa only [deterministicSmallness, one_div] using hSmallPair (hT x) ((hTε x).trans hεPair')
        ((AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ (T x) (B x)).trans (hLB x))
        (hReg x) (hNormR x)⟩) hBmeas hH₀m hRegm
  obtain ⟨Bext, hExt, hAgree, hExtm⟩ :=
    exists_measurable_roughYMFlow_extend_internal S T hTm hT B
      (fun x => (hFlow x).2.1) hBmeas
  obtain ⟨q, p', p, hKernels, hKernelsm, hpm⟩ := measurable_preparationKernels_internal S T B
    hTm (fun x => ⟨hT x, (hFlow x).2.1⟩) hBmeas
  let d (x : X) : Prepared S :=
    ⟨Bs x, B x, g x, A₀ x, H₀ x, Hrough x, C x, H x, q x, p' x, p x⟩
  refine ⟨d, Bext, ⟨fun φ => ⟨hA₀m φ, (hH₀m φ).1⟩, ?_, hHm', hExtm, hgm, ?_, hpm⟩,
    fun φ => (hH₀m φ).2, ?_⟩
  · rintro D' (rfl | rfl | rfl)
    · exact hBsm
    · exact hBmeas
    · exact hCm
  · rintro D' (rfl | rfl)
    · exact hKernelsm q (Or.inl rfl)
    · exact hKernelsm p' (Or.inr rfl)
  · intro x
    have hAs' : IsRepresentedBy (As x) (z x).Aplus := by simpa only [(hBs x).2] using hAs x
    have hExtend := preparation_initialClass_extend_internal S hκ (by linarith [hT x])
      (hInit x) (hExt x) (hAgree x)
    have hPrepared : IsPrepared S ϰ (cap x) (z x) (d x) :=
      ⟨As x, torusContinuousTestDual (Φ x), hAs', isRepresentedBy_torusContinuousTestDual _,
        hBs x, hA₀ x, (hActH x).1, hActR x, hInit x, hgHolder x, hgSlice x, hgCont x,
        (hDet x).1, (hDet x).2.1, (hDet x).2.2, (hKernels x).1, (hKernels x).2.1,
        (hKernels x).2.2⟩
    have hInitH := (hActH x).2.2
    obtain ⟨_, _, hInitialHNorm⟩ :=
      (hInit x).exists_scalarPropagation_covHolderNorm_lt_top S hκ hκ' (hT₁ x).2 hInitH
    have hInitA : A₀ x ∈ negHolderSpace (-κ) := by
      rw [← hW₀ x]
      exact (hWcont x).1 0 ⟨le_rfl, (hT x).le⟩
    have hSmooth100 := (preparation_gronwall_hundred_internal S C₀ ϰ (T x) (Bs x)).trans
      (hSmoothLoss (hBs x) hε hε100' hεhalf (hT x) (hTmin x))
    have hInverseBudget := AdmissibleRestart.rpow_le_rpow_neg_of_le_inv (hT x) (hInv x) ha.le
    have hSmoothHiggsNorm := ((covHolderNorm_le_globalCovHolderNorm_of_restartHorizon S (hBs x)
      (hTH x).le (z x).Hminus).trans ((hH x).trans_eq (hLpow x))).trans
      (ENNReal.ofReal_le_ofReal hInverseBudget)
    have hMixed := preparation_higgsMixed_internal S hκ hκ' (hT₁ x) (hWin x)
      (hHm x) hSmoothHiggsNorm
    have hSlab : PreparedSlabBounds S C₀ ϰ a γ₀ (T x) (z x) (d x) := by
      unfold PreparedSlabBounds
      rw [show -2 * a = -(2 * a) by ring]
      exact ⟨⟨hInitA, hInitH, B x, hInit x, hInitialHNorm⟩, hLB x, hSplit x,
        max_le (hReg x) (hNormR x), hSmooth100, hJetBound x, hHiggsBudget x, hNormR₂ x, hMixed⟩
    refine ⟨⟨hPrepared, hAgree x, hExtend, hLB x⟩, hSlab, ?_⟩
    unfold HasIterationWitness
    change ∃ U' L', RoughAdmissibleWitness S κ C₀ (T x) (T x ^ (-2 * a)) Krough
      (Bs x) (z x).Aminus (B x) U' L' (g x) (g x 0) ∧
      RoughSameGaugeHeatBounds S κ C₀ (T x) (T x ^ (-2 * a)) Krough
        (Bs x) (B x) (g x) (g x 0)
    rw [show -2 * a = -(2 * a) by ring]
    exact ⟨U x, v x, Proofs.roughAdmissibleWitness_mono_const S (zero_le_one.trans (hK x))
      (le_max_left _ _) (hW x).1, hSameGauge x⟩

/-- Internal (#100; C7). Extract the order-zero curvature loss from the Gronwall factor. -/
private theorem forecast_curvNorm_le_gronwall_internal (S : YMHSetting n 𝔤 V)
    {C₀ T : ℝ} (hC₀ : 0 ≤ C₀) (B : ℝ → Torus2 → Conn) {j k : ℕ}
    (hj : j ≤ 2) (hk : k ≤ 10) :
    (1 + curvNorm S B (fun t => curvature S (B t)) 0 T j) ^ k ≤
      gronwallPertLoss S C₀ T B 10 := by
  let F := fun t => curvature S (B t)
  let Q := 1 + curvNorm S B F 0 T 2
  have hQ : 1 ≤ Q := le_self_add
  exact (pow_le_pow_left' (add_le_add_right (curvNorm_mono_k S B F 0 T hj) 1) k).trans
    ((pow_le_pow_right₀ hQ hk).trans (le_mul_of_one_le_left' (one_le_gronwallFactor hC₀ F 0 T)))

/-- Internal (#100; C7). Read a word at a positive endpoint from its continuity norm. -/
private theorem forecast_continuity_word_internal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {t a M p : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    {B : ℝ → Torus2 → Conn} {u : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 t ×ˢ univ))
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 t ×ˢ univ))
    (hN : deterministicContinuityNorm act B t a u ≤ ENNReal.ofReal (M * t ^ p))
    (w : List (Fin 2)) (hw : w.length ≤ 2) (x : Torus2) :
    ‖covariantDerivativeWord act (B t) (u t) w x‖ ≤
      M * t ^ (p - ((w.length : ℝ) + a) / 2) := by
  let j : Fin 3 := ⟨w.length, by omega⟩
  have hJet := Proofs.shortTime_weightedForceJet_le_of_continuityNorm act ht hB hu
    (hN.trans_lt ENNReal.ofReal_lt_top) t ⟨ht, le_rfl⟩ x j
  have hWord : ‖covariantDerivativeWord act (B t) (u t) w x‖ ≤
      deterministicForceJetSize act (B t) (u t) x w.length := by
    unfold deterministicForceJetSize
    refine List.single_le_sum ?_ _
      (List.mem_map.mpr ⟨w, Proofs.mem_covariantDerivativeWords_iff.mpr rfl, rfl⟩)
    rintro _ hm
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
    exact norm_nonneg _
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hN
  rw [ENNReal.toReal_ofReal (mul_nonneg hM (Real.rpow_nonneg ht.le _))] at hReal
  rw [Real.rpow_sub ht, ← mul_div_assoc]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos ht _)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hWord (Real.rpow_nonneg ht.le _)).trans (hJet.trans hReal)

/-- Internal (#100; C7). The prepared connection jump has a cap bound independent of
the rough witness coefficient. The rough Higgs row is estimated by the weak slab budget. -/
theorem forecastWeakConnectionJump_internal_thm (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, ∀ᶠ a : ℝ in 𝓝[>] 0,
      ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
        ∃ ε₀ > (0 : ℝ), ∃ D > (0 : ℝ),
          ∀ (T : ℝ≥0) (z : Split 𝔤 V) (d : Prepared S),
            (T : ℝ) ∈ Ioc 0 ε₀ → IsPrepared S ϰ T z d →
            PreparedSlabBounds S C₀ ϰ a γ₀ T z d →
            let t := (T : ℝ)
            let α := deltaLossOf ϰ
            (⨆ y, ‖d.C t y‖) ^ 2 ≤ D * t ^ (-2 * α) *
              (t ^ (1 - 4 / rOf ϰ - 4 / γ₀) + t ^ (1 - 2 * kappaOf ϰ - 8 * a)) := by
  filter_upwards [exists_deterministicSystemSol_with_estimates S, eventually_ge_atTop (0 : ℝ)]
    with C₀ hEx hC₀
  filter_upwards [preparation_parameter_bounds_internal] with γ₀ hParams
  obtain ⟨_, hParams⟩ := hParams
  filter_upwards [hParams] with a hParams
  obtain ⟨_, _, hParams⟩ := hParams
  filter_upwards [hParams, hEx, deterministicSystemSol_eqOn_of_continuityNorm_lt_top S]
    with ϰ hParams hEx hUni
  obtain ⟨_, _, _, _, _, _, _, hReg, hRough⟩ := hParams
  obtain ⟨c, hc, K, hK, hEx⟩ := hEx
  obtain ⟨e, he, hSmall⟩ := AdmissibleRestart.exists_higgs_smallness_threshold hc.1 hReg hRough
  refine ⟨min e 1, lt_min he zero_lt_one, 2 * K ^ 2, by positivity, ?_⟩
  intro T z d ht hd hw t α
  let κ := kappaOf ϰ
  let r := rOf ϰ
  let f x := S.ρ (d.g 0 x) (z.Hplus x)
  have hT : 0 < t := ht.1
  have hT₁ : t ≤ 1 := ht.2.trans (min_le_right _ _)
  obtain ⟨_, _, _, _, _, _, _, _, hB, _, _, _, hSol, hCfin, hHfin, _⟩ := hd
  obtain ⟨_, hLoss, hSplit, hData, _, _, _, hR, _⟩ := hw
  let A := eLpNorm f (ENNReal.ofReal r) volume
  let R := covHolderNorm (higgsAct S) κ (-κ) t d.B d.Hrough
  have hA : A ≤ ENNReal.ofReal (t ^ (-γ₀⁻¹)) := (le_max_left _ _).trans hData
  have hR₀ : R ≤ ENNReal.ofReal (t ^ (-γ₀⁻¹)) := (le_max_right _ _).trans hData
  have hR₂ : R ≤ ENNReal.ofReal (t ^ (-2 * a)) := hR
  have hLoss10 := (AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ t d.B).trans hLoss
  have hs : deterministicSmallness S C₀ κ r t d.B f d.Hrough ≤ ENNReal.ofReal c := by
    simpa only [deterministicSmallness, one_div] using
      hSmall hT (ht.2.trans (min_le_left _ _)) hLoss10 hA hR₀
  have hBg := preparation_deterministicBackground_internal S hB
  obtain ⟨C, H, hSol', _, _, hC', hH', _⟩ := hEx hT hT₁ hBg hSplit hs
  have hC := hC'.trans (mul_le_mul'
    (mul_le_mul' le_rfl hLoss10) (add_le_add
      (mul_le_mul' le_rfl (pow_le_pow_left' hA 2))
      (mul_le_mul' le_rfl (pow_le_pow_left' hR₂ 2))))
  have hH := hH'.trans (mul_le_mul'
    (mul_le_mul' le_rfl ((forecast_curvNorm_le_gronwall_internal S hC₀ d.B
      (T := t) (j := 1) (k := 2) (by decide) (by decide)).trans hLoss10))
    (add_le_add (mul_le_mul' le_rfl hA) hR₀))
  have heq := (hUni hT hT₁ hBg hSol hSol' hCfin (hC.trans_lt (by finiteness))
    hHfin (hH.trans_lt (by finiteness)) t ⟨hT, le_rfl⟩).1
  let p := 1 / 2 - 2 / r - 2 / γ₀
  let q := 1 / 2 - κ - 4 * a
  have hMul (p q : ℝ) :
      ENNReal.ofReal (t ^ p) * ENNReal.ofReal (t ^ q) = ENNReal.ofReal (t ^ (p + q)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _), ← Real.rpow_add hT]
  have hSq (p : ℝ) : ENNReal.ofReal (t ^ p) ^ 2 = ENNReal.ofReal (t ^ (2 * p)) := by
    rw [pow_two, hMul, two_mul]
  have hCont : deterministicContinuityNorm (oneFormAct S.bracket) d.B t 0 C ≤
      ENNReal.ofReal ((K * t ^ (-α)) * (t ^ p + t ^ q)) := by
    refine hC.trans_eq ?_
    rw [hSq, hSq, hMul, hMul]
    have hp : 1 / 2 - 2 / r + 2 * -γ₀⁻¹ = p := by dsimp [p]; ring
    have hq : 1 / 2 - κ + 2 * (-2 * a) = q := by dsimp [q]; ring
    rw [hp, hq, ← ENNReal.ofReal_add (Real.rpow_nonneg hT.le _) (Real.rpow_nonneg hT.le _),
      ← ENNReal.ofReal_mul hK.le, ← ENNReal.ofReal_mul (by positivity)]
  have hPoint (x : Torus2) : ‖d.C t x‖ ≤ (K * t ^ (-α)) * (t ^ p + t ^ q) := by
    rw [heq]
    have h := forecast_continuity_word_internal (oneFormAct S.bracket) hT
      (M := (K * t ^ (-α)) * (t ^ p + t ^ q)) (p := 0) (by positivity)
      hB.1.2.1.1 hSol'.2.1.1 (by simpa only [Real.rpow_zero, mul_one] using hCont)
      [] (by simp) x
    simpa only [List.length_nil, Nat.cast_zero, add_zero, zero_div, sub_zero,
      covariantDerivativeWord, Real.rpow_zero, mul_one] using h
  have hSup : (⨆ y, ‖d.C t y‖) ≤ (K * t ^ (-α)) * (t ^ p + t ^ q) := ciSup_le hPoint
  calc
    _ ≤ ((K * t ^ (-α)) * (t ^ p + t ^ q)) ^ 2 :=
      pow_le_pow_left₀ (Real.iSup_nonneg fun _ => norm_nonneg _) hSup 2
    _ = K ^ 2 * t ^ (-2 * α) * (t ^ p + t ^ q) ^ 2 := by
      rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hT.le,
        show -α * (↑(2 : ℕ) : ℝ) = -2 * α by ring]
    _ ≤ K ^ 2 * t ^ (-2 * α) * (2 * ((t ^ p) ^ 2 + (t ^ q) ^ 2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (t ^ p - t ^ q)])
        (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hT.le _))
    _ = _ := by
      rw [← Real.rpow_mul_natCast hT.le, ← Real.rpow_mul_natCast hT.le]
      have hp : p * (↑(2 : ℕ) : ℝ) = 1 - 4 / r - 4 / γ₀ := by dsimp [p]; ring
      have hq : q * (↑(2 : ℕ) : ℝ) = 1 - 2 * κ - 8 * a := by dsimp [q]; ring
      rw [hp, hq]
      ring

/-- Internal (#100; C7). The curl and codifferential squares on a fixed ordinary
history have a common inverse-cap estimate. -/
theorem ordinaryForecastSquareControls_internal_thm (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, ∀ᶠ γ₁ : ℝ in 𝓝[>] 4,
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ ε₀ > (0 : ℝ), ∀ Krough > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ δ > (0 : ℝ),
    ∀ χ ∈ dyadicCutoffClass, ∀ ρ ∈ mollifierClass,
    ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Noise),
      IsCylindricalWiener 𝓕 P W →
      ∀ (b : RestartState S ϰ a ε δ γ₀) (d : Prepared S)
        (Bext Bstar : ℝ → Torus2 → Conn) (u : Ω → ℝ → Torus2 → Conn),
        let T := stateCap S ϰ a ε δ γ₀ b
        let z := b.val.1
        let zstar := plannedSplit d T
        let t := forecastCap S ϰ ε δ γ₀ γ₁ zstar.Aplus zstar.Hplus
        0 < T → 0 < t →
        IsCapPreparation S C₀ ϰ T z d Bext →
        PreparedSlabBounds S C₀ ϰ a γ₀ T z d →
        HasIterationWitness S C₀ ϰ a Krough T z d →
        IsSmoothYMFlowFrom S zstar.Aplus Bstar →
        (∀ᵐ sample ∂P, ∃ (U : ℝ → TestDual Conn) (Z : ℝ → TestDual V),
          IsLinearLimit ϰ T χ ρ d.q d.p (W sample) U Z ∧
          IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) t Bstar (U T) (u sample)) →
        let f := fun sample => ∫ y, ‖covariantCurl S (Bstar t) (u sample t) y‖ ^ 2
        let g := fun sample => ∫ y, ‖covCodiff S.bracket (Bstar t) (u sample t) y‖ ^ 2
        Integrable f P ∧ Integrable g P ∧ (∫ sample, f sample + g sample ∂P) ≤ C * (t : ℝ)⁻¹ := by
  filter_upwards [roughJumpForecastSquare_uniform_internal_thm.{uLaw, _, _} S,
    forecastWeakConnectionJump_internal_thm S] with C₀ hRough hJump
  filter_upwards [hRough, hJump, preparation_parameter_bounds_internal] with γ₀ hRough hJump hP
  obtain ⟨_, hP⟩ := hP
  filter_upwards [hRough] with γ₁ hRough
  filter_upwards [hRough, hJump, hP, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 64 by norm_num)]
    with a hRough hJump hP ha
  obtain ⟨_, _, hP⟩ := hP
  filter_upwards [hRough, hJump, hP, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)]
    with ϰ hRough hJump hP hϰ
  obtain ⟨hκ₀, _, _, _, hα₀, hαa, _, _, hRoughGap⟩ := hP
  let κ := kappaOf ϰ
  let α := deltaLossOf ϰ
  have hκ : κ ≤ 1 / 8 := (pow_le_of_le_one hϰ.1.le (by linarith [hϰ.2])
    (by decide : (64 : ℕ) ≠ 0)).trans hϰ.2.le
  have hα : α < a := hαa
  have hr : (rOf ϰ)⁻¹ = κ ^ 2 := by
    dsimp only [rOf, κ, kappaOf]
    rw [zpow_neg, inv_inv, ← pow_mul]
    rfl
  have hr' : 4 / rOf ϰ ≤ κ := by
    rw [div_eq_mul_inv, hr]
    nlinarith [mul_nonneg hκ₀.le (sub_nonneg.mpr hκ)]
  have hReg : 0 ≤ 2 - 4 * α - κ - 4 / rOf ϰ - 4 / γ₀ := by
    have hGap : 0 < (1 - κ) / 2 - γ₀⁻¹ - α := hRoughGap
    simp only [div_eq_mul_inv] at hr' hGap ⊢
    linarith only [hr', hGap]
  obtain ⟨eR, heR, hRough⟩ := hRough
  obtain ⟨eJ, heJ, D, hD, hJump⟩ := hJump
  let M := max D (2 * (2 * α))⁻¹
  have hM : 0 < M := hD.trans_le (le_max_left _ _)
  refine ⟨min eR (min eJ (1 / 128)), lt_min heR (lt_min heJ (by norm_num)), ?_⟩
  intro Krough hK
  obtain ⟨C, hC, hSquare⟩ := hRough Krough hK
  refine ⟨C * (3 + 4 * M), by positivity, ?_⟩
  intro ε hε δ hδ χ hχ ρ hρ Ω mΩ P pP 𝓕 W hW b d Bext Bstar u T z zstar t
    hT ht hPrep hSlab hWitness hBstar hu f g
  have hT₀ : 0 < (T : ℝ) := NNReal.coe_pos.mpr hT
  have ht₀ : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hCap (A : Torus2 → Conn) (H : Torus2 → V) (L : ℕ) :
      (capOf S ε δ (rOf ϰ) γ₀ A H L : ℝ) ≤ ε := by
    rw [capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg]
    exact AdmissibleRestart.restartHorizon_le_eps S δ (rOf ϰ) γ₀ L hε.1.le A H
  have hTε := hCap z.Aplus z.Hplus b.val.2
  have htε := hCap zstar.Aplus zstar.Hplus (forecastIndex S ϰ γ₁ zstar.Aplus zstar.Hplus)
  have he := hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hT' : (T : ℝ) ∈ Ioc 0 (1 / 128) := ⟨hT₀, hTε.trans he⟩
  have ht' : (t : ℝ) ∈ Ioc 0 (1 / 128) := ⟨ht₀, htε.trans he⟩
  have hL' : (T : ℝ) ≤ (b.val.2 : ℝ)⁻¹ := by
    dsimp only [T, stateCap, capOf]
    rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]
    exact AdmissibleRestart.toReal_min_ofReal_inv_le_inv _ (Nat.cast_nonneg _)
  have hL : (b.val.2 : ℝ) ≤ (T : ℝ)⁻¹ := by
    have hp : (0 : ℝ) < b.val.2 := by exact_mod_cast (zero_lt_one.trans_le b.property.1)
    simpa only [inv_inv] using inv_le_inv₀ (inv_pos.mpr hp) hT₀ |>.2 hL'
  classical
  let U (sample : Ω) := if h : ∃ F Z, IsLinearLimit ϰ T χ ρ d.q d.p (W sample) F Z ∧
      IsCovHeatPropagationCurv S S.bracket κ t Bstar (F T) (u sample) then h.choose T else 0
  have hU : ∀ᵐ sample ∂P, ∃ F Z,
      IsLinearLimit ϰ (↑T - 0) χ ρ (fun r y v x => d.q (0 + r) y (0 + v) x)
        (fun r y v x => d.p (0 + r) y (0 + v) x) (fun r => W sample (0 + r) - W sample 0) F Z ∧
      U sample = F (↑T - 0) ∧
      IsCovHeatPropagationCurv S S.bracket κ t Bstar (U sample) (u sample) := by
    filter_upwards [hu] with sample hs
    have h : ∃ F Z, IsLinearLimit ϰ T χ ρ d.q d.p (W sample) F Z ∧
        IsCovHeatPropagationCurv S S.bracket κ t Bstar (F T) (u sample) := hs
    obtain ⟨Z, hZ, hp⟩ := h.choose_spec
    simpa only [sub_zero, zero_add, hW.zero, U, dite_eq_left h] using
      (show ∃ F Z, IsLinearLimit ϰ T χ ρ d.q d.p (W sample) F Z ∧ h.choose T = F T ∧
        IsCovHeatPropagationCurv S S.bracket κ t Bstar (h.choose T) (u sample) from
        ⟨h.choose, Z, hZ, rfl, hp⟩)
  have hPrep' : IsCapPreparation S C₀ ϰ (Real.toNNReal (T : ℝ)) z d Bext := by
    simpa only [Real.toNNReal_coe] using hPrep
  obtain ⟨hf, hg, hBound⟩ := hSquare ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ δ hδ
    P 𝓕 W hW χ hχ ρ hρ T t 0 z b.val.2 (forecastIndex S ϰ γ₁ zstar.Aplus zstar.Hplus)
    d zstar.Aplus zstar.Hplus Bext Bstar hT' ht' ⟨le_rfl, by positivity⟩
    le_rfl le_rfl b.property hPrep' hWitness hBstar U u hU
  have hε₁ : ε ∈ Icc 0 1 := ⟨hε.1.le, he.trans (by norm_num)⟩
  have hBs := hPrep.1.choose_spec.choose_spec.2.2.1
  have hIn := roughJump_smooth_dissipation_internal S hBs hε₁ hT₀
    (η := 2 * α) (by positivity) le_rfl
  have hOut := roughJump_smooth_dissipation_internal S hBstar hε₁ ht₀
    (η := 2 * α) (by positivity) le_rfl
  have hJ := hJump T z d ⟨hT₀, hTε.trans (hε.2.trans
    ((min_le_right _ _).trans (min_le_left _ _)))⟩ hPrep.1 hSlab
  refine ⟨hf, hg, hBound.trans ?_⟩
  have hJ' : (⨆ y, ‖zstar.Aplus y - d.B T y‖) ^ 2 ≤ D * (T : ℝ) ^ (-2 * α) *
      ((T : ℝ) ^ (1 - 4 / rOf ϰ - 4 / γ₀) + (T : ℝ) ^ (1 - 2 * κ - 8 * a)) := by
    simpa only [zstar, plannedSplit, Pi.add_apply, add_sub_cancel_left] using hJ
  have hRpow (p : ℝ) : ((T : ℝ)⁻¹) ^ p = (T : ℝ) ^ (-p) :=
    (Real.rpow_neg_eq_inv_rpow (x := (T : ℝ)) (y := p)).symm
  have hLag (p : ℝ) (hp : 0 ≤ p) : (b.val.2 : ℝ) ^ p ≤ ((T : ℝ)⁻¹) ^ (2 * p) := by
    have hTL : (T : ℝ) ≤ 1 := hT'.2.trans (by norm_num)
    exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hL hp).trans
      (Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ hT₀).2 hTL) (by linarith))
  have hJ'' : (⨆ y, ‖zstar.Aplus y - d.B T y‖) ^ 2 ≤ M * (T : ℝ) ^ (-2 * α) *
      ((T : ℝ) ^ (1 - 4 / rOf ϰ - 4 / γ₀) +
        (T : ℝ) ^ (1 - 2 * κ) * ((T : ℝ)⁻¹) ^ (4 * (2 * a))) := by
    refine hJ'.trans ?_
    rw [hRpow, ← Real.rpow_add hT₀]
    have hp : 1 - 2 * κ + -(4 * (2 * a)) = 1 - 2 * κ - 8 * a := by ring
    rw [hp]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hT₀.le _))
      (add_nonneg (Real.rpow_nonneg hT₀.le _) (Real.rpow_nonneg hT₀.le _))
  rw [show C * (3 + 4 * M) * (t : ℝ)⁻¹ = C * ((3 + 4 * M) * (t : ℝ)⁻¹) by ring]
  apply mul_le_mul_of_nonneg_left _ hC.le
  refine le_trans ?_ (forecastJump_budget_le_internal
    (a := 2 * a) (L := (T : ℝ)⁻¹) ⟨hT₀, hT'.2.trans (by norm_num)⟩
    ⟨ht₀, ht'.2.trans (by norm_num)⟩ (inv_nonneg.mpr hT₀.le) le_rfl
    (by positivity) hκ₀.le hκ (by linarith [ha.2]) hM.le
    hReg (by linarith [ha.2]) (by linarith [ha.2]) (by linarith [ha.2])
    (hIn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hT₀.le _)))
    (hOut.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht₀.le _))) hJ'')
  gcongr
  · exact hLag (2 * a) (by positivity)
  · simpa only [show 2 * (4 * a) = 4 * (2 * a) by ring] using hLag (4 * a) (by positivity)

end YangMillsGlobal

end
