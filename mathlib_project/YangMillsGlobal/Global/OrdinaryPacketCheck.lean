module

public import YangMillsGlobal.Global.OrdinaryPacketC4C6
public import YangMillsGlobal.Global.OrdinaryPacketC7

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Deterministic.DecreaseEnergy
import YangMillsGlobal.Deterministic.HiggsEvolution
import YangMillsGlobal.Deterministic.IterationParameters
import YangMillsGlobal.Deterministic.SystemRestriction
import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatPropagation
import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatPropagationCurv
import YangMillsGlobal.Frozen.Section5.LargeHiggsUniqueness
import YangMillsGlobal.Frozen.SmoothData.TimeScalePos
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Global.Admissibility
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Global.AdmissibleRestartHiggs
import YangMillsGlobal.Global.AdmissibleRestartSmallness
import YangMillsGlobal.Global.InitialClassHorizon
import YangMillsGlobal.Global.MeasurableRestartState
import YangMillsGlobal.Global.OrdinaryCertificateClosure
import YangMillsGlobal.Global.OrdinaryForecastMajorantThree
import YangMillsGlobal.Global.OrdinaryForecastMajorantFour
import YangMillsGlobal.Global.OrdinaryRemainderUniform
import YangMillsGlobal.Global.OrdinaryRestartMeasurability
import YangMillsGlobal.Global.OrdinaryStepEnergyTwo
import YangMillsGlobal.Heat.BackwardRegularity
import YangMillsGlobal.Heat.CovHeatPropagationLinear
import YangMillsGlobal.Heat.CovariantHolderNormBounds
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.RoughPropagation
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.SmoothData.TimeScaleEstimates
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.CovariantIntegral
import YangMillsGlobal.YMFlow.Gauge.ChartUniqueness
import YangMillsGlobal.YMFlow.GlobalSmooth
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantComparison
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureEnergy
import YangMillsGlobal.YMFlow.RoughBackgroundLateHessianLimit
import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon
import YangMillsGlobal.YMFlow.RoughBackgroundRestartIdentification
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import YangMillsGlobal.YMFlow.TorusCalculus
import YangMillsGlobal.Global.OrdinaryLifetimeAtThree

/-! # Conditional provability check for the ordinary stopping-time packet -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal

open Proofs

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

/-- Internal (#100; packet check). The C5 interface copied from the tested-path contract. -/
@[expose] def closeAndSelectContract (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ χ ∈ dyadicCutoffClass,
  ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, ∀ᶠ γ₁ : ℝ in 𝓝[>] 4,
  ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
  ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ δ > (0 : ℝ),
  ∀ ρ ∈ mollifierClass, ∀ Krough > (0 : ℝ),
  ∀ (d : RestartState S ϰ a ε δ γ₀ → Prepared S)
    (Bext : RestartState S ϰ a ε δ γ₀ → ℝ → Torus2 → Conn),
    MeasurablePreparation S d Bext →
    (∀ φ, Measurable[_, borel V] (fun b => (d b).Hrough φ)) →
    (∀ b, let T := stateCap S ϰ a ε δ γ₀ b
      IsCapPreparation S C₀ ϰ T b.val.1 (d b) (Bext b) ∧
      PreparedSlabBoundsWeak S C₀ ϰ a γ₀ T b.val.1 (d b) ∧
      HasIterationWitness S C₀ ϰ a Krough T b.val.1 (d b)) →
    ∃ (M : RestartMaps S ϰ a ε δ γ₀)
      (E : Set (RestartState S ϰ a ε δ γ₀ × TestedWienerPath Noise)),
      M.plan = d ∧ M.continuation = Bext ∧ M.IsCausal ∧ M.IsPathMeasurable ∧
      MeasurableSet E ∧ WienerFull.{uLaw, _, _, _} E ∧
      ∀ b (w : ℝ → TestDual Noise), RegularNoisePath w →
        let i := (b, testedWienerPath (fun _ : Unit => w) ())
        let T := stateCap S ϰ a ε δ γ₀ b
        let τ := M.duration i
        let u := M.path i
        i ∈ E → 0 < τ ∧ τ ≤ T ∧ τ = ordinaryLifetime S ϰ T χ ρ (d b) (Bext b) w ∧
          certifiedAt S ϰ T τ χ ρ (d b) (Bext b) w ∧
          PathwiseLinearFacts S ϰ τ χ ρ (d b) w ∧ IsClosedStep S ϰ τ χ ρ (d b) w u ∧
          (M.next i).val.1 = u.state τ ∧
          IsLeast (endpointIndices S ϰ a ε δ γ₀ γ₁ (u.state τ)) (M.next i).val.2

/-- Internal (#100; packet check). Option A of the ordinary stopping-time packet. -/
@[expose] def ordinaryRestartAtWeak_internal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ χ ∈ dyadicCutoffClass, ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2,
    ∀ᶠ γ₁ : ℝ in 𝓝[>] 4, 4 < γ₁ ∧
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ ε ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)), ∃ c > (0 : ℝ),
    ∃ c₄ > (0 : ℝ), ∃ cᵣ > (0 : ℝ), ∃ Kmid > (0 : ℝ), ∃ C > (0 : ℝ), ∃ δ₀ > (0 : ℝ),
    ∃ Krem : ℝ → ℝ, (∀ β, 0 < Krem β) ∧
    ∃ Cchange : ℝ → ℝ, (∀ K > (0 : ℝ), 0 < Cchange K) ∧
    ∀ δ ∈ Ioc 0 δ₀, ∀ ρ ∈ mollifierClass,
    ∃ M : RestartMaps S ϰ a ε δ γ₀,
      (∀ b, IsCapPreparation S C₀ ϰ (stateCap S ϰ a ε δ γ₀ b)
        b.val.1 (M.plan b) (M.continuation b)) ∧
      MeasurablePreparation S M.plan M.continuation ∧
      M.IsCausal ∧ M.IsPathMeasurable ∧
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous] (W : Ω → ℝ → TestDual Noise),
        IsCylindricalWiener 𝓕 P W → (∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N) →
        (∀ (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime 𝓕 σ),
          (∀ᵐ x ∂P, σ x ≠ ⊤) →
          ∀ b : Ω → RestartState S ϰ a ε δ γ₀, Measurable[hσ.measurableSpace] b →
          LifetimeAtConclusion χ ρ c P W σ hσ b (M.plan ∘ b) (M.continuation ∘ b)) ∧
        RestartEndpointAt_internal γ₁ P 𝓕 W M ∧
        remainderAt_internal χ ρ Krem P 𝓕 W M ∧
        ordinaryStepEstimatesAtWeak_internal C₀ γ₁ c₄ cᵣ Kmid C P 𝓕 W M ∧
        ∀ K > (0 : ℝ), expectationOneStepAt_internal γ₁ K (Cchange K) P 𝓕 W M

/-- Internal (#100; packet check). Small exponents for the scalar power comparisons. -/
private theorem adjacent_parameters_internal :
    ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, 2 < γ₀ ∧ γ₀ < 3 ∧
    ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a < 1 ∧
    ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
      0 < kappaOf ϰ ∧ kappaOf ϰ < 1 / 2 ∧ 0 < deltaLossOf ϰ ∧ deltaLossOf ϰ ≤ a ∧
      0 < rOf ϰ ∧ 0 < 1 / 2 - (rOf ϰ)⁻¹ - γ₀⁻¹ - deltaLossOf ϰ ∧
      0 < (1 - kappaOf ϰ) / 2 - γ₀⁻¹ - deltaLossOf ϰ ∧
      2 / rOf ϰ ≤ kappaOf ϰ ∧
      kappaOf ϰ / 2 + 2 * a ≤ γ₀⁻¹ + (rOf ϰ)⁻¹ ∧
      100 * a ≤ (1 - lambdaOf ϰ) / 2 - γ₀⁻¹ - lambda2Of ϰ - 10 * deltaLossOf ϰ := by
  filter_upwards [Ioo_mem_nhdsGT (show (2 : ℝ) < 3 by norm_num)] with γ₀ hγ
  have hγpos : 0 < γ₀ := by linarith [hγ.1]
  have hγinv : γ₀⁻¹ < 1 / 2 := by
    simpa using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) hγ.1
  let gap := 1 / 2 - γ₀⁻¹
  have hgap : 0 < gap := sub_pos.mpr hγinv
  have hA : 0 < min (γ₀⁻¹ / 8) (gap / 200) := by positivity
  refine ⟨hγ.1, hγ.2, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hA] with a ha
  have haγ := ha.2.trans_le (min_le_left _ _)
  have hag := ha.2.trans_le (min_le_right _ _)
  refine ⟨ha.1, by linarith, ?_⟩
  have hsmall : 0 < min a (min (1 / 4) (gap / 40)) :=
    lt_min ha.1 (lt_min (by norm_num) (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hsmall] with ϰ hϰ
  have hϰa := hϰ.2.trans_le (min_le_left _ _)
  have hϰ₁ := hϰ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hϰg := hϰ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hpow (m : ℕ) (hm : m ≠ 0) : ϰ ^ m ≤ ϰ :=
    pow_le_of_le_one hϰ.1.le (by linarith) hm
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκle : kappaOf ϰ ≤ ϰ := hpow 64 (by decide)
  have hδ : 0 < deltaLossOf ϰ := pow_pos hϰ.1 _
  have hδle : deltaLossOf ϰ ≤ ϰ := hpow 256 (by decide)
  have hLambda : lambdaOf ϰ ≤ ϰ := hpow 4 (by decide)
  have hr : 0 < rOf ϰ := zpow_pos hϰ.1 _
  have hrInv : (rOf ϰ)⁻¹ = ϰ ^ (128 : ℕ) := by
    unfold rOf
    rw [zpow_neg, inv_inv]
    rfl
  have hrle : (rOf ϰ)⁻¹ ≤ ϰ := hrInv.le.trans (hpow 128 (by decide))
  have hpowhalf : ϰ ^ (64 : ℕ) ≤ 1 / 2 := (hpow 64 (by decide)).trans (by linarith)
  refine ⟨hκ, by linarith, hδ, hδle.trans hϰa.le, hr, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [gap] at hϰg
    linarith
  · dsimp only [gap] at hϰg
    linarith
  · rw [div_eq_mul_inv, hrInv, show (128 : ℕ) = 64 + 64 by decide, pow_add]
    change 2 * (ϰ ^ (64 : ℕ) * ϰ ^ (64 : ℕ)) ≤ ϰ ^ (64 : ℕ)
    nlinarith only [mul_nonneg (pow_nonneg hϰ.1.le 64) (sub_nonneg.mpr hpowhalf)]
  · linarith [inv_pos.mpr hr]
  · change 100 * a ≤ (1 - lambdaOf ϰ) / 2 - γ₀⁻¹ - ϰ - 10 * deltaLossOf ϰ
    dsimp only [gap] at hag hϰg
    linarith

/-- Internal (#100; packet check). Absorb the logarithm into a negative power on a short slab. -/
private theorem adjacent_log_le_internal {t b : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hb : 0 < b) :
    |Real.log t| ≤ b⁻¹ * t ^ (-b) := by
  rw [abs_of_nonpos (Real.log_nonpos ht.le ht₁), mul_comm, ← div_eq_mul_inv, le_div_iff₀ hb]
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht (-b))
  rw [Real.log_rpow ht] at h
  nlinarith only [h]

/-- Internal (#100; packet check). Extract the order-zero curvature loss from the Gronwall
factor. -/
private theorem adjacent_curvNorm_le_gronwall_internal (S : YMHSetting n 𝔤 V)
    {C₀ T : ℝ} (hC₀ : 0 ≤ C₀) (B : ℝ → Torus2 → Conn) {j k : ℕ}
    (hj : j ≤ 2) (hk : k ≤ 10) :
    (1 + curvNorm S B (fun t => curvature S (B t)) 0 T j) ^ k ≤
      gronwallPertLoss S C₀ T B 10 := by
  let F := fun t => curvature S (B t)
  let Q := 1 + curvNorm S B F 0 T 2
  have hQ : 1 ≤ Q := le_self_add
  exact (pow_le_pow_left' (add_le_add_right (curvNorm_mono_k S B F 0 T hj) 1) k).trans
    ((pow_le_pow_right₀ hQ hk).trans (le_mul_of_one_le_left' (one_le_gronwallFactor hC₀ F 0 T)))

/-- Internal (#100; packet check). Curvature is pointwise controlled by the order-zero loss. -/
private theorem adjacent_pointwise_internal (S : YMHSetting n 𝔤 V)
    {T b : ℝ} (hb : 0 ≤ b) {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hLoss : curvNorm S B (fun t => curvature S (B t)) 0 T 0 ≤ ENNReal.ofReal (T ^ (-b)))
    {s : ℝ} (hs : s ∈ Ioc 0 T) (x : Torus2) :
    twoFormNorm (curvature S (B s) x) ≤ s ^ (-1 - b) := by
  have hPow := AdmissibleRestart.rpow_neg_le_rpow_neg_of_le hs.1 hs.2 hb
  apply (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hs.1.le _)).mp
  calc
    _ ≤ ⨆ y, ENNReal.ofReal (twoFormNorm (curvature S (B s) y)) := le_iSup _ x
    _ ≤ ENNReal.ofReal s⁻¹ * ENNReal.ofReal (T ^ (-b)) :=
      (iSup_twoFormNorm_curvature_le_inv_mul_curvNorm S hB hs).trans (mul_le_mul' le_rfl hLoss)
    _ ≤ ENNReal.ofReal s⁻¹ * ENNReal.ofReal (s ^ (-b)) :=
      mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hPow)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hs.1.le), ← Real.rpow_neg_one s,
        ← Real.rpow_add hs.1, sub_eq_add_neg]

/-- Internal (#100; packet check). A smooth slab's dissipated energy as a real integral. -/
private theorem adjacent_dissipation_internal (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → Conn} {T : ℝ} (hT : 0 < T) :
    ENNReal.ofReal (∫ s in (0 : ℝ)..T, ∫ x, ‖covDivCurvature S (B s) x‖ ^ 2) ≤
      ∫⁻ s in Icc (0 : ℝ) T, ∫⁻ x, ‖covDivCurvature S (B s) x‖ₑ ^ 2 := by
  let d (s : ℝ) (x : Torus2) := ‖covDivCurvature S (B s) x‖ ^ 2
  refine (ofReal_intervalIntegral_le_lintegral hT.le
    (fun s _ => integral_nonneg fun x => sq_nonneg _)).trans ?_
  apply lintegral_mono
  intro s
  change ENNReal.ofReal (∫ x, d s x) ≤ _
  by_cases hi : Integrable (d s)
  · rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
    simp only [d, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, le_rfl]
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact zero_le

/-- Internal (#100; packet check). Initial curvature and both bounds for its dissipation. -/
private theorem adjacent_smooth_bounds_internal (S : YMHSetting n 𝔤 V)
    {a b ε δ r γ₀ T H : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2) (hT : 0 < T) (hTH : T ≤ H) (hH₁ : H ≤ 1)
    {A : Torus2 → Conn} {Φ : Torus2 → V} {B : ℝ → Torus2 → Conn}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj)) (hB : IsSmoothYMFlowFrom S A B)
    (hH₁₂ : H ≤ (timeScale1 S ε δ r γ₀ A Φ).toReal)
    (hH₂ : H ≤ (timeScale2 S ε A).toReal) :
    (∀ s ∈ Icc (0 : ℝ) T, curvatureL2 S (B s) ≤ (2 / a) * H ^ (-1 - a)) ∧
    Real.sqrt (∫ s in (0 : ℝ)..T, ∫ x, ‖covDivCurvature S (B s) x‖ ^ 2) ≤
      max 1 (Real.sqrt ((2 * b)⁻¹)) *
        min (H ^ (-1 / 2 - b)) (curvatureL2 S A) := by
  let I := ∫ s in (0 : ℝ)..T, ∫ x, ‖covDivCurvature S (B s) x‖ ^ 2
  let F := eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume
  have hFn : F ≠ ⊤ := (eLpNorm_twoFormNorm_curvature_lt_top S (hA.of_le (by simp))).ne
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg hT.le fun _ _ =>
    integral_nonneg fun _ => sq_nonneg _
  have hH := hT.trans_le hTH
  have hε₁ : ε ≤ 1 := hεhalf.trans (by norm_num)
  have hcurv := mul_curvatureL2_le_two_mul_abs_log_of_le_timeScale1 S δ r γ₀ hε hεhalf hH hH₁₂
  have hInitial : F.toReal ≤ (2 / a) * H ^ (-1 - a) := by
    change H * F.toReal ≤ 2 * ε * |Real.log H| at hcurv
    apply (le_of_mul_le_mul_left · hH)
    calc
      H * F.toReal ≤ 2 * ε * |Real.log H| := hcurv
      _ ≤ 2 * (a⁻¹ * H ^ (-a)) :=
        mul_le_mul (by linarith) (adjacent_log_le_internal hH hH₁ ha)
          (abs_nonneg _) (by norm_num)
      _ = H * ((2 / a) * H ^ (-1 - a)) := by
        rw [mul_left_comm H, div_eq_mul_inv,
          show H * H ^ (-1 - a) = H ^ (-a) by
            conv_lhs => lhs; rw [← Real.rpow_one H]
            rw [← Real.rpow_add hH, show 1 + (-1 - a) = -a by ring]]
        ring
  constructor
  · intro s hs
    have hE := hB.energy_identity S hs.1
    apply le_trans _ hInitial
    apply ENNReal.toReal_mono hFn
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
    simpa only [ENNReal.rpow_two] using le_self_add.trans_eq hE
  have hD := adjacent_dissipation_internal S (B := B) hT
  have hDle : 2 * ENNReal.ofReal I ≤ F ^ 2 := by
    exact (mul_le_mul' le_rfl hD).trans (le_add_self.trans_eq (hB.energy_identity S hT.le))
  have hDF := ENNReal.toReal_mono (ENNReal.pow_ne_top hFn) hDle
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hI] at hDF
  norm_num at hDF
  have hSqrtF : Real.sqrt I ≤ F.toReal :=
    Real.sqrt_le_iff.mpr ⟨ENNReal.toReal_nonneg, by linarith⟩
  have hCross := hB.two_mul_dissipation_le_abs_log_of_le_timeScale2 S hε.le hH hH₂
  have hDL : 2 * ENNReal.ofReal I ≤ ENNReal.ofReal (ε * H⁻¹ * |Real.log H|) := by
    exact (mul_le_mul' le_rfl
      (hD.trans (lintegral_mono_set (Icc_subset_Icc_right hTH)))).trans hCross
  have hDR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hDL
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hI,
    ENNReal.toReal_ofReal (by positivity)] at hDR
  norm_num at hDR
  have hLog := adjacent_log_le_internal hH hH₁ (show 0 < 2 * b by positivity)
  have hIS : I ≤ (2 * b)⁻¹ * H ^ (-1 - 2 * b) := by
    calc
      I ≤ ε * H⁻¹ * |Real.log H| := by linarith
      _ ≤ H⁻¹ * ((2 * b)⁻¹ * H ^ (-(2 * b))) :=
        mul_le_mul (by simpa using mul_le_mul_of_nonneg_right hε₁ (inv_nonneg.mpr hH.le))
          hLog (abs_nonneg _) (inv_nonneg.mpr hH.le)
      _ = _ := by
        rw [mul_left_comm, ← Real.rpow_neg_one H, ← Real.rpow_add hH, sub_eq_add_neg]
  have hSqrtH : Real.sqrt I ≤ Real.sqrt ((2 * b)⁻¹) * H ^ (-1 / 2 - b) := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hH.le]
    simpa only [Nat.cast_ofNat, show (-1 / 2 - b) * (2 : ℝ) = -1 - 2 * b by ring] using hIS
  rw [mul_min_of_nonneg _ _ (by positivity)]
  exact le_min (hSqrtH.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    (hSqrtF.trans (by
      simpa only [curvatureL2, F, one_mul] using mul_le_mul_of_nonneg_right
        (le_max_left (1 : ℝ) (Real.sqrt ((2 * b)⁻¹))) (ENNReal.toReal_nonneg (a := F))))

/-- Internal (#100; packet check). A pointwise bound controls every spatial norm of exponent ≥ 1. -/
private theorem adjacent_eLpNorm_internal {E : Type*} [NormedAddCommGroup E]
    {f : Torus2 → E} (hf : Continuous f) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) :
    eLpNorm f q volume ≤
      ENNReal.ofReal (max 1 ((volume : Measure Torus2) univ).toReal * M) := by
  let v : ℝ≥0∞ := (volume : Measure Torus2) univ
  have hv : v ≠ ⊤ := measure_ne_top _ _
  have hqInv : q.toReal⁻¹ ≤ 1 := by
    by_cases h : q = ⊤
    · simp [h]
    · apply inv_le_one_of_one_le₀
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono h hq
  have hVol : v ^ q.toReal⁻¹ ≤ max 1 v := by
    refine (ENNReal.rpow_le_rpow (le_max_right 1 v) (inv_nonneg.mpr ENNReal.toReal_nonneg)).trans ?_
    simpa only [ENNReal.rpow_one] using
      ENNReal.rpow_le_rpow_of_exponent_le (le_max_left 1 v) hqInv
  refine (eLpNorm_le_of_ae_bound hf.aestronglyMeasurable (.of_forall hM)).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_max, ENNReal.ofReal_one,
    ENNReal.ofReal_toReal hv]
  exact mul_le_mul' hVol le_rfl

/-- Internal (#100; packet check). Invert the endpoint bound with its correct exponent. -/
private theorem adjacent_inverse_internal {X : ℝ≥0∞} {t M p : ℝ}
    (ht : 0 < t) (hM : 0 < M) (hp : 0 < p)
    (hX : X ≤ ENNReal.ofReal (M * t ^ (-p))) :
    ENNReal.ofReal t ≤ ENNReal.ofReal (M ^ p⁻¹) * X ^ (-p⁻¹) := by
  have h₀ : 0 < M * t ^ (-p) := mul_pos hM (Real.rpow_pos_of_pos ht _)
  have hInv : (ENNReal.ofReal (M * t ^ (-p))) ^ (-p⁻¹) ≤ X ^ (-p⁻¹) := by
    simp only [ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hX (inv_nonneg.mpr hp.le))
  refine le_trans ?_ (mul_le_mul' le_rfl hInv)
  rw [ENNReal.ofReal_rpow_of_pos h₀, ← ENNReal.ofReal_mul (Real.rpow_nonneg hM.le _)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.mul_rpow hM.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le,
    show -p * -p⁻¹ = 1 by rw [neg_mul_neg, mul_inv_cancel₀ hp.ne'],
    Real.rpow_one, ← mul_assoc, ← Real.rpow_add hM, add_neg_cancel, Real.rpow_zero, one_mul]

/-- Internal (#100; packet check). The prepared slab controls both background curvatures. -/
private theorem adjacent_prepared_curvatures_internal (S : YMHSetting n 𝔤 V)
    {C₀ ϰ a γ₀ : ℝ} (hC₀ : 0 ≤ C₀) (ha : 0 ≤ a) (hd : 0 ≤ deltaLossOf ϰ)
    {T : ℝ≥0} {z : Split 𝔤 V} {d : Prepared S}
    (hP : IsPrepared S ϰ T z d) (hSlab : PreparedSlabBoundsWeak S C₀ ϰ a γ₀ T z d) :
    ∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ∀ x,
      twoFormNorm (curvature S (d.Bplus s) x) ≤ s ^ (-1 - a) ∧
      twoFormNorm (curvature S (d.B s) x) ≤ s ^ (-1 - deltaLossOf ϰ) := by
  obtain ⟨_, _, _, _, hSmooth, _, _, _, hB, _⟩ := hP
  obtain ⟨_, hLoss, _, _, hGr, _⟩ := hSlab
  have hBs : IsYMFlowOn S (Ioc (0 : ℝ) (T : ℝ)) d.Bplus := by
    have hsub : Ioc (0 : ℝ) (T : ℝ) ⊆ Ici 0 := fun _ hs => hs.1.le
    exact ⟨hSmooth.1.1.mono (prod_mono hsub Subset.rfl),
      fun s hs => hSmooth.1.2 s (interior_mono hsub hs)⟩
  have hZero (D : ℝ → Torus2 → Conn) :
      curvNorm S D (fun t => curvature S (D t)) 0 T 0 ≤ gronwallPertLoss S C₀ T D 10 := by
    apply le_add_self.trans
    simpa only [pow_one] using adjacent_curvNorm_le_gronwall_internal S hC₀ D
      (T := (T : ℝ)) (j := 0) (k := 1) (by decide) (by decide)
  intro s hs x
  exact ⟨adjacent_pointwise_internal S ha hBs ((hZero d.Bplus).trans
    ((gronwallPertLoss_mono_k S C₀ T d.Bplus (by decide : 10 ≤ 100)).trans hGr)) hs x,
    adjacent_pointwise_internal S hd hB.1.2.1 ((hZero d.B).trans
      ((AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ T d.B).trans hLoss)) hs x⟩

/-- Internal (#100; packet check). Subtraction is continuous in the little Hölder space. -/
private theorem adjacent_contNegHolder_sub_internal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {α : ℝ} (hα : α < 0) {I : Set ℝ}
    {U V : ℝ → TestDual E} (hU : IsContNegHolderOn α I U) (hV : IsContNegHolderOn α I V) :
    IsContNegHolderOn α I (U - V) := by
  have hsub {ι : Type} {l : Filter ι} {u v : ι → TestDual E}
      (hu : ∀ᶠ i in l, IsDistribution (u i)) (hv : ∀ᶠ i in l, IsDistribution (v i))
      (h₁ : Tendsto (fun i => negHolderNorm α (u i)) l (𝓝 0))
      (h₂ : Tendsto (fun i => negHolderNorm α (v i)) l (𝓝 0)) :
      Tendsto (fun i => negHolderNorm α (u i - v i)) l (𝓝 0) := by
    have hSum := h₁.add h₂
    rw [zero_add] at hSum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [hu, hv] with i hui hvi
    rw [sub_eq_add_neg]
    exact (negHolderNorm_add_le_of_isDistribution hα hui hvi.neg).trans_eq
      (by rw [negHolderNorm_neg])
  have hint {f : Torus2 → E} (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj)) : Integrable f :=
    integrable_of_continuous_torus (continuous_of_continuous_comp_torusProj hf.continuous)
  constructor
  · intro t ht
    obtain ⟨hu, f, a, ha, hA⟩ := hU.1 t ht
    obtain ⟨hv, g, b, hb, hB⟩ := hV.1 t ht
    have hfa n := hint (ha n).1
    have hgb n := hint (hb n).1
    refine ⟨hu.sub hv, f - g, a - b, fun n =>
      ⟨(ha n).1.sub (hb n).1, (ha n).2.sub (hb n).2 (hfa n) (hgb n)⟩, ?_⟩
    have h := hsub (.of_forall fun n => hu.sub ((ha n).2.isDistribution (hfa n)))
      (.of_forall fun n => hv.sub ((hb n).2.isDistribution (hgb n))) hA hB
    convert h using 1
    funext n
    exact congrArg (negHolderNorm α) (sub_sub_sub_comm (U t) (V t) (a n) (b n))
  · intro t ht
    have hDU : ∀ᶠ s in 𝓝[I] t, IsDistribution (U s - U t) :=
      eventually_mem_nhdsWithin.mono fun s hs => (hU.1 s hs).1.sub (hU.1 t ht).1
    have hDV : ∀ᶠ s in 𝓝[I] t, IsDistribution (V s - V t) :=
      eventually_mem_nhdsWithin.mono fun s hs => (hV.1 s hs).1.sub (hV.1 t ht).1
    have h := hsub hDU hDV (hU.2 t ht) (hV.2 t ht)
    convert h using 1
    funext s
    exact congrArg (negHolderNorm α) (sub_sub_sub_comm (U s) (V s) (U t) (V t))

/-- Internal (#100; packet check). Curvature propagations subtract on a smooth background. -/
private theorem adjacent_curvPropagation_sub_internal (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} (hκ : 0 < κ) {B : ℝ → Torus2 → Conn}
    (hB : ∀ t ∈ Ioc 0 T, ContDiff ℝ (⊤ : ℕ∞) (B t ∘ torusProj))
    {u₀ v₀ : TestDual Conn} {u v : ℝ → Torus2 → Conn}
    (hu : IsCovHeatPropagationCurv S S.bracket κ T B u₀ u)
    (hv : IsCovHeatPropagationCurv S S.bracket κ T B v₀ v) :
    IsCovHeatPropagationCurv S S.bracket κ T B (u₀ - v₀) (u - v) := by
  obtain ⟨hu, ⟨U, hU, hU₀, hRepU⟩, C, hC⟩ := hu
  obtain ⟨hv, ⟨V, hV, hV₀, hRepV⟩, D, hD⟩ := hv
  refine ⟨⟨hu.1.sub hv.1, fun t ht x => ?_⟩,
    ⟨U - V, adjacent_contNegHolder_sub_internal (neg_lt_zero.mpr hκ) hU hV,
      by simp only [Pi.sub_apply, hU₀, hV₀], fun t ht => ?_⟩, C + D, fun t ht x => ?_⟩
  · have ht' := interior_subset ht
    have hLap := covLapCurv_sub_of_spatialContDiff S S.bracket ((hB t ht').of_le (by simp))
      ((contDiff_torusLift_slice hu.1 ht').of_le (by simp))
      ((contDiff_torusLift_slice hv.1 ht').of_le (by simp)) x
    change HasDerivAt (fun r => u r x - v r x)
      (covLapCurv S S.bracket (B t) (fun y => u t y - v t y) x) t
    rw [hLap]
    exact (hu.2 t ht x).sub (hv.2 t ht x)
  · have hint {f : Torus2 → Conn} (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj)) :
        Integrable f :=
      integrable_of_continuous_torus (continuous_of_continuous_comp_torusProj hf.continuous)
    exact (hRepU t ht).sub (hRepV t ht) (hint (contDiff_torusLift_slice hu.1 ht))
      (hint (contDiff_torusLift_slice hv.1 ht))
  · change t ^ (κ / 2) * ‖u t x - v t x‖ ≤ C + D
    exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.rpow_nonneg ht.1.le _)).trans
      (by rw [mul_add]; exact add_le_add (hC t ht x) (hD t ht x))

/-- Internal (#100; packet check). Evaluate the frozen scalar norm on the prepared smooth flow. -/
private theorem adjacent_global_higgs_eq_internal (S : YMHSetting n 𝔤 V)
    {κ α ε δ r γ₀ : ℝ} {A : Torus2 → Conn} {B : ℝ → Torus2 → Conn}
    (hB : IsSmoothYMFlowFrom S A B) (u₀ : TestDual V) :
    globalCovHolderNorm S (higgsAct S) κ α ε δ r γ₀ A u₀ =
      covHolderNorm (higgsAct S) κ α
        (min (timeScale1 S ε δ r γ₀ A 0) (timeScale2 S ε A)).toReal B u₀ := by
  let T := (min (timeScale1 S ε δ r γ₀ A 0) (timeScale2 S ε A)).toReal
  unfold globalCovHolderNorm
  refine le_antisymm (iInf_le_of_le B (iInf_le_of_le hB le_rfl)) ?_
  refine le_iInf fun B' => le_iInf fun hB' => ?_
  have hEq (s : ℝ) (hs : s ∈ Ioc 0 T) : B s = B' s :=
    isSmoothYMFlowFrom_unique_on_Ici S B B' hB hB' s hs.1.le
  unfold covHolderNorm
  refine le_iInf fun v => le_iInf fun hv => ?_
  have hv' : IsCovHeatPropagation (higgsAct S) κ T B u₀ v := by
    refine ⟨⟨hv.1.1, fun t ht x => ?_⟩, hv.2⟩
    change HasDerivAt _ (covLap (higgsAct S) (B t) (v t) x) t
    rw [hEq t (interior_subset ht)]
    exact hv.1.2 t ht x
  refine iInf_le_of_le v (iInf_le_of_le hv' ?_)
  unfold covHolderNormOf
  apply le_of_eq
  congr 1
  exact iSup_congr fun s => iSup_congr fun hs => by simp only [hEq s hs]

/-- Internal (#100; packet check). A negative norm of a difference uses an order-zero remainder. -/
private theorem adjacent_norm_sub_internal {E : Type*} [NormedAddCommGroup E]
    {D : ℝ → Fin 2 → (Torus2 → E) → Torus2 → E} {κ T : ℝ}
    (hκ : 0 ≤ κ) (hT : T ≤ 1) {v w : ℝ → Torus2 → E}
    (hD : ∀ s ∈ Ioc 0 T, ∀ i, D s i ((v - w) s) = D s i (v s) - D s i (w s)) :
    covHolderNormOf D (-κ) T (v - w) ≤
      covHolderNormOf D (-κ) T v + covHolderNormOf D 0 T w := by
  have hSup {f g : Torus2 → E} :
      (⨆ x, ‖(f - g) x‖ₑ) ≤ (⨆ x, ‖f x‖ₑ) + (⨆ x, ‖g x‖ₑ) := by
    refine iSup_le fun x => ?_
    have h := ENNReal.ofReal_le_ofReal (norm_sub_le (f x) (g x))
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm,
      ofReal_norm] at h
    exact h.trans (add_le_add (le_iSup (fun x => ‖f x‖ₑ) x) (le_iSup (fun x => ‖g x‖ₑ) x))
  have hWt {s b : ℝ} (hs : s ∈ Ioc 0 T) :
      ENNReal.ofReal (min (s ^ ((κ + b) / 2)) 1) ≤ ENNReal.ofReal (min (s ^ (b / 2)) 1) :=
    ENNReal.ofReal_le_ofReal (min_le_min
      (Real.rpow_le_rpow_of_exponent_ge hs.1 (hs.2.trans hT) (by linarith)) le_rfl)
  unfold covHolderNormOf
  simp only [neg_neg, neg_zero, zero_add, zero_div]
  refine max_le ?_ ?_
  · refine iSup₂_le fun s hs => ?_
    have h := mul_le_mul' (le_refl (ENNReal.ofReal (min (s ^ (κ / 2)) 1)))
      (hSup (f := v s) (g := w s))
    rw [mul_add] at h
    have hw : ENNReal.ofReal (min (s ^ (κ / 2)) 1) ≤ ENNReal.ofReal (min (s ^ (0 : ℝ)) 1) := by
      simpa only [add_zero, zero_div] using hWt (b := 0) hs
    exact h.trans (add_le_add
      (le_max_of_le_left (le_iSup_of_le s (le_iSup_of_le hs le_rfl)))
      (le_max_of_le_left (le_iSup_of_le s (le_iSup_of_le hs (mul_le_mul' hw le_rfl)))))
  · refine iSup₂_le fun s hs => ?_
    have hsum : (∑ i : Fin 2, ⨆ x, ‖D s i ((v - w) s) x‖ₑ) ≤
        (∑ i : Fin 2, ⨆ x, ‖D s i (v s) x‖ₑ) + (∑ i : Fin 2, ⨆ x, ‖D s i (w s) x‖ₑ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => by rw [hD s hs i]; exact hSup
    have h := mul_le_mul' (le_refl (ENNReal.ofReal (min (s ^ ((κ + 1) / 2)) 1))) hsum
    rw [mul_add] at h
    exact h.trans (add_le_add
      (le_max_of_le_right (le_iSup_of_le s (le_iSup_of_le hs le_rfl)))
      (le_max_of_le_right (le_iSup_of_le s (le_iSup_of_le hs
        (mul_le_mul' (hWt (b := 1) hs) le_rfl)))))

/-- Internal (#100; packet check). Combine the admissible datum and order-zero remainder norms. -/
private theorem adjacent_propagation_pair_internal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {κ T : ℝ} (hκ : 0 ≤ κ) (hT : T ≤ 1)
    {L : ℝ → (Torus2 → E) → Torus2 → E}
    {D : ℝ → Fin 2 → (Torus2 → E) → Torus2 → E}
    (hUnique : ∀ {u₀ v w}, IsPropagationFrom L κ T u₀ v → IsPropagationFrom L κ T u₀ w →
      EqOn v w (Ioc 0 T))
    (hSub : ∀ {u₀ v₀ v w},
      IsPropagationFrom L κ T u₀ v → IsPropagationFrom L κ T v₀ w →
      IsPropagationFrom L κ T (u₀ - v₀) (v - w) ∧
        ∀ s ∈ Ioc 0 T, ∀ i, D s i ((v - w) s) = D s i (v s) - D s i (w s))
    {u U : TestDual E} {P Q : ℝ≥0∞} (hP : P ≠ ⊤) (hQ : Q ≠ ⊤) :
    let N := fun α u₀ => ⨅ v, ⨅ _ : IsPropagationFrom L κ T u₀ v, covHolderNormOf D α T v
    N (-κ) u ≤ P → N 0 (u - U) ≤ Q → N (-κ) U + N (-κ) u ≤ P + Q + P := by
  intro N hu hR
  have hEx {α u₀ Bnd} (hFin : Bnd ≠ ⊤) (hN : N α u₀ ≤ Bnd) :
      ∃ v, IsPropagationFrom L κ T u₀ v := by
    by_contra h
    have he : N α u₀ = ⊤ := iInf_eq_top.2 fun v =>
      iInf_eq_top.2 fun hv => (h ⟨v, hv⟩).elim
    exact hFin (top_le_iff.mp (he ▸ hN))
  obtain ⟨v, hv⟩ := hEx hP hu
  obtain ⟨w, hw⟩ := hEx hQ hR
  have hEq {α u₀ v} (hv : IsPropagationFrom L κ T u₀ v) :
      N α u₀ = covHolderNormOf D α T v := by
    change (⨅ v', ⨅ _ : IsPropagationFrom L κ T u₀ v', covHolderNormOf D α T v') = _
    refine le_antisymm (iInf_le_of_le v (iInf_le_of_le hv le_rfl)) ?_
    exact le_iInf fun w => le_iInf fun hw => (covHolderNormOf_congr_Ioc D α T (hUnique hv hw)).le
  obtain ⟨hS, hD⟩ := hSub hv hw
  rw [sub_sub_cancel] at hS
  have hB := adjacent_norm_sub_internal hκ hT hD
  rw [← hEq hS, ← hEq hv, ← hEq hw] at hB
  exact add_le_add (hB.trans (add_le_add hu hR)) hu

/-- Internal (#100; packet check). Both incoming linear fields are controlled by subtraction. -/
private theorem adjacent_rough_pairs_internal (S : YMHSetting n 𝔤 V)
    {κ ε δ r γ₀ : ℝ} {A : Torus2 → Conn} {B : ℝ → Torus2 → Conn}
    (hB : IsSmoothYMFlowFrom S A B) (hκ : 0 < κ) (hκ₂ : κ < 1 / 2)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hδ : 0 < δ)
    {u U : TestDual Conn} {z Z : TestDual V} {P Q : ℝ≥0∞} (hP : P ≠ ⊤) (hQ : Q ≠ ⊤)
    (hu : globalCovHolderNormCurv S S.bracket κ (-κ) ε δ r γ₀ A u ≤ P)
    (hz : globalCovHolderNorm S (higgsAct S) κ (-κ) ε δ r γ₀ A z ≤ P)
    (hU : globalCovHolderNormCurv S S.bracket κ 0 ε δ r γ₀ A (u - U) ≤ Q)
    (hZ : globalCovHolderNorm S (higgsAct S) κ 0 ε δ r γ₀ A (z - Z) ≤ Q) :
    globalCovHolderNormCurv S S.bracket κ (-κ) ε δ r γ₀ A U +
      globalCovHolderNormCurv S S.bracket κ (-κ) ε δ r γ₀ A u ≤ P + Q + P ∧
    globalCovHolderNorm S (higgsAct S) κ (-κ) ε δ r γ₀ A Z +
      globalCovHolderNorm S (higgsAct S) κ (-κ) ε δ r γ₀ A z ≤ P + Q + P := by
  let T := (min (timeScale1 S ε δ r γ₀ A 0) (timeScale2 S ε A)).toReal
  have hSmoothA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj) := by
    rw [← hB.2]
    exact contDiff_torusLift_slice hB.1.1 (show (0 : ℝ) ∈ Ici 0 from le_rfl)
  have hT : 0 < T := ENNReal.toReal_pos
    ((timeScale_pos S r γ₀ hε hδ hSmoothA).ne')
    (AdmissibleRestart.min_timeScale_ne_top S ε δ r γ₀ A 0)
  have hT₁ : T ≤ 1 := le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((min_le_left _ _).trans (AdmissibleRestart.timeScale1_le_ofReal_eps S ε δ r γ₀ A 0)))
    ((ENNReal.toReal_ofReal hε.le).le.trans hε₁)
  have hBI : IsYMFlowOn S (Icc 0 T) B :=
    ⟨hB.1.1.mono (prod_mono Icc_subset_Ici_self Subset.rfl),
      fun s hs => hB.1.2 s (interior_mono Icc_subset_Ici_self hs)⟩
  have hBs (s : ℝ) (hs : s ∈ Ioc 0 T) := contDiff_torusLift_slice hBI.1 (Ioc_subset_Icc_self hs)
  constructor
  · simp only [globalCovHolderNormCurv_eq_covHolderNormCurv_of_isSmoothYMFlowFrom S _ hB] at hu hU ⊢
    refine adjacent_propagation_pair_internal hκ.le hT₁ (L := fun s => covLapCurv S S.bracket (B s))
      (D := fun s i => covDOneForm S.bracket (B s) i) ?_ ?_ hP hQ hu hU
    · intro u₀ v w hv hw
      exact (existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc S hκ hκ₂ hT hT₁ hBI
        (hv.mem_negHolderSpace_of_nonneg_horizon hT.le)).2 v w hv hw
    · intro u₀ v₀ v w hv hw
      refine ⟨adjacent_curvPropagation_sub_internal S hκ hBs hv hw, ?_⟩
      intro s hs i
      funext x
      apply PiLp.ext
      intro j
      let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
      have hv' := p.contDiff.comp (contDiff_torusLift_slice hv.1.1 hs)
      have hw' := p.contDiff.comp (contDiff_torusLift_slice hw.1.1 hs)
      change covD S.bracket (B s) i (fun y => v s y j - w s y j) x =
        covD S.bracket (B s) i (fun y => v s y j) x -
          covD S.bracket (B s) i (fun y => w s y j) x
      exact congrFun (covD_sub_of_contDiff S.bracket (B s)
        (hv'.of_le (by simp)) (hw'.of_le (by simp)) i) x
  · simp only [adjacent_global_higgs_eq_internal S hB] at hz hZ ⊢
    obtain ⟨W, _, hRep⟩ := exists_contNegHolderOn_of_contDiffOn_torusLift
      (neg_lt_zero.mpr hκ) hBI.1
    have hInit := restart_isInitialClassFlow_of_smooth_slab S hκ ⟨hT, hT₁⟩ hBI
      (hRep 0 ⟨le_rfl, hT.le⟩)
    obtain ⟨W', hW', _, hRep'⟩ := hInit.1.2.2
    refine adjacent_propagation_pair_internal hκ.le hT₁ (L := fun s => covLap (higgsAct S) (B s))
      (D := fun s i => covD (higgsAct S) (B s) i) ?_ ?_ hP hQ hz hZ
    · intro u₀ v w hv hw
      exact (existsUnique_isCovHeatPropagation S hκ hκ₂ hT hInit.1.2.1
        ⟨W', hW', hRep'⟩ hInit.2.1 hInit.2.2
        (hv.mem_negHolderSpace_of_nonneg_horizon hT.le)).2 v w hv hw
    · intro u₀ v₀ v w hv hw
      refine ⟨IsCovHeatPropagation.sub hκ hBs hv hw, fun s hs i => ?_⟩
      exact covD_sub_of_contDiff (higgsAct S) (B s)
        ((contDiff_torusLift_slice hv.1.1 hs).of_le (by simp))
        ((contDiff_torusLift_slice hw.1.1 hs).of_le (by simp)) i

/-- Internal (#100; packet check). The incoming horizon bound absorbs both C4 loss powers. -/
private theorem adjacent_remainder_power_internal {t H D K e b q : ℝ} (ht : 0 < t)
    (ht₁ : t ≤ 1) (hH : 0 ≤ H) (hD : 0 < D) (hK : 0 ≤ K) (hb : 0 < b)
    (hScale : t ≤ D * H ^ (1 / 10 : ℝ)) (he : q ≤ e - 10 * b) :
    K * t ^ e * (t ^ (-b) + H ^ (-b)) ≤ K * (1 + D ^ (10 * b)) * t ^ q := by
  have htD := div_pos ht hD
  have hLow : (t / D) ^ (10 : ℝ) ≤ H := by
    apply (Real.le_rpow_inv_iff_of_pos htD.le hH (by norm_num)).mp
    rw [show (10 : ℝ)⁻¹ = 1 / 10 by norm_num]
    exact (div_le_iff₀ hD).mpr (by simpa only [mul_comm] using hScale)
  have hHinv : H ^ (-b) ≤ D ^ (10 * b) * t ^ (-(10 * b)) := by
    refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos htD _) hLow (neg_nonpos.mpr hb.le))
      |>.trans_eq ?_
    rw [← Real.rpow_mul htD.le, Real.div_rpow ht.le hD.le, div_eq_mul_inv,
      ← Real.rpow_neg hD.le, mul_neg, neg_neg, mul_comm]
  have he₁ : q ≤ e - b := by linarith
  have hA : t ^ e * t ^ (-b) ≤ t ^ q := by
    rw [← Real.rpow_add ht, ← sub_eq_add_neg]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht₁ he₁
  have hB : t ^ e * t ^ (-(10 * b)) ≤ t ^ q := by
    rw [← Real.rpow_add ht, ← sub_eq_add_neg]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht₁ he
  calc
    _ ≤ K * (t ^ e * t ^ (-b) + D ^ (10 * b) * (t ^ e * t ^ (-(10 * b)))) := by
      rw [mul_assoc, mul_add]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        ((mul_le_mul_of_nonneg_left hHinv (by positivity)).trans_eq (by ring))) hK
    _ ≤ K * (t ^ q + D ^ (10 * b) * t ^ q) := mul_le_mul_of_nonneg_left
      (add_le_add hA (mul_le_mul_of_nonneg_left hB (by positivity))) hK
    _ = _ := by ring

/-- Internal (#100; packet check). Pointwise endpoint sizes control the smooth energy by a power. -/
private theorem adjacent_endpoint_energy_internal (S : YMHSetting n 𝔤 V)
    {t p M r γ : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hM : 0 < M)
    (hp : p ≤ 1 / 2) (hγ : γ ∈ Ioo (4 : ℝ) 5)
    {A : Torus2 → Conn} {Φ : Torus2 → V}
    (hF : eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume ≤
      ENNReal.ofReal (M * t ^ (-2 : ℝ)))
    (h4 : eLpNorm Φ 4 volume ≤ ENNReal.ofReal (M * t ^ (-p)))
    (hr : eLpNorm Φ (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (M * t ^ (-p))) :
    covEnergy S r γ 3 A Φ ≤ ENNReal.ofReal ((M ^ 2 + M ^ γ + M ^ (3 : ℝ) + 10) * t ^ (-4 : ℝ)) := by
  have hPow {X : ℝ≥0∞} {q b : ℝ} (hq : 0 ≤ q) (hb : (-4 : ℝ) ≤ b * q)
      (hX : X ≤ ENNReal.ofReal (M * t ^ b)) :
      X ^ q ≤ ENNReal.ofReal (M ^ q * t ^ (-4 : ℝ)) := by
    refine (ENNReal.rpow_le_rpow hX hq).trans ?_
    rw [ENNReal.ofReal_rpow_of_pos (mul_pos hM (Real.rpow_pos_of_pos ht _)),
      Real.mul_rpow hM.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht ht₁ hb) (by positivity))
  have hF' := hPow (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (-4 : ℝ) ≤ -2 * 2) hF
  have h4' := hPow (by linarith [hγ.1] : 0 ≤ γ)
    (show (-4 : ℝ) ≤ -p * γ by
      nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ γ by linarith [hγ.1]), hγ.2])
    h4
  have hr' := hPow (by norm_num : (0 : ℝ) ≤ 3)
    (show (-4 : ℝ) ≤ -p * 3 by linarith) hr
  have hOne : 1 ≤ t ^ (-4 : ℝ) := by
    nth_rw 1 [← Real.rpow_zero t]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by norm_num)
  have hTen : (10 : ℝ≥0∞) ≤ ENNReal.ofReal (10 * t ^ (-4 : ℝ)) := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  unfold covEnergy
  rw [← ENNReal.rpow_two, ← Real.rpow_two]
  refine (add_le_add (add_le_add (add_le_add hF' h4') hr') hTen).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  exact le_rfl

/-- Internal (#100; packet check). The cap and smooth horizons satisfy the needed comparisons. -/
private theorem adjacent_cap_internal (S : YMHSetting n 𝔤 V)
    {ϰ a ε δ γ₀ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (b : RestartState S ϰ a ε δ γ₀)
    (B : ℝ → Torus2 → Conn) (hB : IsSmoothYMFlowFrom S b.val.1.Aplus B) :
    let T := (stateCap S ϰ a ε δ γ₀ b : ℝ)
    let X := timeScale1 S ε δ (rOf ϰ) γ₀ b.val.1.Aplus b.val.1.Hplus
    let Y := timeScale2 S ε b.val.1.Aplus
    T ≤ X.toReal ∧ T ≤ Y.toReal ∧ T ≤ min δ ε ∧ T ≤ (min X Y).toReal := by
  intro T X Y
  have hX : X ≤ ENNReal.ofReal ε := AdmissibleRestart.timeScale1_le_ofReal_eps S _ _ _ _ _ _
  have hXδ : X ≤ ENNReal.ofReal δ := AdmissibleRestart.timeScale1_le_ofReal_delta S _ _ _ _ _ _
  have hY : Y ≤ 1 := timeScale2_le_one_of_isSmoothYMFlowFrom S ε hB
  have hT : T = (min (min X Y) (ENNReal.ofReal ((b.val.2 : ℝ)⁻¹))).toReal := by
    dsimp only [T, stateCap, capOf]
    rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]
  rw [hT]
  have hx := (min_le_left (min X Y) (ENNReal.ofReal ((b.val.2 : ℝ)⁻¹))).trans (min_le_left _ _)
  have hy := (min_le_left (min X Y) (ENNReal.ofReal ((b.val.2 : ℝ)⁻¹))).trans (min_le_right _ _)
  exact ⟨ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hX) hx,
    ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top hY) hy,
    le_min ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (hx.trans hXδ)).trans_eq
      (ENNReal.toReal_ofReal hδ)) ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (hx.trans hX)).trans_eq (ENNReal.toReal_ofReal hε)),
    ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((min_le_left _ _).trans hX))
      (min_le_left _ _)⟩

/-- Internal (#100; packet check). Retain a preparation on any positive subslab. -/
private theorem packetPrepared_mono_internal {S : YMHSetting n 𝔤 V} {ϰ : ℝ}
    {t T : ℝ≥0} {z : Split 𝔤 V} {d : Prepared S}
    (ht : 0 < t) (hle : t ≤ T) (h : IsPrepared S ϰ T z d) : IsPrepared S ϰ t z d := by
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hle' : (t : ℝ) ≤ T := NNReal.coe_le_coe.mpr hle
  have hi : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right hle'
  have hj : Ioc (0 : ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right hle'
  obtain ⟨A, H, hA, hH, hBs, hgA, hgH, hgR, hB, hg, hg', hgCont, hSol, hC, hΦ,
    hq, hp', hp⟩ := h
  exact ⟨A, H, hA, hH, hBs, hgA, hgH, hgR, hB.mono_horizon ht' hle',
    fun s hs => hg s (hi hs), fun s hs => hg' s (hj hs),
    fun s hs => (hgCont s (hi hs)).mono_left (nhdsWithin_mono s hi),
    isDeterministicSystemSol_mono_horizon hSol ht' hle',
    (deterministicContinuityNorm_mono_horizon _ _ _ _ hle').trans_lt hC,
    (deterministicContinuityNorm_mono_horizon _ _ _ _ hle').trans_lt hΦ,
    IsCovHeatKernelCurv.mono_horizon S S.bracket hle' hq,
    IsFundamentalSolOn.mono_horizon hle' hp', IsFundamentalSolOn.mono_horizon hle' hp⟩

/-- Internal (#100; packet check). The weak preparation bounds hold on a positive subslab. -/
private theorem packetSlab_mono_internal {S : YMHSetting n 𝔤 V} {C₀ ϰ a γ₀ t T : ℝ}
    {z : Split 𝔤 V} {d : Prepared S} (hC₀ : 0 ≤ C₀) (hκ : kappaOf ϰ < 1 / 2)
    (ha : 0 ≤ a) (hγ₀ : γ₀ ∈ Ioo (2 : ℝ) 3) (ht : 0 < t) (hle : t ≤ T)
    (h : PreparedSlabBoundsWeak S C₀ ϰ a γ₀ T z d) :
    PreparedSlabBoundsWeak S C₀ ϰ a γ₀ t z d := by
  obtain ⟨hInit, hLoss, hSplit, hHiggs, hGr, hJet, hReg, hRough, p, hp, hpNorm⟩ := h
  have hWeight : roughDataWeightOf ϰ ≤ 1 := by
    change 2 * kappaOf ϰ ≤ 1
    linarith only [hκ]
  have hPow {b : ℝ} (hb : 0 ≤ b) : ENNReal.ofReal (T ^ (-b)) ≤ ENNReal.ofReal (t ^ (-b)) :=
    ENNReal.ofReal_le_ofReal (AdmissibleRestart.rpow_neg_le_rpow_neg_of_le ht hle hb)
  have hCov := covHolderNorm_le_of_horizon_le (higgsAct S) (κ := kappaOf ϰ)
    (α := -kappaOf ϰ) hle d.B d.Hrough
  have hJetMono : covariantHeatJetOrderTwoNormCurv S (kappaOf ϰ) (-kappaOf ϰ) t d.Bplus z.Aminus ≤
      covariantHeatJetOrderTwoNormCurv S (kappaOf ϰ) (-kappaOf ϰ) T d.Bplus z.Aminus := by
    unfold covariantHeatJetOrderTwoNormCurv
    refine le_iInf fun v => le_iInf fun hv => iInf_le_of_le v
      (iInf_le_of_le (isPropagationFrom_of_horizon_le hle hv) ?_)
    exact max_le_max (covHolderNormOf_le_of_horizon_le _ _ hle _)
      (iSup₂_le fun s hs => le_iSup₂_of_le s (Ioc_subset_Ioc_right hle hs) le_rfl)
  have hpMono : weightedDerivativeMixedNorm (higgsAct S) d.Bplus t ⊤ 4
        (fun s => s ^ (kappaOf ϰ / 2)) p 0 ≤
      weightedDerivativeMixedNorm (higgsAct S) d.Bplus T ⊤ 4
        (fun s => s ^ (kappaOf ϰ / 2)) p 0 := by
    simp only [weightedDerivativeMixedNorm, covariantDerivativeWords, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, weightedWordMixedNorm]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono (Ioc_subset_Ioc_right hle) le_rfl)
  have haPow := hPow (show 0 ≤ 2 * a by positivity)
  rw [← neg_mul] at haPow
  refine ⟨hInit.mono_horizon ht hle, ((lossFactor_mono_time S hC₀ hWeight _ hle).trans
    hLoss).trans (hPow (by unfold deltaLossOf; positivity)),
    hSplit, ((max_le_max le_rfl hCov).trans hHiggs).trans (hPow (by
      exact inv_nonneg.mpr (by linarith [hγ₀.1]))),
    ((gronwallPertLoss_mono_horizon S hC₀ _ _ hle).trans hGr).trans (hPow ha),
    (hJetMono.trans hJet).trans haPow, ?_, (hCov.trans hRough).trans haPow,
    p, isPropagationFrom_of_horizon_le hle hp, hpMono.trans (hpNorm.trans ?_)⟩
  · let e := (γ₀ - 2) / 100
    let Q := eLpNorm (fun x => S.ρ (d.g 0 x) (z.Hplus x)) (ENNReal.ofReal (rOf ϰ)) volume
    have hT := ht.trans_le hle
    change ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * Q ≤ ENNReal.ofReal (T ^ e) at hReg
    have hQ := mul_le_mul' (le_refl (ENNReal.ofReal (T ^ (-1 / 2 : ℝ)))) hReg
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hT,
      show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hT,
      show -1 / 2 + e = -(1 / 2 - e) by ring] at hQ
    have he : 0 ≤ 1 / 2 - e := by dsimp [e]; linarith [hγ₀.2]
    calc
      _ ≤ ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * ENNReal.ofReal (t ^ (-(1 / 2 - e))) :=
        mul_le_mul' le_rfl (hQ.trans (hPow he))
      _ = ENNReal.ofReal (t ^ e) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add ht,
          show 1 / 2 + -(1 / 2 - e) = e by ring]
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (AdmissibleRestart.rpow_neg_le_rpow_neg_of_le ht hle ha) (Real.sqrt_nonneg _))

/-- Internal (#100; packet check). The incoming estimates depend on the smooth endpoint
and the preceding remainder, and are uniform in the mollifier. -/
private theorem packetAdjacentBasic_uniform_internal (S : YMHSetting n 𝔤 V) :
  ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2,
    ∀ᶠ _γ₁ : ℝ in 𝓝[>] 4, ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀,
    ∀ (Krem : ℝ → ℝ), (∀ β, 0 < Krem β) →
    ∃ C > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ {b₁ b₂ : RestartState S ϰ a ε δ γ₀}
    {d₁ d₂ : Prepared S}
    {u₁ : StepPath S} {τ : ℝ≥0},
    let T₁ := stateCap S ϰ a ε δ γ₀ b₁
    let T₂ := stateCap S ϰ a ε δ γ₀ b₂
    let z₁ := b₁.val.1
    let z₂ := b₂.val.1
    0 < τ → τ ≤ T₁ →
    IsPrepared S ϰ T₁ z₁ d₁ → IsPrepared S ϰ T₂ z₂ d₂ →
    PreparedSlabBoundsWeak S C₀ ϰ a γ₀ T₁ z₁ d₁ →
    PreparedSlabBoundsWeak S C₀ ϰ a γ₀ T₂ z₂ d₂ →
    z₂.Aplus = d₁.B τ + d₁.C τ → z₂.Hplus = d₁.H τ → z₂ = u₁.state τ →
    RemainderBounds S ϰ ε δ γ₀ (Krem (2 * deltaLossOf ϰ)) τ (2 * deltaLossOf ϰ) u₁ →
    OrdinaryBasicBounds S ϰ a ε δ γ₀ C T₂ τ b₂.val.2 d₂ z₂ (u₁.U τ) (u₁.Z τ) := by
  have hScale := ordinary_endpoint_scale_internal_thm S
  unfold ordinary_endpoint_scale_internal at hScale
  filter_upwards [eventually_ge_atTop (0 : ℝ), ordinaryForecastEndpoint_internal_thm S]
    with C₀ hC₀ hEndpoint
  filter_upwards [adjacent_parameters_internal, hScale, hEndpoint] with γ₀ hParam hScale hEndpoint
  obtain ⟨hγgt, hγlt, hParam⟩ := hParam
  obtain ⟨γ, hScale, hγ⟩ := (hScale.and
    (Ioo_mem_nhdsGT (show (4 : ℝ) < 5 by norm_num))).exists
  filter_upwards [hEndpoint] with γ₁ hEndpoint
  filter_upwards [hParam, hEndpoint] with a hParam hEndpoint
  obtain ⟨ha, _ha₁, hParam⟩ := hParam
  filter_upwards [hParam, hEndpoint, hScale] with ϰ hp hEndpoint hScale
  obtain ⟨hκ, hκ₂, hd, _hda, hr, _hSmallA, _hSmallR, hrκ, _hRough, hExp⟩ := hp
  obtain ⟨_, _, _, _, _, _, _, e, he, M₀, hM₀, hEndpoint⟩ := hEndpoint
  refine ⟨min e (1 / 2), lt_min he (by norm_num), ?_⟩
  intro ε hε Krem hKrem
  let κ := kappaOf ϰ
  let b := deltaLossOf ϰ
  let r := rOf ϰ
  let p := γ₀⁻¹ + r⁻¹ + b
  let M := max 1 ((volume : Measure Torus2) univ).toReal * M₀
  let K := M ^ 2 + M ^ γ + M ^ (3 : ℝ) + 10
  let R := Krem (2 * b)
  have hp : 0 < p := by dsimp [p, r, b]; positivity
  have hp₁ : p ≤ 1 / 2 := by dsimp only [p, r, b]; linarith
  have hM : 0 < M := mul_pos (zero_lt_one.trans_le (le_max_left _ _)) hM₀
  have hK : 0 < K := by dsimp [K]; positivity
  have hR : 0 < R := hKrem _
  have hεe := hε.2.trans (min_le_left _ _)
  have hεhalf := hε.2.trans (min_le_right _ _)
  have hε₁ : ε ≤ 1 := hεhalf.trans (by norm_num)
  obtain ⟨D, hD, hScale⟩ := hScale hK hε.1
  let J := R * (1 + D ^ (10 * b))
  let C := 2 + 2 / a + max 1 (Real.sqrt ((2 * b)⁻¹)) + M ^ (1 / 2 : ℝ) +
    M₀ ^ p⁻¹ + D + J + 2
  have hJ : 0 < J := by dsimp [J]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hCa₀ : 0 ≤ 2 / a := by positivity
  have hCb₀ : 0 ≤ max 1 (Real.sqrt ((2 * b)⁻¹)) := by positivity
  have hCF₀ : 0 ≤ M ^ (1 / 2 : ℝ) := by positivity
  have hCH₀ : 0 ≤ M₀ ^ p⁻¹ := by positivity
  have hCa : 2 / a ≤ C := by dsimp only [C]; linarith
  have hCb : max 1 (Real.sqrt ((2 * b)⁻¹)) ≤ C := by dsimp only [C]; linarith
  have hCF : M ^ (1 / 2 : ℝ) ≤ C := by dsimp only [C]; linarith
  have hCH : M₀ ^ p⁻¹ ≤ C := by dsimp only [C]; linarith
  have hCD : D ≤ C := by dsimp only [C]; linarith
  have hCJ : 2 + J ≤ C := by dsimp only [C]; linarith
  have hC₂ : 2 ≤ C := by dsimp only [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro δ hδ b₁ b₂ d₁ d₂ u₁ τ T₁ T₂ z₁ z₂
    hτ hτT hP₁ hP₂ hS₁ hS₂ hA₂ hΦ₂ hz hRem
  let t : ℝ := τ
  let H := (min (timeScale1 S ε δ r γ₀ z₂.Aplus z₂.Hplus) (timeScale2 S ε z₂.Aplus)).toReal
  let H₀ := (min (timeScale1 S ε δ r γ₀ z₂.Aplus 0) (timeScale2 S ε z₂.Aplus)).toReal
  have ht : 0 < t := by exact_mod_cast hτ
  have htT : t ≤ (T₁ : ℝ) := by exact_mod_cast hτT
  have hP₁' := hP₁
  have hP₂' := hP₂
  obtain ⟨_, _, _, _, hBs₁, _⟩ := hP₁'
  obtain ⟨_, _, _, _, hBs₂, _, _, _, hB₂, _⟩ := hP₂'
  have hCap₁ := adjacent_cap_internal S hε.1.le hδ.le b₁ d₁.Bplus hBs₁
  have hCap₂ := adjacent_cap_internal S hε.1.le hδ.le b₂ d₂.Bplus hBs₂
  have htMin := htT.trans hCap₁.2.2.1
  have ht₁ : t ≤ 1 := (htMin.trans (min_le_right _ _)).trans hε₁
  have hT₂ : 0 < (T₂ : ℝ) := hB₂.1.1
  have hT₂H : (T₂ : ℝ) ≤ H := hCap₂.2.2.2
  have hH : 0 < H := hT₂.trans_le hT₂H
  have hH₁ : H ≤ 1 := by
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((min_le_left _ _).trans (AdmissibleRestart.timeScale1_le_ofReal_eps S _ _ _ _ _ _))).trans ?_
    rwa [ENNReal.toReal_ofReal hε.1.le]
  have hH₀ : H ≤ H₀ := ENNReal.toReal_mono
    (AdmissibleRestart.min_timeScale_ne_top S _ _ _ _ _ _)
    (min_le_min (timeScale1_le_timeScale1_zero S _ _ _ _ _ _) le_rfl)
  have hSlabBounds := adjacent_smooth_bounds_internal S ha hd hε.1 hεhalf
    hT₂ hT₂H hH₁ b₂.property.2.1 hBs₂
    (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (AdmissibleRestart.timeScale1_le_ofReal_eps S _ _ _ _ _ _)) (min_le_left _ _))
    (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
      (timeScale2_le_one_of_isSmoothYMFlowFrom S ε hBs₂)) (min_le_right _ _))
  obtain ⟨_, _, hF, hΦ⟩ := hEndpoint hτ
    (htT.trans ((hCap₁.2.2.1.trans (min_le_right _ _)).trans hεe))
    (packetPrepared_mono_internal hτ hτT hP₁)
    (packetSlab_mono_internal hC₀ hκ₂ ha.le ⟨hγgt, hγlt⟩ ht htT hS₁)
  have hF' : ∀ x, twoFormNorm (curvature S z₂.Aplus x) ≤ M₀ * t ^ (-2 : ℝ) := hA₂ ▸ hF
  have hΦ' : ∀ x, ‖z₂.Hplus x‖ ≤ M₀ * t ^ (-p) := hΦ₂ ▸ hΦ
  have hFc : Continuous (fun x => ‖curvature S z₂.Aplus x 0 1‖) :=
    (continuous_curvature_zero_one S (b₂.property.2.1.of_le (by simp))).norm
  have hFenn : eLpNorm (fun x => twoFormNorm (curvature S z₂.Aplus x)) 2 volume ≤
      ENNReal.ofReal (M * t ^ (-2 : ℝ)) := by
    have hf (x : Torus2) : ‖‖curvature S z₂.Aplus x 0 1‖‖ ≤ M₀ * t ^ (-2 : ℝ) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), ← twoFormNorm_curvature_eq_norm]
      exact hF' x
    simpa only [twoFormNorm_curvature_eq_norm, M, mul_assoc] using
      adjacent_eLpNorm_internal hFc (q := 2) (by norm_num) hf
  have hΦc : Continuous z₂.Hplus :=
    continuous_of_continuous_comp_torusProj b₂.property.2.2.1.continuous
  have hΦenn (q : ℝ≥0∞) (hq : 1 ≤ q) :
      eLpNorm z₂.Hplus q volume ≤ ENNReal.ofReal (M * t ^ (-p)) := by
    simpa only [M, mul_assoc] using adjacent_eLpNorm_internal hΦc hq hΦ'
  have hr₁ : 1 ≤ r := by
    have h := (div_le_iff₀ hr).mp hrκ
    by_contra! hn
    have hh := mul_le_mul hκ₂.le hn.le hr.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  have htScale : t ≤ D * H ^ (1 / 10 : ℝ) :=
    hScale hδ ⟨ht, by simpa only [min_comm] using htMin⟩ b₂.property.2.1 hΦc
      (adjacent_endpoint_energy_internal S ht ht₁ hM hp₁ hγ hFenn
        (hΦenn 4 (by norm_num)) (hΦenn _ (by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr₁)))
  have hFreal : ENNReal.ofReal (curvatureL2 S z₂.Aplus) ≤
      ENNReal.ofReal (M * t ^ (-2 : ℝ)) := by
    rw [curvatureL2, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hFenn)]
    exact hFenn
  have hFinverse := adjacent_inverse_internal ht hM (by norm_num : (0 : ℝ) < 2) hFreal
  have hHenn : (⨆ x, ‖z₂.Hplus x‖ₑ) ≤ ENNReal.ofReal (M₀ * t ^ (-p)) := by
    refine iSup_le fun x => ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hΦ' x)
  have hHinverse := adjacent_inverse_internal ht hM₀ hp hHenn
  have hRem' := hRem t ⟨ht, le_rfl⟩
  have hz' : u₁.state t = z₂ := hz.symm
  simp only [hz', sub_self] at hRem'
  have hRA : globalCovHolderNormCurv S S.bracket κ 0 ε δ r γ₀ z₂.Aplus
      (z₂.Aminus - u₁.U t) ≤ ENNReal.ofReal (J * t ^ (100 * a)) := by
    refine hRem'.1.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show -(2 * b) / 2 = -b by ring]
    exact adjacent_remainder_power_internal ht ht₁ ENNReal.toReal_nonneg hD hR.le hd
      (htScale.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hH.le hH₀ (by norm_num)) hD.le)) hExp
  have hRH : globalCovHolderNorm S (higgsAct S) κ 0 ε δ r γ₀ z₂.Aplus
      (z₂.Hminus - u₁.Z t) ≤ ENNReal.ofReal (J * t ^ (100 * a)) := by
    refine hRem'.2.trans (ENNReal.ofReal_le_ofReal ?_)
    have hRJ : R ≤ J := le_mul_of_one_le_right hR.le (le_add_of_nonneg_right (by positivity))
    exact mul_le_mul hRJ
      (Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by linarith))
      (Real.rpow_nonneg ht.le _) hJ.le
  let L : ℝ := b₂.val.2
  have hL : 1 ≤ L := by
    dsimp only [L]
    exact_mod_cast b₂.property.1
  have hLpow : (b₂.val.2 : ℝ≥0∞) ^ a = ENNReal.ofReal (L ^ a) := by
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos (zero_lt_one.trans_le hL)]
  have hPairs := adjacent_rough_pairs_internal S hBs₂ hκ hκ₂ hε.1 hε₁ hδ
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (b₂.property.2.2.2.1.trans_eq hLpow) (b₂.property.2.2.2.2.trans_eq hLpow) hRA hRH
  have hPairBudget : ENNReal.ofReal (L ^ a) + ENNReal.ofReal (J * t ^ (100 * a)) +
      ENNReal.ofReal (L ^ a) ≤ ENNReal.ofReal (C * L ^ a) := by
    have hL₁ : 1 ≤ L ^ a := Real.one_le_rpow hL ha.le
    have htPow : t ^ (100 * a) ≤ 1 := Real.rpow_le_one ht.le ht₁ (by positivity)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ L ^ a + J * L ^ a + L ^ a := by gcongr; exact htPow.trans hL₁
      _ = (2 + J) * L ^ a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCJ (by positivity)
  have hRemBudget : ENNReal.ofReal (J * t ^ (100 * a)) ≤
      ENNReal.ofReal (C * t ^ (100 * a)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  refine ⟨?_, ?_, ?_, ?_, ?_, hPairs.1.trans hPairBudget, hPairs.2.trans hPairBudget,
    hRA.trans hRemBudget, hRH.trans hRemBudget⟩
  · intro s hs
    have h_curv := adjacent_prepared_curvatures_internal S hC₀ ha.le hd.le hP₂ hS₂ s hs
    have hs₁ : s ≤ 1 := (hs.2.trans hT₂H).trans hH₁
    have hSup₁ : (⨆ x, twoFormNorm (curvature S (d₂.Bplus s) x)) ≤ s ^ (-1 - a) :=
      ciSup_le fun x => (h_curv x).1
    have hSup₂ : (⨆ x, twoFormNorm (curvature S (d₂.B s) x)) ≤ s ^ (-1 - a) :=
      ciSup_le fun x => (h_curv x).2.trans
        (Real.rpow_le_rpow_of_exponent_ge hs.1 hs₁ (by linarith))
    calc
      _ ≤ s ^ (1 + a) * (s ^ (-1 - a) + s ^ (-1 - a)) :=
        mul_le_mul_of_nonneg_left (add_le_add hSup₁ hSup₂) (Real.rpow_nonneg hs.1.le _)
      _ = 2 := by rw [← two_mul, mul_left_comm, ← Real.rpow_add hs.1,
          show 1 + a + (-1 - a) = 0 by ring, Real.rpow_zero, mul_one]
      _ ≤ C := hC₂
  · exact fun s hs => (hSlabBounds.1 s hs).trans (mul_le_mul_of_nonneg_right hCa (by positivity))
  · exact hSlabBounds.2.trans (mul_le_mul_of_nonneg_right hCb
      (le_min (by positivity) ENNReal.toReal_nonneg))
  · rw [mul_min, mul_min]
    refine le_min ?_ (le_min ?_ ?_)
    · exact (ENNReal.ofReal_le_ofReal htMin).trans
        (le_mul_of_one_le_left' (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)))
    · rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num] at hCF
      simpa only [show -(2 : ℝ)⁻¹ = -1 / 2 by norm_num] using
        hFinverse.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hCF) le_rfl)
    · exact hHinverse.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hCH) le_rfl)
  · exact htScale.trans (mul_le_mul_of_nonneg_right hCD (by positivity))

/-- Internal (#100; packet check). The large Higgs row and its trace restrict to a shorter slab. -/
private theorem stepEnergy_largeHiggs_restrict_internal (S : YMHSetting n 𝔤 V)
    {r T t : ℝ} {B C : ℝ → Torus2 → Conn} {h₀ : Torus2 → V}
    {h : ℝ → Torus2 → V} (ht : t ≤ T) (hh : IsLargeHiggs S r T B C h₀ h) :
    IsLargeHiggs S r t B C h₀ h := by
  have hsub : Ioc (0 : ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht
  exact ⟨⟨hh.1.1.mono (prod_mono hsub Subset.rfl),
    fun s hs => hh.1.2 s (interior_mono hsub hs)⟩,
    ⟨hh.2.1, hh.2.2.mono_left (nhdsWithin_mono 0 hsub)⟩⟩

/-- Internal (#100; packet check). The decrease only uses the large Higgs path on the positive
slab. -/
private theorem stepEnergy_decrease_congr_internal (S : YMHSetting n 𝔤 V)
    {r γ₁ c₄ cᵣ t : ℝ} {Bs A : ℝ → Torus2 → Conn} {h₀ : Torus2 → V}
    {h h' : ℝ → Torus2 → V} (ht : 0 < t) (he : EqOn h h' (Ioc 0 t)) :
    deterministicDecrease S r γ₁ c₄ cᵣ t Bs A h₀ h =
      deterministicDecrease S r γ₁ c₄ cᵣ t Bs A h₀ h' := by
  have hD : higgsFourDissipation S t A h = higgsFourDissipation S t A h' := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    dsimp only
    rw [he hs]
  unfold deterministicDecrease
  rw [he ⟨ht, le_rfl⟩, hD]

/-- Internal (#100; packet check). The scalar replacement exponent is in the Young range under the
packet's small-parameter choices. -/
private theorem stepEnergy_higgsParameters_internal :
    ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, ∀ᶠ γ₁ : ℝ in 𝓝[>] 4, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
      let p := (γ₀⁻¹ + (rOf ϰ)⁻¹ + deltaLossOf ϰ)⁻¹
      let e := (1 - lambdaOf ϰ - 2 * deltaLossOf ϰ) / 2 - γ₀⁻¹ - lambda2Of ϰ
      let b := γ₁ - 1 - p * e
      0 < p ∧ 0 < e ∧ 0 < b ∧ b / (γ₁ + 2 - b) ≤ 1 - kappaOf ϰ ∧
        2 * deltaLossOf ϰ < 1 - lambdaOf ϰ := by
  filter_upwards [Ioo_mem_nhdsGT (show (2 : ℝ) < 5 / 2 by norm_num)] with γ₀ hγ₀
  have hγ₀p : 0 < γ₀ := by linarith only [hγ₀.1]
  filter_upwards [Ioo_mem_nhdsGT (show (4 : ℝ) < γ₀ + 2 by linarith only [hγ₀.1])]
    with γ₁ hγ₁
  let q (x : ℝ) := γ₀⁻¹ + x ^ (128 : ℕ) + deltaLossOf x
  let e (x : ℝ) := (1 - lambdaOf x - 2 * deltaLossOf x) / 2 - γ₀⁻¹ - lambda2Of x
  let b (x : ℝ) := γ₁ - 1 - (q x)⁻¹ * e x
  let d (x : ℝ) := γ₁ + 2 - b x
  let gap (x : ℝ) := 1 - kappaOf x - b x / d x
  let hasRoom (x : ℝ) := 1 - lambdaOf x - 2 * deltaLossOf x
  have hq0 : q 0 = γ₀⁻¹ := by simp [q, deltaLossOf]
  have he0 : e 0 = 1 / 2 - γ₀⁻¹ := by simp [e, lambdaOf, deltaLossOf, lambda2Of]
  have hb0 : b 0 = γ₁ - γ₀ / 2 := by
    dsimp only [b]
    rw [hq0, he0, inv_inv]
    field_simp [hγ₀p.ne']
    ring
  have hd0 : d 0 = 2 + γ₀ / 2 := by dsimp only [d]; rw [hb0]; ring
  have hQ : 0 < q 0 := by rw [hq0]; exact inv_pos.mpr hγ₀p
  have hE : 0 < e 0 := by
    rw [he0, sub_pos, inv_eq_one_div]
    exact (div_lt_iff₀ hγ₀p).2 (by linarith only [hγ₀.1])
  have hB : 0 < b 0 := by rw [hb0]; linarith only [hγ₁.1, hγ₀.2]
  have hD : 0 < d 0 := by rw [hd0]; positivity
  have hGap : 0 < gap 0 := by
    dsimp [gap, kappaOf]
    simp only [zero_pow (by decide : (64 : ℕ) ≠ 0), sub_zero, sub_pos]
    exact (div_lt_iff₀ hD).2 (by rw [hb0, hd0]; linarith only [hγ₁.2])
  have hRoom : 0 < hasRoom 0 := by simp [hasRoom, lambdaOf, deltaLossOf]
  have cq : ContinuousAt q 0 := by unfold q deltaLossOf; fun_prop
  have ce : ContinuousAt e 0 := by unfold e lambdaOf lambda2Of deltaLossOf; fun_prop
  have cb : ContinuousAt b 0 :=
    continuousAt_const.sub ((cq.inv₀ hQ.ne').mul ce)
  have cd : ContinuousAt d 0 := continuousAt_const.sub cb
  have cκ : ContinuousAt kappaOf 0 := by unfold kappaOf; fun_prop
  have cg : ContinuousAt gap 0 :=
    (continuousAt_const.sub cκ).sub (cb.div cd hD.ne')
  have cRoom : ContinuousAt hasRoom 0 := by unfold hasRoom lambdaOf deltaLossOf; fun_prop
  have hI {f : ℝ → ℝ} (hf : ContinuousAt f 0) (hpos : 0 < f 0) :
      ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < f x :=
    (hf.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hpos)
  filter_upwards [hI cq hQ, hI ce hE, hI cb hB, hI cg hGap, hI cRoom hRoom]
    with ϰ hq he hb hg hr
  have hInv : (rOf ϰ)⁻¹ = ϰ ^ (128 : ℕ) := by
    unfold rOf
    rw [zpow_neg, inv_inv]
    rfl
  have hg' : b ϰ / d ϰ ≤ 1 - kappaOf ϰ := (sub_pos.mp hg).le
  have hr' : 2 * deltaLossOf ϰ < 1 - lambdaOf ϰ := sub_pos.mp hr
  simpa only [hInv, q, e, b, d] using ⟨inv_pos.mpr hq, he, hb, hg', hr'⟩

/-- Internal (#100; packet check). Combine the connection replacement with the proved Higgs
replacement. -/
private theorem ordinaryStep_replacement_of_curvature_internal (S : YMHSetting n 𝔤 V)
    (hCurv : ordinaryStep_curvatureReplacement_internal S) :
    ordinaryStep_replacement_internal S := by
  unfold ordinaryStep_curvatureReplacement_internal at hCurv
  unfold ordinaryStep_replacement_internal
  filter_upwards [hCurv] with C₀ hCurv
  filter_upwards [hCurv, stepEnergy_higgsParameters_internal,
    Proofs.eventually_iterationParameterBounds_internal] with γ₀ hCurv hs hp
  filter_upwards [hCurv, hs, hp] with γ₁ hCurv hs hp
  filter_upwards [hCurv, hp] with a hCurv hp
  filter_upwards [hCurv, hs, hp] with ϰ hCurv hs hp
  obtain ⟨hP, hE, hB, hRatio, hRoom⟩ := hs
  intro ε c₄ cᵣ Kmid Cbasic δ₀ Krem hε hc₄ hcᵣ hKmid hCbasic hδ₀ hKrem
  let β := 2 * deltaLossOf ϰ
  obtain ⟨CF, hCF, hCurv⟩ := hCurv ε Cbasic δ₀ Krem hε hCbasic hδ₀ hKrem
  obtain ⟨CH, hCH, hHiggs⟩ :=
    ordinaryStep_higgsReplacement_internal S (a := a) hp.gammaOne_gt
      ⟨hp.kappa_pos, hp.kappa_lt_half⟩ hε hc₄ hcᵣ hKmid.le hCbasic (hKrem β).le hP hE
      ⟨hB, hRatio⟩
  refine ⟨CF + CH, add_pos hCF hCH, ?_⟩
  intro δ hδ z L d τ t U Z T hAdm hτ ht htT hPrep hSlab hBasic hRem h Hplus v vlin hRows hFour
  have hF := hCurv δ hδ hAdm hτ ht htT hPrep hSlab hBasic hRem h Hplus v vlin hRows
  have hH := hHiggs hAdm hτ ht htT hPrep hBasic (hRem β le_rfl hRoom) h Hplus v vlin hRows hFour
  let D := deterministicDecrease S (rOf ϰ) γ₁ c₄ cᵣ t d.Bplus (d.B + d.C) z.Hplus h
  let powT := (t : ℝ) ^ (-1 + kappaOf ϰ)
  let F := iterationTerms S γ₁ 0 t d.Bplus z.Hplus
  let H : TransferRows 𝔤 V → ℝ := ordinaryStep_higgsTerm_internal γ₁ Kmid t z.Hplus
  let obj := iterationTerms S γ₁ Kmid t d.Bplus z.Hplus
  have hSum (v : TransferRows 𝔤 V) : obj v = F v + H v := by
    simp only [obj, F, H, ordinaryStep_higgsTerm_internal, lpNorm, iterationTerms,
      zero_mul, add_zero]
  change |F v - F vlin| ≤ CF * powT at hF
  change |H v - H vlin| ≤ D / 4 + CH * powT at hH
  change |obj v - obj vlin| ≤ D / 4 + (CF + CH) * powT
  rw [hSum, hSum, add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add hF hH).trans_eq (by ring))

/-- Internal (#100; packet check). The energy and replacement estimates need only the smooth
endpoint of the current slab, so the error budget is independent of its mollifier. -/
private theorem packetEnergy_uniform_internal (S : YMHSetting n 𝔤 V) :
  ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2,
    ∀ᶠ γ₁ : ℝ in 𝓝[>] 4, ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ c₄ > (0 : ℝ), ∃ cᵣ > (0 : ℝ), ∀ Krough > (0 : ℝ),
    ∃ Kmid > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
    ∀ ε ∈ Ioc 0 ε₀, ∀ (Cbasic δ₀ : ℝ) (Krem : ℝ → ℝ),
    0 < Cbasic → 0 < δ₀ → (∀ β, 0 < Krem β) →
    ∃ C > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀,
    ∀ {z₂ : Split 𝔤 V} {L : ℕ} {d₂ : Prepared S} {zd : Split 𝔤 V} {τ t : ℝ≥0}
      {U : TestDual Conn} {Z : TestDual V},
    let T₂ := capOf S ε δ (rOf ϰ) γ₀ z₂.Aplus z₂.Hplus L
    IsLAdmissible S ϰ a ε δ γ₀ L z₂ → 0 < τ → 0 < t → t ≤ T₂ →
    IsPrepared S ϰ T₂ z₂ d₂ →
    PreparedSlabBoundsWeak S C₀ ϰ a γ₀ T₂ z₂ d₂ →
    HasIterationWitness S C₀ ϰ a Krough T₂ z₂ d₂ →
    zd.Aplus = d₂.B t + d₂.C t → zd.Hplus = d₂.H t →
    OrdinaryBasicBounds S ϰ a ε δ γ₀ Cbasic T₂ τ L d₂ z₂ U Z →
    (∀ β, 2 * deltaLossOf ϰ ≤ β → β < 1 - lambdaOf ϰ →
      RemainderAtSplit S ϰ ε δ γ₀ (Krem β) τ β z₂ U Z) →
    StepEnergyBounds S ϰ γ₁ c₄ cᵣ Kmid C t d₂ z₂ zd U Z := by
  have hReplacement := ordinaryStep_replacement_of_curvature_internal S
    (ordinaryStep_curvatureReplacement_internal_thm S)
  unfold ordinaryStep_replacement_internal at hReplacement
  have hMid := ordinaryStep_midEnergy_internal S
  filter_upwards [hMid, hReplacement] with C₀ hMid hReplace
  filter_upwards [hMid, hReplace, Proofs.eventually_iterationParameterBounds_internal]
    with γ₀ hMid hReplace hp
  filter_upwards [hMid, hReplace, hp] with γ₁ hMid hReplace hp
  filter_upwards [hMid, hReplace, hp] with a hMid hReplace hp
  filter_upwards [hMid, hReplace, hp, largeHiggs_eqOn S] with ϰ hMid hReplace hp hLarge
  obtain ⟨c₄, hc₄, cᵣ, hcᵣ, hMid⟩ := hMid
  refine ⟨c₄, hc₄, cᵣ, hcᵣ, fun Krough hKrough => ?_⟩
  obtain ⟨Kmid, hKmid, ε₀, hε₀, hMid⟩ := hMid Krough hKrough
  refine ⟨Kmid, hKmid, ε₀, hε₀.1, ?_⟩
  intro ε hε Cbasic δ₀ Krem hCbasic hδ₀ hKrem
  obtain ⟨C', hC', hReplace⟩ :=
    hReplace ε c₄ cᵣ Kmid Cbasic δ₀ Krem
      ⟨hε.1, hε.2.trans hε₀.2⟩ hc₄ hcᵣ hKmid hCbasic hδ₀ hKrem
  let C := max C' Kmid
  refine ⟨C, hC'.trans_le (le_max_left _ _), ?_⟩
  intro δ hδ z L d zd τ t U Z T hAdm hτ ht htT hCap hSlab hWitness hAz hHz hBasic hRem
  let κ := kappaOf ϰ
  let r := rOf ϰ
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have htT' : (t : ℝ) ≤ T := NNReal.coe_le_coe.mpr htT
  have hT : 0 < (T : ℝ) := ht'.trans_le htT'
  have hTε : (T : ℝ) ≤ ε := by
    dsimp only [T, capOf]
    rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]
    exact AdmissibleRestart.restartHorizon_le_eps S δ r γ₀ L hε.1.le z.Aplus z.Hplus
  have hT₁ := hTε.trans (hε.2.trans hε₀.2)
  have ht₁ := htT'.trans hT₁
  have hMidData := hMid ⟨hT, hTε.trans hε.2⟩ hAdm.2.2.1 hCap hSlab hWitness
  obtain ⟨h, Hplus, v, hh, hHplus, hv, ⟨B₀, hB₀⟩, hE⟩ := hMidData
  have hPrepared := hCap
  obtain ⟨Aplus, _, hAplus, _, hBs, _, _, _, _, _, _, _, hSol, _⟩ := hPrepared
  have hBsI : IsYMFlowOn S (Icc 0 (t : ℝ)) d.Bplus := hBs.1.mono Icc_subset_Ici_self
  have hAplus' : IsRepresentedBy Aplus (d.Bplus 0) := hBs.2.symm ▸ hAplus
  have hInit :=
    Proofs.restart_isInitialClassFlow_of_smooth_slab S hp.kappa_pos ⟨ht', ht₁⟩ hBsI hAplus'
  obtain ⟨⟨_, hFlow, A, hA, _, hRep⟩, hF, hDF⟩ := hInit
  have hBasicRows := hBasic
  obtain ⟨_, _, _, _, _, hUbound, hZbound, _, _⟩ := hBasicRows
  have hUtrace := mem_negHolderSpace_of_globalCovHolderNormCurv_ne_top S
    ((le_self_add.trans hUbound).trans_lt ENNReal.ofReal_lt_top).ne
  have hZtrace := mem_negHolderSpace_of_globalCovHolderNorm_ne_top S
    ((le_self_add.trans hZbound).trans_lt ENNReal.ofReal_lt_top).ne
  have hUniA {U₀ : TestDual Conn} (hu : U₀ ∈ negHolderSpace (-κ)) :=
    existsUnique_isCovHeatPropagationCurv S hp.kappa_pos hp.kappa_lt_half ht' hFlow
      ⟨A, hA, hRep⟩ hF hDF hu
  have hUniH {Z₀ : TestDual V} (hz : Z₀ ∈ negHolderSpace (-κ)) :=
    existsUnique_isCovHeatPropagation S hp.kappa_pos hp.kappa_lt_half ht' hFlow
      ⟨A, hA, hRep⟩ hF hDF hz
  have hva := isPropagationFrom_of_horizon_le htT' hv.1
  have hvp := isPropagationFrom_of_horizon_le htT' hv.2.1
  have hvm := isPropagationFrom_of_horizon_le htT' hv.2.2
  have hU := hUniA hUtrace
  have hZ := hUniH hZtrace
  obtain ⟨Alin, hAlin⟩ := hU.1
  obtain ⟨Hlin, hHlin⟩ := hZ.1
  let vlin : TransferRows 𝔤 V := ⟨Alin, v.hplus, Hlin⟩
  have hh' := stepEnergy_largeHiggs_restrict_internal S htT' hh
  have hTransfer : IsStepEnergyTransfer S ϰ t d z U Z h Hplus v vlin :=
    ⟨hh', hHplus, ⟨hva, hvp, hvm⟩, hAlin, hvp, hHlin⟩
  have htI : (t : ℝ) ∈ Ioc (0 : ℝ) (t : ℝ) := ⟨ht', le_rfl⟩
  obtain ⟨he, hFour⟩ := hE t ⟨ht', htT'⟩
  have hFin₀ : covEnergy S r γ₁ 3 z.Aplus z.Hplus < ⊤ := by simpa only [hBs.2] using he.1
  have hFin₁ : covEnergy S r γ₁ 3 zd.Aplus zd.Hplus < ⊤ := by
    simpa only [hAz, hHz, Pi.add_apply] using he.2.1
  intro _hγ
  refine ⟨hFin₀, hFin₁, ⟨h, Hplus, v, vlin, hTransfer⟩, ?_⟩
  intro h' Hplus' v' vlin' hRows
  have heq := hHplus.testDual_eq hRows.2.1
  subst Hplus'
  have hHiggsEq : EqOn h h' (Ioc 0 (t : ℝ)) :=
    hLarge ht' ht₁ (Proofs.isDeterministicBackground_mono_horizon hB₀ ht' htT')
      (Proofs.isDeterministicSystemSol_mono_horizon hSol ht' htT') hh' hRows.1
  have hD := stepEnergy_decrease_congr_internal S (r := r) (γ₁ := γ₁) (c₄ := c₄) (cᵣ := cᵣ)
    (Bs := d.Bplus) (A := d.B + d.C) (h₀ := z.Hplus) ht' hHiggsEq
  have hVa := IsPropagationFrom.mem_negHolderSpace_of_nonneg_horizon hv.1 hT.le
  have hVp := IsPropagationFrom.mem_negHolderSpace_of_nonneg_horizon hv.2.1 hT.le
  have hVm := IsPropagationFrom.mem_negHolderSpace_of_nonneg_horizon hv.2.2 hT.le
  have hV₁ := (hUniA hVa).2 _ _ hva hRows.2.2.1.1 t htI
  have hV₂ := (hUniH hVp).2 _ _ hvp hRows.2.2.1.2.1 t htI
  have hV₃ := (hUniH hVm).2 _ _ hvm hRows.2.2.1.2.2 t htI
  have hObj : iterationTerms S γ₁ Kmid t d.Bplus z.Hplus v =
      iterationTerms S γ₁ Kmid t d.Bplus z.Hplus v' := by
    simp only [iterationTerms, hV₁, hV₂, hV₃]
  have hMono₁ : Kmid * (t : ℝ) ^ (-1 + κ) ≤ C * (t : ℝ) ^ (-1 + κ) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht'.le _)
  have hMono₂ : C' * (t : ℝ) ^ (-1 + κ) ≤ C * (t : ℝ) ^ (-1 + κ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht'.le _)
  have hR := hReplace δ hδ (U := U) (Z := Z) hAdm hτ ht htT hCap hSlab hBasic hRem
    h' Hplus v' vlin' hRows (hV₂ ▸ hFour)
  let D := deterministicDecrease S r γ₁ c₄ cᵣ t d.Bplus (d.B + d.C) z.Hplus h'
  let E₀ := (covEnergy S r γ₁ 3 z.Aplus z.Hplus).toReal
  let E₁ := (covEnergy S r γ₁ 3 zd.Aplus zd.Hplus).toReal
  let obj := iterationTerms S γ₁ Kmid t d.Bplus z.Hplus
  let b := C * (t : ℝ) ^ (-1 + κ)
  change E₁ ≤ E₀ - D / 2 + b + obj v' ∧
    |obj v' - obj vlin'| ≤ D / 4 + b ∧ E₁ ≤ E₀ - D / 4 + 2 * b + obj vlin'
  have hMidI : E₁ ≤ E₀ - D / 2 + Kmid * (t : ℝ) ^ (-1 + κ) + obj v' := by
    have hi := he.2.2.1
    dsimp only [E₀, E₁, D, obj]
    rw [hAz, hHz, ← hD, ← hObj]
    simp only [hBs.2, Pi.add_apply] at hi
    dsimp only [iterationTerms]
    linarith only [hi]
  have hMidI' : E₁ ≤ E₀ - D / 2 + b + obj v' := by linarith only [hMidI, hMono₁]
  have hR' : |obj v' - obj vlin'| ≤ D / 4 + b :=
    hR.trans (add_le_add_right hMono₂ _)
  have hSigned := (le_abs_self (obj v' - obj vlin')).trans hR'
  exact ⟨hMidI', hR', by linarith only [hMidI', hSigned]⟩

/-- Internal (#100; packet check). The basic bounds persist when their constant increases. -/
private theorem packetBasicBounds_mono_internal {S : YMHSetting n 𝔤 V}
    {ϰ a ε δ γ₀ C C' : ℝ} {T τ : ℝ≥0} {L : ℕ} {d : Prepared S} {z : Split 𝔤 V}
    {U : TestDual Conn} {Z : TestDual V} (hC : C ≤ C')
    (h : OrdinaryBasicBounds S ϰ a ε δ γ₀ C T τ L d z U Z) :
    OrdinaryBasicBounds S ϰ a ε δ γ₀ C' T τ L d z U Z := by
  obtain ⟨hCurv, hL2, hDiss, hTime, hScale, hConn, hHiggs, hRemConn, hRemHiggs⟩ := h
  exact ⟨fun s hs => (hCurv s hs).trans hC,
    fun s hs => (hL2 s hs).trans (mul_le_mul_of_nonneg_right hC (by positivity)),
    hDiss.trans (mul_le_mul_of_nonneg_right hC (le_min (by positivity) ENNReal.toReal_nonneg)),
    hTime.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hC) le_rfl),
    hScale.trans (mul_le_mul_of_nonneg_right hC (by positivity)),
    hConn.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (by positivity))),
    hHiggs.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (by positivity))),
    hRemConn.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (by positivity))),
    hRemHiggs.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (by positivity)))⟩

/-- Internal (#100; packet check). The energy inequalities persist when their error increases. -/
private theorem packetStepEnergyBounds_mono_internal {S : YMHSetting n 𝔤 V}
    {ϰ γ₁ c₄ cᵣ Kmid C C' t : ℝ} {d : Prepared S} {z zd : Split 𝔤 V}
    {U : TestDual Conn} {Z : TestDual V} (ht : 0 ≤ t) (hC : C ≤ C')
    (h : StepEnergyBounds S ϰ γ₁ c₄ cᵣ Kmid C t d z zd U Z) :
    StepEnergyBounds S ϰ γ₁ c₄ cᵣ Kmid C' t d z zd U Z := by
  intro hγ
  obtain ⟨hFinite, hFinite', hExists, hRows⟩ := h hγ
  refine ⟨hFinite, hFinite', hExists, fun h Hplus v vlin hTransfer => ?_⟩
  obtain ⟨hMid, hReplace, hFinal⟩ := hRows h Hplus v vlin hTransfer
  have hError := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg ht (-1 + kappaOf ϰ))
  dsimp only at hMid hReplace hFinal ⊢
  exact ⟨by linarith only [hMid, hError], by linarith only [hReplace, hError],
    by linarith only [hFinal, hError]⟩

/-- Internal (#100; packet check). The C5 interface supplies one family of maps for
the lifetime, endpoint, remainder, step estimates and signed expectation clauses. -/
theorem ordinaryRestartAtWeak_of_closeAndSelect_internal (S : YMHSetting n 𝔤 V) :
    closeAndSelectContract.{uLaw, _, _} S → ordinaryRestartAtWeak_internal.{_, _, uLaw} S := by
  intro hClose χ hχ
  have hPrep := selectPreparationForIteration_uniform_internal_thm S
  have hTail := universalLifetimeAtSmallCap_internal_thm.{uLaw, _, _} S χ hχ
  have hRem := closedStepRemaindersAtThreshold_internal_thm S χ hχ
  have hBasic := packetAdjacentBasic_uniform_internal S
  have hEnergy := packetEnergy_uniform_internal S
  have hChange := expectationOneStepAt_of_closeAndSelect_internal.{uLaw, _, _} S χ hχ
  have hClose := hClose χ hχ
  unfold selectPreparationForIteration_uniform_internal at hPrep
  filter_upwards [hClose, hPrep, hTail, hRem, hBasic, hEnergy, hChange, eventually_ge_atTop (0 : ℝ)]
    with C₀ hClose hPrep hTail hRem hBasic hEnergy hChange hC₀
  filter_upwards [hClose, hPrep, hRem, hBasic, hEnergy, hChange,
    Ioo_mem_nhdsGT (show (2 : ℝ) < 3 by norm_num)]
    with γ₀ hClose hPrep hRem hBasic hEnergy hChange hγ₀
  filter_upwards [hClose, hBasic, hEnergy, hChange] with γ₁ hClose hBasic hEnergy hChange
  obtain ⟨hγ₁, hChange⟩ := hChange
  refine ⟨hγ₁, ?_⟩
  filter_upwards [hClose, hPrep, hRem, hBasic, hEnergy, hChange,
    self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)]
    with a hClose hPrep hRem hBasic hEnergy hChange ha
  filter_upwards [hClose, hPrep, hTail, hRem, hBasic, hEnergy, hChange,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)]
    with ϰ hClose hPrep hTail hRem hBasic hEnergy hChange hϰ
  have hβRoom : 2 * deltaLossOf ϰ < 1 - lambdaOf ϰ := by
    have hΔ : deltaLossOf ϰ ≤ ϰ := pow_le_of_le_one hϰ.1.le (by linarith [hϰ.2]) (by decide)
    have hLambda : lambdaOf ϰ ≤ ϰ := pow_le_of_le_one hϰ.1.le (by linarith [hϰ.2]) (by decide)
    linarith only [hΔ, hLambda, hϰ.2]
  obtain ⟨eClose, heClose, hClose⟩ := hClose
  obtain ⟨Krough, hKrough, ePrep, hePrep, hPrep⟩ := hPrep
  obtain ⟨T₀, hT₀, c, hc, hTail⟩ := hTail
  obtain ⟨eRem, heRem, Krem, hKrem, hRem⟩ := hRem
  obtain ⟨eBasic, heBasic, hBasic⟩ := hBasic
  obtain ⟨c₄, hc₄, cᵣ, hcᵣ, hEnergy⟩ := hEnergy
  obtain ⟨Kmid, hKmid, eEnergy, heEnergy, hEnergy⟩ := hEnergy Krough hKrough
  obtain ⟨eChange, heChange, hChange⟩ := hChange
  let ceiling : ℝ := 10 ^ (-10 : ℤ)
  let ε :=
    min eClose (min ePrep (min T₀ (min eRem (min eBasic (min eEnergy (min eChange ceiling))))))
  have hε : 0 < ε := lt_min heClose (lt_min hePrep (lt_min hT₀.1 (lt_min heRem
    (lt_min heBasic (lt_min heEnergy (lt_min heChange (zpow_pos (by norm_num) _)))))))
  have hεAll : ε ≤ eClose ∧ ε ≤ ePrep ∧ ε ≤ T₀ ∧ ε ≤ eRem ∧
      ε ≤ eBasic ∧ ε ≤ eEnergy ∧ ε ≤ eChange ∧ ε ≤ ceiling := by
    simpa only [ε, le_min_iff] using le_refl ε
  obtain ⟨hεClose, hεPrep, hεT, hεRem, hεBasic, hεEnergy, hεChange, hεCeiling⟩ := hεAll
  obtain ⟨Cb, hCb, hBasic⟩ := hBasic ε ⟨hε, hεBasic⟩ Krem hKrem
  obtain ⟨Ce, hCe, hEnergy⟩ := hEnergy ε ⟨hε, hεEnergy⟩ Cb 1 Krem hCb zero_lt_one hKrem
  obtain ⟨Cchange, hCchange, hChange⟩ := hChange Krough hKrough ε ⟨hε, hεChange⟩ 1 zero_lt_one
  refine ⟨ε, ⟨hε, hεCeiling⟩, c, hc, c₄, hc₄, cᵣ, hcᵣ, Kmid, hKmid,
    max Cb Ce, hCe.trans_le (le_max_right ..), 1, zero_lt_one, Krem, hKrem,
    Cchange, hCchange, ?_⟩
  intro δ hδ ρ hρ
  obtain ⟨d, Bext, hd, hHrough, hData⟩ := hPrep ε ⟨hε, hεPrep⟩ δ hδ
  obtain ⟨M, E, hM⟩ := hClose ε ⟨hε, hεClose⟩ δ hδ.1 ρ hρ Krough hKrough
    d Bext hd hHrough hData
  have ⟨hPlan, hContinuation, hCausal, hPathMeas, hEm, hFull, hPath⟩ := hM
  refine ⟨M, ?_, ?_, hCausal, hPathMeas, ?_⟩
  · rw [hPlan, hContinuation]
    exact fun b => (hData b).1
  · rwa [hPlan, hContinuation]
  intro Ω mΩ P _hP 𝓕 _hRight W hW hNull
  have hEnd := RestartEndpointAt_of_closeAndSelect_internal P 𝓕 W hW d Bext hd hHrough hData M E hM
  -- Apply the C4 core at the rough budget already chosen by the preparation selection.
  have hRemainder : remainderAt_internal χ ρ Krem P 𝓕 W M := by
    intro σ hσ hFinite b hb
    have hHit : ∀ᵐ x ∂P, restartInput W σ b x ∈ E := by
      apply hW.ae_ordinaryRestart_mem_of_ae_ae hσ hFinite hb hEm
      exact Eventually.of_forall fun q =>
        (ae_map_iff hW.measurable_testedWienerPath.aemeasurable
          (hEm.preimage measurable_prodMk_left)).2 (hFull P 𝓕 W hW q)
    filter_upwards [hHit] with x hx
    let i := restartInput W σ b x
    let τ := M.duration i
    let w := shiftNoise W σ x
    obtain ⟨hτ, hτCap, hLifetime, hCertified, hLinear, hClosed, _, _⟩ :=
      hPath (b x) w ⟨hW.isDistribution_shiftNoise σ x, hW.continuous_shiftNoise σ x⟩ hx
    have hPrepared := (hData (b x)).1.1
    obtain ⟨hκ, hκHalf, _⟩ := hPrepared.exponents_internal
    have ht : 0 < (τ : ℝ) := NNReal.coe_pos.mpr hτ
    obtain ⟨hInitial, hLoss, hSplit, hHiggs, _⟩ :=
      packetSlab_mono_internal hC₀ hκHalf ha.le hγ₀ ht
        (NNReal.coe_le_coe.mpr hτCap) (hData (b x)).2.1
    obtain ⟨u, huClosed, huRemainder⟩ :=
      hRem ε ⟨hε, hεRem⟩ δ hδ.1 ρ hρ (b x).property hτ hτCap hPrepared
        hInitial hLoss hSplit hHiggs hLinear hCertified
    dsimp only
    rw [hPlan, hContinuation]
    refine ⟨hτ, hτCap, hLifetime, hCertified, hClosed, fun β hβ hβ' t ht' => ?_⟩
    obtain ⟨_, _, hU, hZ, hState⟩ := closedRestart_eqOn_internal_thm S
      (u := M.path i) hκ hκHalf hτ hτCap hPrepared hClosed huClosed t ht'
    change RemainderAtSplit S ϰ ε δ γ₀ (Krem β) τ β
      ((M.path i).state t) ((M.path i).U t) ((M.path i).Z t)
    rw [hState, hU, hZ]
    exact huRemainder β hβ hβ' t ht'
  refine ⟨?_, hEnd, hRemainder, ?_,
    hChange δ hδ ρ hρ d Bext hd hHrough hData M E hM P 𝓕 W hW hNull⟩
  · intro σ hσ hFinite b hb
    rw [hPlan, hContinuation]
    have hCap (x : Ω) : (stateCap S ϰ a ε δ γ₀ (b x) : ℝ) ∈ Ioc 0 T₀ := by
      obtain ⟨_, _, _, _, _, _, _, _, hFlow, _⟩ := (hData (b x)).1.1
      refine ⟨hFlow.1.1, ?_⟩
      rw [stateCap, capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg]
      exact (AdmissibleRestart.restartHorizon_le_eps S δ (rOf ϰ) γ₀ (b x).val.2 hε.le _ _).trans hεT
    apply hTail ρ hρ a ε δ γ₀ hε hδ.1 P 𝓕 W hW hNull σ hσ hFinite b hb hCap (d ∘ b) (Bext ∘ b)
      (fun x => (hData (b x)).1)
    let : MeasurableSpace Ω := hσ.measurableSpace
    have hProd {X : Type} [MeasurableSpace X] :
        Measurable (fun q : Ω × X => (b q.1, q.2)) :=
      (hb.comp measurable_fst).prodMk measurable_snd
    exact ⟨fun φ => ⟨(hd.1 φ).1.comp hb, (hd.1 φ).2.comp hb⟩,
      fun D hD => (hd.2.1 D hD).comp hProd, hd.2.2.1.comp hProd,
      hd.2.2.2.1.comp hProd, hd.2.2.2.2.1.comp hProd,
      fun D hD => (hd.2.2.2.2.2.1 D hD).comp hProd, hd.2.2.2.2.2.2.comp hProd⟩
  · intro _hγ₁ σ hσ hFinite b hb
    obtain ⟨hπ, hNext, hEndpoint⟩ := hEnd hγ₁ σ hσ hFinite b hb
    have hπFinite : ∀ᵐ x ∂P, restartEnd M W σ b x ≠ ⊤ := hFinite.mono fun _ hx =>
      WithTop.add_ne_top.mpr ⟨hx, WithTop.coe_ne_top⟩
    filter_upwards [hEndpoint, hRemainder σ hσ hFinite b hb, hRemainder _ hπ hπFinite _ hNext]
      with x hEndpoint hFirst hSecond
    let p := adjacentSlabs W σ b M x
    have hPrep₁ := hData p.first.1
    have hPrep₂ := hData p.second.1
    have hz : p.second.1.val.1 = (M.path p.first).state (M.duration p.first) := hEndpoint.1
    dsimp only at hFirst hSecond
    rw [hPlan] at hFirst hSecond
    obtain ⟨hτ, hτCap, _, _, hClosed₁, hRemAt⟩ := hFirst
    obtain ⟨ht, htCap, _, _, hClosed₂, _⟩ := hSecond
    have hs₁ := hClosed₁.2.2.2.2.2.2.2 _ ⟨NNReal.coe_pos.mpr hτ, le_rfl⟩
    have hs₂ := hClosed₂.2.2.2.2.2.2.2 _ ⟨NNReal.coe_pos.mpr ht, le_rfl⟩
    have hB := hBasic δ hδ.1 (b₁ := p.first.1) (b₂ := p.second.1) hτ hτCap
      hPrep₁.1.1 hPrep₂.1.1 hPrep₁.2.1 hPrep₂.2.1 (hz ▸ hs₁.1) (hz ▸ hs₁.2.1) hz
      (hRemAt _ le_rfl hβRoom)
    have hRemSplit (β : ℝ) (hβ : 2 * deltaLossOf ϰ ≤ β) (hβ' : β < 1 - lambdaOf ϰ) :
        RemainderAtSplit S ϰ ε δ γ₀ (Krem β) (M.duration p.first) β p.second.1.val.1
          ((M.path p.first).U (M.duration p.first)) ((M.path p.first).Z (M.duration p.first)) := by
      rw [hz]
      exact hRemAt β hβ hβ' _ ⟨NNReal.coe_pos.mpr hτ, le_rfl⟩
    have hStep := hEnergy δ hδ p.second.1.property hτ ht htCap hPrep₂.1.1 hPrep₂.2.1
      hPrep₂.2.2 hs₂.1 hs₂.2.1 hB hRemSplit
    dsimp only
    rw [hPlan]
    exact ⟨hPrep₁.2.1, hPrep₂.2.1, packetBasicBounds_mono_internal (le_max_left ..) hB,
      packetStepEnergyBounds_mono_internal (M.duration p.second).coe_nonneg (le_max_right ..) hStep⟩

end YangMillsGlobal
