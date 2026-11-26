module

public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Frozen.Initial.CovariantHeatJetOrderTwoNormCurv
public import YangMillsGlobal.Frozen.Section5.CovariantCurl
public import YangMillsGlobal.Frozen.Section5.DeterministicDecrease
public import YangMillsGlobal.Frozen.Section5.IsLargeHiggs
public import YangMillsGlobal.Frozen.Section5.RoughAdmissibleWitness
public import YangMillsGlobal.Frozen.Section5.RoughSameGaugeHeatBounds
public import YangMillsGlobal.Frozen.SYMHEps.CovCodiff
public import YangMillsGlobal.Global.OrdinaryForecast
public import YangMillsGlobal.Global.OrdinaryRemainder
public import YangMillsGlobal.Global.OrdinaryRestart
public import YangMillsGlobal.Frozen.Section11.AdjacentSlabs
public import YangMillsGlobal.Frozen.Section11.AdjacentSlabsOf
public import YangMillsGlobal.Frozen.Section11.Agreement
public import YangMillsGlobal.Frozen.Section11.EndpointIndices
public import YangMillsGlobal.Frozen.Section11.IsCapPreparation
public import YangMillsGlobal.Frozen.Section11.IsStepEnergyTransfer
public import YangMillsGlobal.Frozen.Section11.IsTransfer
public import YangMillsGlobal.Frozen.Section11.IterationTerms
public import YangMillsGlobal.Frozen.Section11.LifetimeAtConclusion
public import YangMillsGlobal.Frozen.Section11.MeasurablePreparation
public import YangMillsGlobal.Frozen.Section11.OrdinaryBasicBounds
public import YangMillsGlobal.Frozen.Section11.PlannedSplit
public import YangMillsGlobal.Frozen.Section11.RestartEnd
public import YangMillsGlobal.Frozen.Section11.RestartInput
public import YangMillsGlobal.Frozen.Section11.RestartMaps
public import YangMillsGlobal.Frozen.Section11.RestartMapsIsCausal
public import YangMillsGlobal.Frozen.Section11.RestartMapsIsPathMeasurable
public import YangMillsGlobal.Frozen.Section11.RestartState
public import YangMillsGlobal.Frozen.Section11.SignedConditionalBound
public import YangMillsGlobal.Frozen.Section11.StateCap
public import YangMillsGlobal.Frozen.Section11.StepEnergyBounds
public import YangMillsGlobal.Frozen.Section11.TransferRows

/-! # Internal vocabulary for the ordinary stopping-time packet -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology Matrix.Norms.Elementwise

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

universe uLaw

/-- Internal (#100; packet vocabulary). A common measurable event for every frozen input and fresh
Wiener law. -/
@[expose] def WienerFull {X : Type*} (E : Set (X × TestedWienerPath Noise)) : Prop :=
  ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Noise),
    IsCylindricalWiener 𝓕 P W → ∀ b, ∀ᵐ x ∂P, (b, testedWienerPath W x) ∈ E

/-- Internal (#100; packet vocabulary). Distribution-valued noise with continuous time evaluations
at each test function. -/
@[expose] def RegularNoisePath (w : ℝ → TestDual Noise) : Prop :=
  (∀ s : ℝ≥0, IsDistribution (w (s : ℝ))) ∧
  ∀ φ : testFunctions, Continuous (fun s : ℝ≥0 => w (s : ℝ) φ)

/-- Internal (#100; packet vocabulary). Keep the rough comparison witness produced in H7 for the
same preparation. -/
@[expose] def HasIterationWitness (S : YMHSetting n 𝔤 V) (C₀ ϰ a Krough T : ℝ)
    (z : Split 𝔤 V) (d : Prepared S) : Prop :=
  ∃ U L, RoughAdmissibleWitness S (kappaOf ϰ) C₀ T (T ^ (-2 * a)) Krough
      d.Bplus z.Aminus d.B U L d.g (d.g 0) ∧
    RoughSameGaugeHeatBounds S (kappaOf ϰ) C₀ T (T ^ (-2 * a)) Krough
      d.Bplus d.B d.g (d.g 0)

/-- Internal (#100; packet vocabulary). The forecast majorant is shared by the ordinary and shorter
forcing windows. -/
@[expose] def ForecastRowsBound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y M : Ω → ℝ) (B : ℝ) : Prop :=
  Integrable Y P ∧ Integrable M P ∧
    (∀ᵐ x ∂P, Y x ≤ M x ∧ 0 ≤ M x) ∧ (∫ x, M x ∂P) ≤ B

/-- Internal (#100; packet vocabulary). The nonnegative majorant of the four forecast terms. -/
@[expose] noncomputable def forecastMajorant (S : YMHSetting n 𝔤 V) (γ₁ K t : ℝ)
    (Bplus : ℝ → Torus2 → Conn) (Hplus : Torus2 → V) (v : TransferRows 𝔤 V) : ℝ :=
  let J := covariantCurl S (Bplus t) (v.a t)
  let F := fun x => curvature S (Bplus t) x 0 1
  2 * (∫ x, ‖J x‖ ^ 2) + |2 * (∫ x, @inner ℝ 𝔤 _ (F x) (J x))| +
    (∫ x, ‖covCodiff S.bracket (Bplus t) (v.a t) x‖ ^ 2) +
    K * (eLpNorm Hplus 4 volume).toReal ^ (γ₁ - 4) *
      |∫ x, ‖v.hplus t x‖ ^ 2 * @inner ℝ V _ (v.hplus t x) (v.hminus t x)|

/-- Internal (#100; packet vocabulary). The two remainder estimates evaluated at an incoming split
and its linear fields. -/
@[expose] def RemainderAtSplit (S : YMHSetting n 𝔤 V) (ϰ ε δ γ₀ K τ β : ℝ)
    (z : Split 𝔤 V) (U : TestDual Conn) (Z : TestDual V) : Prop :=
  let α := β - 2 * deltaLossOf ϰ
  let κ := kappaOf ϰ
  let r := rOf ϰ
  let Tplus := (min (timeScale1 S ε δ r γ₀ z.Aplus 0) (timeScale2 S ε z.Aplus)).toReal
  globalCovHolderNormCurv S S.bracket κ α ε δ r γ₀ z.Aplus (z.Aminus - U) ≤
    ENNReal.ofReal (K * τ ^ ((1 - lambdaOf ϰ) / 2 - γ₀⁻¹ - lambda2Of ϰ) *
      (τ ^ (-β / 2) + Tplus ^ (-β / 2))) ∧
  globalCovHolderNorm S (higgsAct S) κ α ε δ r γ₀ z.Aplus (z.Hminus - Z) ≤
    ENNReal.ofReal (K * τ ^ ((1 - lambdaOf ϰ - β) / 2 - γ₀⁻¹ - lambda2Of ϰ))

end YangMillsGlobal
