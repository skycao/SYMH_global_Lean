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

/-- Internal (#100; packet vocabulary). Admissible split and its positive integer index. -/
@[expose] def RestartState (S : YMHSetting n 𝔤 V) (ϰ a ε δ γ₀ : ℝ) :=
  {b : Split 𝔤 V × ℕ // IsLAdmissible S ϰ a ε δ γ₀ b.2 b.1}

/-- Internal (#100; packet vocabulary). The measurable space induced by the index and split
evaluations. -/
instance (S : YMHSetting n 𝔤 V) (ϰ a ε δ γ₀ : ℝ) :
    MeasurableSpace (RestartState S ϰ a ε δ γ₀) :=
  letI : MeasurableSpace Conn := borel Conn
  letI : MeasurableSpace V := borel V
  MeasurableSpace.comap
    (fun b : RestartState S ϰ a ε δ γ₀ =>
      (b.val.2, b.val.1.Aplus, b.val.1.Hplus,
        (fun φ : testFunctions => b.val.1.Aminus φ),
        (fun φ : testFunctions => b.val.1.Hminus φ))) inferInstance

/-- Internal (#100; packet vocabulary). The cap attached to an admissible indexed split. -/
@[expose] noncomputable def stateCap (S : YMHSetting n 𝔤 V) (ϰ a ε δ γ₀ : ℝ)
    (b : RestartState S ϰ a ε δ γ₀) : ℝ≥0 :=
  capOf S ε δ (rOf ϰ) γ₀ b.val.1.Aplus b.val.1.Hplus b.val.2

/-- Internal (#100; packet vocabulary). The pointwise cap geometry of the preparation named in the
lifetime definition. -/
@[expose] def IsCapPreparation (S : YMHSetting n 𝔤 V) (C₀ ϰ : ℝ) (cap : ℝ≥0)
    (z : Split 𝔤 V) (d : Prepared S) (Bext : ℝ → Torus2 → Conn) : Prop :=
  IsPrepared S ϰ cap z d ∧ EqOn Bext d.B (Ioc 0 (cap : ℝ)) ∧
  IsInitialClassFlow S (kappaOf ϰ) (2 * (cap : ℝ)) d.A₀ Bext ∧
  lossFactor S C₀ ϰ cap d.B ≤ ENNReal.ofReal ((cap : ℝ) ^ (-deltaLossOf ϰ))

/-- Internal (#100; packet vocabulary). Evaluation measurability for a family of preparation data.
-/
@[expose] def MeasurablePreparation {X : Type*} [MeasurableSpace X]
    (S : YMHSetting n 𝔤 V) (d : X → Prepared S) (Bext : X → ℝ → Torus2 → Conn) : Prop :=
  (∀ φ, Measurable[_, borel Conn] (fun x => (d x).A₀ φ) ∧
    Measurable[_, borel V] (fun x => (d x).H₀ φ)) ∧
  (∀ D : Prepared S → ℝ → Torus2 → Conn,
    D = Prepared.Bplus ∨ D = Prepared.B ∨ D = Prepared.C →
    Measurable[_, borel Conn] (fun y : X × ℝ × Torus2 => D (d y.1) y.2.1 y.2.2)) ∧
  Measurable[_, borel V] (fun y : X × ℝ × Torus2 => (d y.1).H y.2.1 y.2.2) ∧
  Measurable[_, borel Conn] (fun y : X × ℝ × Torus2 => Bext y.1 y.2.1 y.2.2) ∧
  Measurable[_, borel _] (fun y : X × ℝ × Torus2 =>
    gaugeMatrix S ((d y.1).g y.2.1) y.2.2) ∧
  (∀ D : Prepared S → Kernel Conn, D = Prepared.q ∨ D = Prepared.p' →
    Measurable[_, borel _] (fun y : X × ℝ × Torus2 × ℝ × Torus2 =>
      D (d y.1) y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2)) ∧
  Measurable[_, borel _] (fun y : X × ℝ × Torus2 × ℝ × Torus2 =>
    (d y.1).p y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2)

/-- Internal (#100; packet vocabulary). A single preparation and causal response can be used at
successive stops. -/
structure RestartMaps (S : YMHSetting n 𝔤 V) (ϰ a ε δ γ₀ : ℝ) where
  plan : RestartState S ϰ a ε δ γ₀ → Prepared S
  continuation : RestartState S ϰ a ε δ γ₀ → ℝ → Torus2 → Conn
  duration : RestartState S ϰ a ε δ γ₀ × TestedWienerPath Noise → ℝ≥0
  path : RestartState S ϰ a ε δ γ₀ × TestedWienerPath Noise → StepPath S
  next : RestartState S ϰ a ε δ γ₀ × TestedWienerPath Noise → RestartState S ϰ a ε δ γ₀

/-- Internal (#100; packet vocabulary). The admissible indices that dominate the endpoint energy
bound. -/
@[expose] def endpointIndices (S : YMHSetting n 𝔤 V) (ϰ a ε δ γ₀ γ₁ : ℝ)
    (z : Split 𝔤 V) : Set ℕ :=
  {L | IsLAdmissible S ϰ a ε δ γ₀ L z ∧
    covEnergy S (rOf ϰ) γ₁ 3 z.Aplus z.Hplus ^ (1 / 10 : ℝ) ≤ (L : ℝ≥0∞)}

/-- Internal (#100; packet vocabulary). The state and tested shifted noise at a restart. -/
@[expose] noncomputable def restartInput {Ω : Type*} {S : YMHSetting n 𝔤 V}
    {ϰ a ε δ γ₀ : ℝ} (W : Ω → ℝ → TestDual Noise) (σ : Ω → WithTop ℝ≥0)
    (b : Ω → RestartState S ϰ a ε δ γ₀) (sample : Ω) :
    RestartState S ϰ a ε δ γ₀ × TestedWienerPath Noise :=
  (b sample, testedWienerPath (shiftNoise W σ) sample)

/-- Internal (#100; packet vocabulary). The physical endpoint of the chosen restart duration. -/
@[expose] noncomputable def restartEnd {Ω : Type*} {S : YMHSetting n 𝔤 V}
    {ϰ a ε δ γ₀ : ℝ} (M : RestartMaps S ϰ a ε δ γ₀)
    (W : Ω → ℝ → TestDual Noise) (σ : Ω → WithTop ℝ≥0)
    (b : Ω → RestartState S ϰ a ε δ γ₀) (sample : Ω) : WithTop ℝ≥0 :=
  σ sample + (M.duration (restartInput W σ b sample) : WithTop ℝ≥0)

/-- Internal (#100; packet vocabulary). The three homogeneous propagation rows in the energy
expansion. -/
structure TransferRows (𝔤 V : Type*) [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] where
  a : ℝ → Torus2 → OneFormVal 𝔤
  hplus : ℝ → Torus2 → V
  hminus : ℝ → Torus2 → V

/-- Internal (#100; packet vocabulary). The heat propagation equations for the three transfer rows.
-/
@[expose] def IsTransfer (S : YMHSetting n 𝔤 V) (κ T : ℝ)
    (Bplus : ℝ → Torus2 → Conn) (Hplus : TestDual V)
    (Aminus : TestDual Conn) (Hminus : TestDual V) (v : TransferRows 𝔤 V) : Prop :=
  IsCovHeatPropagationCurv S S.bracket κ T Bplus Aminus v.a ∧
  IsCovHeatPropagation (higgsAct S) κ T Bplus Hplus v.hplus ∧
  IsCovHeatPropagation (higgsAct S) κ T Bplus Hminus v.hminus

/-- Internal (#100; packet vocabulary). The four transfer terms in the ordinary energy expansion. -/
@[expose] noncomputable def iterationTerms (S : YMHSetting n 𝔤 V) (γ₁ K T : ℝ)
    (Bplus : ℝ → Torus2 → Conn) (Hplus : Torus2 → V) (v : TransferRows 𝔤 V) : ℝ :=
  let J := covariantCurl S (Bplus T) (v.a T)
  let F := fun x => curvature S (Bplus T) x 0 1
  (∫ x, ‖J x‖ ^ 2) + 2 * (∫ x, @inner ℝ 𝔤 _ (F x) (J x)) +
    2 * (∫ x, @inner ℝ 𝔤 _ (F x) (S.bracket (v.a T x 0) (v.a T x 1))) +
    K * (eLpNorm Hplus 4 volume).toReal ^ (γ₁ - 4) *
      |∫ x, ‖v.hplus T x‖ ^ 2 * @inner ℝ V _ (v.hplus T x) (v.hminus T x)|

/-- Internal (#100; packet vocabulary). The basic curvature, lifetime, and remainder bounds for
adjacent slabs. -/
@[expose] def OrdinaryBasicBounds (S : YMHSetting n 𝔤 V) (ϰ a ε δ γ₀ C : ℝ)
    (T τ : ℝ≥0) (L : ℕ) (d : Prepared S) (z : Split 𝔤 V)
    (U : TestDual Conn) (Z : TestDual V) : Prop :=
  let κ := kappaOf ϰ
  let r := rOf ϰ
  let H := min (timeScale1 S ε δ r γ₀ z.Aplus z.Hplus) (timeScale2 S ε z.Aplus)
  (∀ s ∈ Ioc (0 : ℝ) (T : ℝ),
      s ^ (1 + a) * ((⨆ x, twoFormNorm (curvature S (d.Bplus s) x)) +
        (⨆ x, twoFormNorm (curvature S (d.B s) x))) ≤ C) ∧
  (∀ s ∈ Icc (0 : ℝ) (T : ℝ), curvatureL2 S (d.Bplus s) ≤ C * H.toReal ^ (-1 - a)) ∧
  Real.sqrt (∫ s in (0 : ℝ)..(T : ℝ), ∫ x, ‖covDivCurvature S (d.Bplus s) x‖ ^ 2) ≤
    C * min (H.toReal ^ (-1 / 2 - deltaLossOf ϰ)) (curvatureL2 S z.Aplus) ∧
  ENNReal.ofReal (τ : ℝ) ≤ ENNReal.ofReal C *
    min (ENNReal.ofReal (min δ ε))
      (min ((ENNReal.ofReal (curvatureL2 S z.Aplus)) ^ (-1 / 2 : ℝ))
        ((⨆ x, ‖z.Hplus x‖ₑ) ^ (-(γ₀⁻¹ + r⁻¹ + deltaLossOf ϰ)⁻¹))) ∧
  (τ : ℝ) ≤ C * H.toReal ^ (1 / 10 : ℝ) ∧
  globalCovHolderNormCurv S S.bracket κ (-κ) ε δ r γ₀ z.Aplus U +
      globalCovHolderNormCurv S S.bracket κ (-κ) ε δ r γ₀ z.Aplus z.Aminus ≤
    ENNReal.ofReal (C * (L : ℝ) ^ a) ∧
  globalCovHolderNorm S (higgsAct S) κ (-κ) ε δ r γ₀ z.Aplus Z +
      globalCovHolderNorm S (higgsAct S) κ (-κ) ε δ r γ₀ z.Aplus z.Hminus ≤
    ENNReal.ofReal (C * (L : ℝ) ^ a) ∧
  globalCovHolderNormCurv S S.bracket κ 0 ε δ r γ₀ z.Aplus (z.Aminus - U) ≤
    ENNReal.ofReal (C * (τ : ℝ) ^ (100 * a)) ∧
  globalCovHolderNorm S (higgsAct S) κ 0 ε δ r γ₀ z.Aplus (z.Hminus - Z) ≤
    ENNReal.ofReal (C * (τ : ℝ) ^ (100 * a))

/-- Internal (#100; packet vocabulary). The deterministic split at the planned cap. -/
@[expose] noncomputable def plannedSplit (d : Prepared (n := n) (𝔤 := 𝔤) (V := V) S)
    (T : ℝ≥0) : Split 𝔤 V :=
  ⟨d.B T + d.C T, d.H T, 0, 0⟩

/-- Internal (#100; packet vocabulary). The three ordinary equalities defining the agreement event.
-/
@[expose] def agreement {Ω : Type*} (τ T θ θstar : Ω → ℝ≥0)
    (L Lstar : Ω → ℕ) : Set Ω :=
  {sample | τ sample = T sample ∧ L sample = Lstar sample ∧ θ sample = θstar sample}

/-- Internal (#100; packet vocabulary). C3 conclusion at one stopped state with the indicated
preparation. -/
@[expose] def LifetimeAtConclusion {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ} (χ ρ : ℝ → ℝ) (c : ℝ)
    (P : Measure Ω) {𝓕 : Filtration ℝ≥0 mΩ} (W : Ω → ℝ → TestDual Noise)
    (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime 𝓕 σ)
    (b : Ω → RestartState S ϰ a ε δ γ₀)
    (d : Ω → Prepared S) (Bext : Ω → ℝ → Torus2 → Conn) : Prop :=
  let T := stateCap S ϰ a ε δ γ₀ ∘ b
  let τ := fun x => ordinaryLifetime S ϰ (T x) χ ρ (d x) (Bext x) (shiftNoise W σ x)
  Measurable[hσ.measurableSpace] T ∧
  IsStoppingTime 𝓕 (fun x => σ x + (τ x : WithTop ℝ≥0)) ∧
  (∀ᵐ x ∂P, 0 < τ x ∧ τ x ≤ T x ∧
    certifiedAt S ϰ (T x) (τ x) χ ρ (d x) (Bext x) (shiftNoise W σ x)) ∧
  ∀ K : Ω → ℝ, Measurable[hσ.measurableSpace, borel ℝ] K →
    (∀ᵐ x ∂P, (T x : ℝ)⁻¹ ≤ K x) →
    condLExp hσ.measurableSpace P
        ({x | τ x < Real.toNNReal (K x)⁻¹}.indicator (1 : Ω → ℝ≥0∞)) ≤ᵐ[P]
      fun x => ENNReal.ofReal (c⁻¹ * Real.exp (-c * (K x) ^ lambda1Of ϰ))

/-- Internal (#100; packet vocabulary). Two adjacent applications used for the expansion and its
forecast. -/
structure AdjacentSlabs (S : YMHSetting n 𝔤 V) (ϰ a ε δ γ₀ : ℝ) where
  first : RestartState S ϰ a ε δ γ₀ × TestedWienerPath Noise
  second : RestartState S ϰ a ε δ γ₀ × TestedWienerPath Noise

/-- Internal (#100; packet vocabulary). The consecutive restart inputs from the chosen maps. -/
@[expose] noncomputable def adjacentSlabs {Ω : Type*} {S : YMHSetting n 𝔤 V}
    {ϰ a ε δ γ₀ : ℝ} (W : Ω → ℝ → TestDual Noise) (σ : Ω → WithTop ℝ≥0)
    (b : Ω → RestartState S ϰ a ε δ γ₀) (M : RestartMaps S ϰ a ε δ γ₀)
    (x : Ω) : AdjacentSlabs S ϰ a ε δ γ₀ :=
  ⟨restartInput W σ b x, restartInput W (restartEnd M W σ b)
    (fun y => M.next (restartInput W σ b y)) x⟩

/-- Internal (#100; packet vocabulary). The shifted cap hypotheses at the beginning of a
deterministic slab.

Warning (F-§11-slab-constant): the last clause, the weighted `L^∞_t L^4_x` bound
`≤ T^(-a)`, is not satisfiable in general for admissible states. It is off by
`vol(𝕋²)^(1/4) = √(2π)`. Use `PreparedSlabBoundsWeak` (`Global/OrdinaryPreparationSelection`)
until the author decision on that finding. -/
@[expose] def PreparedSlabBounds (S : YMHSetting n 𝔤 V) (C₀ ϰ a γ₀ T : ℝ)
    (z : Split 𝔤 V) (d : Prepared S) : Prop :=
  let κ := kappaOf ϰ
  let r := rOf ϰ
  let h₀ := fun x => S.ρ (d.g 0 x) (z.Hplus x)
  InitialClass S κ T d.A₀ d.H₀ ∧
  lossFactor S C₀ ϰ T d.B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) ∧
  IsHiggsDataSplit r d.H₀ h₀ d.Hrough ∧
  max (eLpNorm h₀ (ENNReal.ofReal r) volume)
      (covHolderNorm (higgsAct S) κ (-κ) T d.B d.Hrough) ≤ ENNReal.ofReal (T ^ (-γ₀⁻¹)) ∧
  gronwallPertLoss S C₀ T d.Bplus 100 ≤ ENNReal.ofReal (T ^ (-a)) ∧
  covariantHeatJetOrderTwoNormCurv S κ (-κ) T d.Bplus z.Aminus ≤
    ENNReal.ofReal (T ^ (-2 * a)) ∧
  ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * eLpNorm h₀ (ENNReal.ofReal r) volume ≤
    ENNReal.ofReal (T ^ ((γ₀ - 2) / 100)) ∧
  covHolderNorm (higgsAct S) κ (-κ) T d.B d.Hrough ≤ ENNReal.ofReal (T ^ (-2 * a)) ∧
  ∃ p, IsCovHeatPropagation (higgsAct S) κ T d.Bplus z.Hminus p ∧
    weightedDerivativeMixedNorm (higgsAct S) d.Bplus T ⊤ 4 (fun s => s ^ (κ / 2)) p 0 ≤
      ENNReal.ofReal (T ^ (-a))

/-- Internal (#100; packet vocabulary). The large Higgs and the actual and linear-noise transfer
rows of one expansion. -/
@[expose] def IsStepEnergyTransfer (S : YMHSetting n 𝔤 V) (ϰ t : ℝ)
    (d : Prepared S) (z : Split 𝔤 V) (U : TestDual Conn) (Z : TestDual V)
    (h : ℝ → Torus2 → V) (Hplus : TestDual V) (v vlin : TransferRows 𝔤 V) : Prop :=
  IsLargeHiggs S (rOf ϰ) t d.B d.C (fun x => S.ρ (d.g 0 x) (z.Hplus x)) h ∧
  IsRepresentedBy Hplus z.Hplus ∧
  IsTransfer S (kappaOf ϰ) t d.Bplus Hplus z.Aminus z.Hminus v ∧
  IsTransfer S (kappaOf ϰ) t d.Bplus Hplus U Z vlin

/-- Internal (#100; packet vocabulary). C6 energy rows for every choice of transfer satisfying the
defining equations. -/
@[expose] def StepEnergyBounds (S : YMHSetting n 𝔤 V) (ϰ γ₁ c₄ cᵣ Kmid C t : ℝ)
    (d : Prepared S) (z zd : Split 𝔤 V) (U : TestDual Conn) (Z : TestDual V) : Prop :=
  4 < γ₁ →
  let E := fun u : Split 𝔤 V => covEnergy S (rOf ϰ) γ₁ 3 u.Aplus u.Hplus
  E z < ⊤ ∧ E zd < ⊤ ∧
  (∃ h Hplus v vlin, IsStepEnergyTransfer S ϰ t d z U Z h Hplus v vlin) ∧
  ∀ h Hplus v vlin, IsStepEnergyTransfer S ϰ t d z U Z h Hplus v vlin →
    let D := deterministicDecrease S (rOf ϰ) γ₁ c₄ cᵣ t d.Bplus (d.B + d.C) z.Hplus h
    let b := C * t ^ (-1 + kappaOf ϰ)
    let obj := iterationTerms S γ₁ Kmid t d.Bplus z.Hplus
    (E zd).toReal ≤ (E z).toReal - D / 2 + b + obj v ∧
    |obj v - obj vlin| ≤ D / 4 + b ∧
    (E zd).toReal ≤ (E z).toReal - D / 4 + 2 * b + obj vlin

/-- Internal (#100; packet vocabulary). Signed conditional integral with finite conditional positive
and negative parts. -/
@[expose] def SignedConditionalBound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (m : MeasurableSpace Ω) (Y B : Ω → ℝ) : Prop :=
  let A := condLExp m P (fun x => ENNReal.ofReal (Y x))
  let N := condLExp m P (fun x => ENNReal.ofReal (-Y x))
  (∀ᵐ x ∂P, A x < ⊤ ∧ N x < ⊤ ∧ (A x).toReal - (N x).toReal ≤ B x) ∧
  (Integrable Y P → ∀ᵐ x ∂P, MeasureTheory.condExp m P Y x ≤ B x)

/-- Internal (#100; packet vocabulary). Measurability and strict causal dependence needed by the
chain interface. -/
@[expose] def RestartMaps.IsCausal {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}
    (M : RestartMaps S ϰ a ε δ γ₀) : Prop :=
  Measurable M.duration ∧ Measurable M.next ∧
  ∀ b x x' (r : ℝ≥0), (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ r → x i = x' i) →
    M.duration (b, x) < r → M.duration (b, x') < r ∧ M.next (b, x') = M.next (b, x)

/-- Internal (#100; packet vocabulary). Test-coordinate joint measurability and prefix dependence
for the full closed path. -/
@[expose] def RestartMaps.IsPathMeasurable {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}
    (M : RestartMaps S ϰ a ε δ γ₀) : Prop :=
  (∀ φ (D : StepPath S → ℝ → TestDual Conn), D = StepPath.A ∨ D = StepPath.U ∨
    D = (fun u t => (u.state t).Aminus) →
    Measurable[_, borel Conn]
      (fun y : ℝ≥0 × (RestartState S ϰ a ε δ γ₀ × TestedWienerPath Noise) =>
        D (M.path y.2) y.1 φ)) ∧
  (∀ φ (D : StepPath S → ℝ → TestDual V), D = StepPath.H ∨ D = StepPath.Z ∨
    D = (fun u t => (u.state t).Hminus) →
    Measurable[_, borel V]
      (fun y : ℝ≥0 × (RestartState S ϰ a ε δ γ₀ × TestedWienerPath Noise) =>
        D (M.path y.2) y.1 φ)) ∧
  ∀ b x x' (t : ℝ≥0), (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ t → x i = x' i) →
    let u := M.path (b, x)
    let v := M.path (b, x')
    u.A t = v.A t ∧ u.H t = v.H t ∧ u.U t = v.U t ∧ u.Z t = v.Z t ∧
      u.state t = v.state t

/-- Internal (#100; packet vocabulary). The next-state identification for the ordinary restart. -/
@[expose] def RestartEndpointAt {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ} (γ₁ : ℝ)
    (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Noise)
    (M : RestartMaps S ϰ a ε δ γ₀) : Prop :=
  4 < γ₁ →
  ∀ (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime 𝓕 σ),
    (∀ᵐ x ∂P, σ x ≠ ⊤) →
    ∀ b : Ω → RestartState S ϰ a ε δ γ₀, Measurable[hσ.measurableSpace] b →
    ∃ hπ : IsStoppingTime 𝓕 (restartEnd M W σ b),
      Measurable[hπ.measurableSpace] (fun x => M.next (restartInput W σ b x)) ∧
      (∀ᵐ x ∂P,
        let i := restartInput W σ b x
        (M.next i).val.1 = (M.path i).state (M.duration i) ∧
          IsLeast (endpointIndices S ϰ a ε δ γ₀ γ₁ (M.next i).val.1) (M.next i).val.2)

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
