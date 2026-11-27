module

public import YangMillsGlobal.Frozen.Section11.RestartEndpointAt
public import YangMillsGlobal.Frozen.Section11.OrdinaryStepEstimatesAtCandidate
public import YangMillsGlobal.Frozen.Section11.RemainderAtCandidate
public import YangMillsGlobal.Deterministic.IterationParameters
public import YangMillsGlobal.Global.ModifiedLinearWindows
public import YangMillsGlobal.Global.OrdinaryPacketVocabulary
public import YangMillsGlobal.Heat.RoughPropagation
public import YangMillsGlobal.Noise.PartialHistory
public import YangMillsGlobal.Prelim.StoppingTimeMoments

import YangMillsGlobal.Global.OrdinaryRestartMeasurability
import YangMillsGlobal.SmoothData.TimeScaleEstimates
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Shared construction interface for the modified iteration (§11.3) -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal.Modified

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : Type*} [mΩ : MeasurableSpace Ω]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "AField" => (Torus2 → Conn)
local notation "HField" => (Torus2 → V)
local notation "State" => RestartState

/-- Internal (#98; L14227–14238). The ordinary tested-path input at a modified restart. -/
abbrev Input (S : YMHSetting n 𝔤 V) (ϰ a ε δ γ₀ : ℝ) :=
  RestartState S ϰ a ε δ γ₀ × TestedWienerPath Noise

/-- Internal (#98; L14124–14150, L14521–14533, L14908–14935).
One set of coefficients for the ordinary and modified rows. -/
structure Coefficients where
  γ₁ : ℝ
  c₄ : ℝ
  cᵣ : ℝ
  Kmid : ℝ
  Cchange : ℝ

/-- Internal (#98; L14139–14145). The predictable connection window offset. -/
@[expose] noncomputable def halfDelay (ε δ Cchange Dec : ℝ) (T : ℝ≥0) : ℝ≥0 :=
  if Dec ≤ (16 * Cchange + 1) * (T : ℝ)⁻¹ ∧ (T : ℝ) < min δ ε then T / 2 else 0

/-- Internal (#98; L14134–14234). One ordinary preparation and response, with the modified
endpoint selector and the planned linear fields through the full cap. `transfer` uses the first
connection window even when the actual lifetime will shorten. -/
structure ModifiedData (S : YMHSetting n 𝔤 V) (ϰ a ε δ γ₀ : ℝ) where
  base : RestartMaps S ϰ a ε δ γ₀
  large : State S ϰ a ε δ γ₀ → ℝ → HField
  fullA : Input S ϰ a ε δ γ₀ → ℝ → TestDual Conn
  fullH : Input S ϰ a ε δ γ₀ → ℝ → TestDual V
  afterHalf : Input S ϰ a ε δ γ₀ → ℝ → TestDual Conn
  transfer : Input S ϰ a ε δ γ₀ → C(Torus2, Conn)
  next : Input S ϰ a ε δ γ₀ → State S ϰ a ε δ γ₀

variable {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}

/-- Internal (#98; L14141, L14908–14916). The same deterministic decrease evaluated at either
elapsed time, using the same full-slab large-Higgs selection. -/
@[expose] noncomputable def decrease (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients)
    (b : State S ϰ a ε δ γ₀) (s : ℝ) : ℝ :=
  let d := D.base.plan b
  deterministicDecrease S (rOf ϰ) k.γ₁ k.c₄ k.cᵣ s d.Bplus (d.B + d.C)
    b.val.1.Hplus (D.large b)

/-- Internal (#98; L14139–14145). The planned half delay of the selected incoming state. -/
@[expose] noncomputable def plannedHalf (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients)
    (b : State S ϰ a ε δ γ₀) : ℝ≥0 :=
  let T := stateCap S ϰ a ε δ γ₀ b
  halfDelay ε δ k.Cchange (decrease D k b T) T

/-- Internal (#98; L14209–14218, L15106–15112). Connection field in window time, with the
zero-offset window definitionally using the whole connection field. -/
@[expose] noncomputable def windowConn (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients)
    (i : Input S ϰ a ε δ γ₀) : ℝ → TestDual Conn :=
  if plannedHalf D k i.1 = 0 then D.fullA i else D.afterHalf i

/-- Internal (#98; L14209–14222). Planned whole-window limits, translated connection window,
and first-half transfer along the time-dependent rough YM flow. -/
@[expose] def WindowData (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients)
    (χ ρ : ℝ → ℝ) (i : Input S ϰ a ε δ γ₀) (w : ℝ → TestDual Noise) : Prop :=
  ModWindowData S ϰ (stateCap S ϰ a ε δ γ₀ i.1) (plannedHalf D k i.1) χ ρ (D.base.plan i.1) w
    (D.fullA i) (D.fullH i) (windowConn D k i) (D.transfer i)

/-- Internal (#98; L14148–14157). Move the transfer between the two connection summands on an
active completion, preserving the total field and the two Higgs summands. -/
@[expose] noncomputable def modifiedSplitAt (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients)
    (i : Input S ϰ a ε δ γ₀) (s : ℝ≥0) : Split 𝔤 V :=
  let T := stateCap S ϰ a ε δ γ₀ i.1
  let z := (D.base.path i).state s
  let v := D.transfer i
  if plannedHalf D k i.1 ≠ 0 ∧ s = T ∧ D.base.duration i = T then
    { z with Aplus := z.Aplus + v, Aminus := z.Aminus - torusContinuousTestDual v }
  else z

/-- Internal (#98; L14242–14248). The actual connection input for the next transfer. -/
@[expose] noncomputable def endpointLinear (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients)
    (i : Input S ϰ a ε δ γ₀) : TestDual Conn :=
  let T := stateCap S ϰ a ε δ γ₀ i.1
  let h := plannedHalf D k i.1
  let τ := D.base.duration i
  if h ≠ 0 ∧ τ = T then windowConn D k i ((T : ℝ) - h) else (D.base.path i).U τ

/-- Internal (#98; L14169–14258, L14601–14641, L15104–15128). Actual chain and selections.
The state and time at index `m` are at `t_m`. Endpoint and first-group rows carry the index of
the time they arrive at. -/
structure ModifiedRun (S : YMHSetting n 𝔤 V) (ϰ a ε δ γ₀ : ℝ)
    (𝓕 : Filtration ℝ≥0 mΩ) where
  clock : ℕ → Ω → WithTop ℝ≥0
  state : ℕ → Ω → State S ϰ a ε δ γ₀
  stop : ∀ m, IsStoppingTime 𝓕 (clock m)
  mono : Monotone clock
  forecastFlow : ℕ → Ω → ℝ → AField
  firstTerms : ℕ → Ω → ℝ
  forecastRows : ℕ → Ω → TransferRows 𝔤 V

namespace ModifiedRun

variable {𝓕 : Filtration ℝ≥0 mΩ} (R : ModifiedRun S ϰ a ε δ γ₀ 𝓕)
  (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients)

/-- Internal (#98; L14172–14175, L14227–14240). The physical stopping clock `t_m`. -/
@[expose] protected def t : ℕ → Ω → WithTop ℝ≥0 := R.clock

/-- Internal (#98; L14169–14258, L15298–15344). Discrete filtration `G_m = F_{t_m}`. -/
@[expose] protected def G : Filtration ℕ mΩ where
  seq m := (R.stop m).measurableSpace
  mono' _ _ h := (R.stop _).measurableSpace_mono (R.stop _) (R.mono h)
  le' m := (R.stop m).measurableSpace_le

/-- Internal (#98; L14224–14240). Slab input at `t_m`, for the slab ending at `t_{m+1}`. -/
@[expose] protected noncomputable def runInput (W : Ω → ℝ → TestDual Noise) (m : ℕ) :
    Ω → Input S ϰ a ε δ γ₀ :=
  restartInput W (R.t m) (R.state m)

/-- Internal (#98; L14232–14240). Actual duration `τ_j` in nonnegative reals. -/
@[expose] protected noncomputable def τNN (W : Ω → ℝ → TestDual Noise) : ℕ → Ω → ℝ≥0
  | 0 => fun _ => 0
  | m+1 => D.base.duration ∘ R.runInput W m

/-- Internal (#98; L14232–14240, L15298–15344). Real duration `τ_j`. -/
@[expose] protected noncomputable def τ (W : Ω → ℝ → TestDual Noise) (j : ℕ) (x : Ω) : ℝ :=
  R.τNN D W j x

/-- Internal (#98; L14192–14201). One-star duration `τ*_j` in nonnegative reals. -/
@[expose] protected noncomputable def TNN : ℕ → Ω → ℝ≥0
  | 0 => fun _ => 0
  | m+1 => stateCap S ϰ a ε δ γ₀ ∘ R.state m

/-- Internal (#98; L14192–14201). Real one-star duration `τ*_j`. -/
@[expose] protected noncomputable def T (j : ℕ) (x : Ω) : ℝ := R.TNN j x

/-- Internal (#98; L14227–14233). The actual intermediate stopping clock at `t_{m+1/2}`. -/
@[expose] protected noncomputable def midpoint (W : Ω → ℝ → TestDual Noise) (m : ℕ)
    (x : Ω) : WithTop ℝ≥0 :=
  R.t m x + (min (plannedHalf D k (R.state m x)) (R.τNN D W (m+1) x) : ℝ≥0)

/-- Internal (#98; L14201, L14610–14613). The planned midpoint based at `t_m`. -/
@[expose] protected noncomputable def plannedMidpoint (m : ℕ) (x : Ω) : WithTop ℝ≥0 :=
  R.t m x + (plannedHalf D k (R.state m x) : WithTop ℝ≥0)

/-- Internal (#98; L14194, L14623). Planned endpoint `t*_j`. -/
@[expose] protected noncomputable def plannedEnd : ℕ → Ω → WithTop ℝ≥0
  | 0 => fun _ => 0
  | m+1 => fun x => R.t m x + (R.TNN (m+1) x : WithTop ℝ≥0)

/-- Internal (#98; L14174, L15298–15344). Real projection of the physical clock. -/
@[expose] protected noncomputable def tReal (m : ℕ) (x : Ω) : ℝ := ((R.t m x).untopD 0 : ℝ≥0)

/-- Internal (#98; L14602–14609). Unrestricted planned connection at `t*_j`. -/
@[expose] protected noncomputable def plannedPlus (W : Ω → ℝ → TestDual Noise) : ℕ → Ω → AField
  | 0 => fun x => (R.state 0 x).val.1.Aplus
  | m+1 => fun x =>
    let d := D.base.plan (R.state m x)
    let T := R.T (m+1) x
    d.B T + d.C T + ⇑(D.transfer (R.runInput W m x))

/-- Internal (#98; L14614–14626). Unrestricted planned Higgs field at `t*_j`. -/
@[expose] protected noncomputable def plannedHiggs : ℕ → Ω → HField
  | 0 => fun x => (R.state 0 x).val.1.Hplus
  | m+1 => fun x => (D.base.plan (R.state m x)).H (R.T (m+1) x)

/-- Internal (#98; L14614–14617). The forecast integer `L*_j`. -/
@[expose] protected noncomputable def forecastLevel (W : Ω → ℝ → TestDual Noise) (j : ℕ)
    (x : Ω) : ℕ :=
  forecastIndex S ϰ k.γ₁ (R.plannedPlus D W j x) (R.plannedHiggs D j x)

/-- Internal (#98; L14618–14623). Two-star duration `τ**_{j+1}` in nonnegative reals. -/
@[expose] protected noncomputable def T₂NN (W : Ω → ℝ → TestDual Noise) (j : ℕ) (x : Ω) : ℝ≥0 :=
  forecastCap S ϰ ε δ γ₀ k.γ₁ (R.plannedPlus D W j x) (R.plannedHiggs D j x)

/-- Internal (#98; L14618–14623). Real two-star duration `τ**_{j+1}`. -/
@[expose] protected noncomputable def T₂ (W : Ω → ℝ → TestDual Noise) (j : ℕ) (x : Ω) : ℝ :=
  R.T₂NN D k W j x

/-- Internal (#98; L14250–14255, L14886–14950). Actual energy in extended reals. -/
@[expose] protected noncomputable def XENN (m : ℕ) (x : Ω) : ℝ≥0∞ :=
  let z := (R.state m x).val.1
  covEnergy S (rOf ϰ) k.γ₁ 3 z.Aplus z.Hplus

/-- Internal (#98; L14886–14950). Actual real energy at `t_m`. -/
@[expose] protected noncomputable def X (m : ℕ) (x : Ω) : ℝ := (R.XENN k m x).toReal

/-- Internal (#98; L14614–14617, L14708–14739). Planned energy in extended reals. -/
@[expose] protected noncomputable def XstarENN (W : Ω → ℝ → TestDual Noise) (j : ℕ)
    (x : Ω) : ℝ≥0∞ :=
  covEnergy S (rOf ϰ) k.γ₁ 3 (R.plannedPlus D W j x) (R.plannedHiggs D j x)

/-- Internal (#98; L14614–14617, L14708–14739). Real planned terminal energy at `t*_j`. -/
@[expose] protected noncomputable def Xstar (W : Ω → ℝ → TestDual Noise) (j : ℕ) (x : Ω) : ℝ :=
  (R.XstarENN D k W j x).toReal

/-- Internal (#98; L14250–14255, L14909–14916). Real view of the natural level at `t_m`. -/
@[expose] protected def L (m : ℕ) (x : Ω) : ℝ := (R.state m x).val.2

/-- Internal (#98; L14141–14145, L14911). The trigger is active on the slab ending at `t_j`. -/
@[expose] protected def active : ℕ → Set Ω
  | 0 => ∅
  | m+1 => {x | plannedHalf D k (R.state m x) ≠ 0}

/-- Internal (#98; L14148–14157, L14636). The slab ending at `t_j` completes. -/
@[expose] protected noncomputable def whole (W : Ω → ℝ → TestDual Noise) (j : ℕ) : Set Ω :=
  {x | R.τNN D W j x = R.TNN j x}

/-- Internal (#98; L14647–14652). The actual index exceeds the planned index at `j`. -/
@[expose] protected noncomputable def excess (W : Ω → ℝ → TestDual Noise) (j : ℕ) : Set Ω :=
  {x | R.forecastLevel D k W j x < (R.state j x).val.2}

/-- Internal (#98; L14636–14638). The agreement event `E_j`, tested only for `j ≥ 1`. -/
@[expose] protected noncomputable def agree (W : Ω → ℝ → TestDual Noise) (j : ℕ) : Set Ω :=
  R.whole D W j ∩ {x | (R.state j x).val.2 = R.forecastLevel D k W j x} ∩
    {x | R.τNN D W (j+1) x = R.T₂NN D k W j x}

/-- Internal (#98; L14913–14914, L14956–14968). Decrease using the actual duration `τ_j`. -/
@[expose] protected noncomputable def decActual (W : Ω → ℝ → TestDual Noise) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | m+1 => fun x => decrease D k (R.state m x) (R.τ D W (m+1) x)

/-- Internal (#98; L14909, L14956–14968). Decrease using the one-star duration `τ*_j`. -/
@[expose] protected noncomputable def decPlanned : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | m+1 => fun x => decrease D k (R.state m x) (R.T (m+1) x)

/-- Internal (#98; L14489–14510, L15079–15084). Actual first-group real observable
`Ĩ⁽¹⁾_j` for `j ≥ 2`. -/
@[expose] protected def first (j : ℕ) : Ω → ℝ := R.firstTerms j

/-- Internal (#98; L15113–15128). Unrestricted `Ĩ⁽¹⁾,*_j` for `j ≥ 2`, obtained on the
two-star carrier with the previous endpoint's delayed connection and whole Higgs windows. -/
@[expose] protected noncomputable def firstForecast (W : Ω → ℝ → TestDual Noise) : ℕ → Ω → ℝ
  | 0 | 1 => fun _ => 0
  | m+2 => fun x => iterationTerms S k.γ₁ k.Kmid (R.T₂ D k W (m+1) x)
    (R.forecastFlow (m+1) x) (R.plannedHiggs D (m+1) x) (R.forecastRows (m+2) x)

open Classical in
/-- Internal (#98; L14541–14552). The three signed transfer terms `Ĩ⁽²⁾_j`, evaluated on
the planned slab, with zero on the inactive branch. -/
@[expose] protected noncomputable def second (W : Ω → ℝ → TestDual Noise) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | m+1 => fun x =>
    let d := D.base.plan (R.state m x)
    let T := R.T (m+1) x
    let A := d.B T + d.C T
    let v := D.transfer (R.runInput W m x)
    let J := covariantCurl S A v
    let F := fun y => curvature S A y 0 1
    if x ∈ R.active D k (m+1) then
      2 * (∫ y, inner ℝ (F y) (S.bracket (v y 0) (v y 1))) +
      2 * (∫ y, inner ℝ (F y) (J y)) + (∫ y, ‖J y‖ ^ 2)
    else 0

/-- Internal (#98; L14610–14613). The partial history `H_j` uses `F_{t_{j-1}}` joined
with the connection path through the planned midpoint. -/
@[expose, instance_reducible] protected noncomputable def H (W : Ω → ℝ → TestDual Noise) :
    ℕ → MeasurableSpace Ω
  | 0 => R.G 0
  | m+1 => connectionPartialHistory (R.stop m) W (plannedHalf D k ∘ R.state m)

/-- Internal (#98; L15300–15318). Source crossing index, in the exact increment convention
of #87. -/
@[expose] protected noncomputable def crossing (W : Ω → ℝ → TestDual Noise) (s : ℝ) (x : Ω) : ℕ :=
  crossingIndex (R.τ D W) s x

/-- Internal (#98; L14256–14258). The limit of the increasing restart clock. -/
@[expose] protected noncomputable def clockLimit (x : Ω) : WithTop ℝ≥0 := ⨆ m, R.t m x

/-- Internal (#98; L14238–14240, L14256–14258). The pasted split, with `none` representing
the cemetery from the clock limit onward. -/
@[expose] protected noncomputable def pastedSplit (W : Ω → ℝ → TestDual Noise) (s : ℝ≥0) (x : Ω) :
    Option (Split 𝔤 V) :=
  if (s : WithTop ℝ≥0) < R.clockLimit x then
    if s = 0 then some (R.state 0 x).val.1 else
      let m := R.crossing D W s x - 1
      some (modifiedSplitAt D k (R.runInput W m x) (s - (R.t m x).untopD 0))
  else none

end ModifiedRun

/-- Internal (#98; L14192–14222, using L13453–13518). The selected ordinary C5 maps and
large-Higgs field before choosing the modified trigger. -/
@[expose] def OrdinaryBaseData (M : RestartMaps S ϰ a ε δ γ₀)
    (large : State S ϰ a ε δ γ₀ → ℝ → HField) (γ₁ : ℝ) (χ ρ : ℝ → ℝ)
    (C₀ Krough : ℝ) (E : Set (Input S ϰ a ε δ γ₀)) : Prop :=
  MeasurablePreparation S M.plan M.continuation ∧
  (∀ φ, Measurable[_, borel V] (fun b => (M.plan b).Hrough φ)) ∧
  Measurable[_, borel V] (fun y : State S ϰ a ε δ γ₀ × ℝ × Torus2 => large y.1 y.2.1 y.2.2) ∧
  (∀ b, let T := stateCap S ϰ a ε δ γ₀ b
    let d := M.plan b
    IsCapPreparation S C₀ ϰ T b.val.1 d (M.continuation b) ∧
    PreparedSlabBounds S C₀ ϰ a γ₀ T b.val.1 d ∧
    HasIterationWitness S C₀ ϰ a Krough T b.val.1 d ∧
    IsLargeHiggs S (rOf ϰ) T d.B d.C (fun y => S.ρ (d.g 0 y) (b.val.1.Hplus y)) (large b) ∧
    IsInitialClassFlow S (kappaOf ϰ) T d.A₀ d.B) ∧
  M.IsCausal ∧ M.IsPathMeasurable ∧ MeasurableSet E ∧ WienerFull.{uLaw, _, _, _} E ∧
  ∀ b (w : ℝ → TestDual Noise), RegularNoisePath w →
    let i := (b, testedWienerPath (fun _ : Unit => w) ())
    let T := stateCap S ϰ a ε δ γ₀ b
    let τ := M.duration i
    let u := M.path i
    i ∈ E → 0 < τ ∧ τ ≤ T ∧ τ = ordinaryLifetime S ϰ T χ ρ (M.plan b) (M.continuation b) w ∧
      certifiedAt S ϰ T τ χ ρ (M.plan b) (M.continuation b) w ∧
      PathwiseLinearFacts S ϰ τ χ ρ (M.plan b) w ∧ IsClosedStep S ϰ τ χ ρ (M.plan b) w u ∧
      (M.next i).val.1 = u.state τ ∧
      IsLeast (endpointIndices S ϰ a ε δ γ₀ γ₁ (u.state τ)) (M.next i).val.2

/-- Internal (#98; L14192–14222, using L13453–13518). The modified maps use the selected
ordinary C5 base and the same rough comparison witness throughout. -/
@[expose] def OrdinaryMapData (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients)
    (χ ρ : ℝ → ℝ) (C₀ Krough : ℝ) (E : Set (Input S ϰ a ε δ γ₀)) : Prop :=
  OrdinaryBaseData.{uLaw, _, _} D.base D.large k.γ₁ χ ρ C₀ Krough E

/-- Internal (#98; L14134–14248). Pathwise modified window and endpoint laws on one common
measurable Wiener event, for every input state. -/
@[expose] def ModifiedMapData (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients)
    (χ ρ : ℝ → ℝ) (Emod : Set (Input S ϰ a ε δ γ₀)) : Prop :=
  MeasurableSet Emod ∧ WienerFull.{uLaw, _, _, _} Emod ∧
  ∀ b (w : ℝ → TestDual Noise), RegularNoisePath w →
    let i := (b, testedWienerPath (fun _ : Unit => w) ())
    let τ := D.base.duration i
    let u := D.base.path i
    i ∈ Emod → WindowData D k χ ρ i w ∧ EqOn u.U (D.fullA i) (Icc 0 (τ : ℝ)) ∧
      EqOn u.Z (D.fullH i) (Icc 0 (τ : ℝ)) ∧
      (D.next i).val.1 = modifiedSplitAt D k i τ ∧
      IsLeast (endpointIndices S ϰ a ε δ γ₀ k.γ₁ (D.next i).val.1) (D.next i).val.2 ∧
      (0 < plannedHalf D k b → τ = stateCap S ϰ a ε δ γ₀ b →
        D.fullA i (stateCap S ϰ a ε δ γ₀ b) = torusContinuousTestDual (D.transfer i) +
          windowConn D k i ((stateCap S ϰ a ε δ γ₀ b : ℝ) - plannedHalf D k b))

/-- Internal (#98; L14139–14150, L14610–14613). The map selectors give a jointly measurable
decrease on the planned slab and a transfer using only the clipped connection tests. -/
@[expose] def ModifiedMapMeasurability (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients) : Prop :=
  Measurable (plannedHalf D k) ∧
  Measurable[_, borel ℝ] (fun p : State S ϰ a ε δ γ₀ × ℝ≥0 =>
    decrease D k p.1 (min p.2 (stateCap S ϰ a ε δ γ₀ p.1) : ℝ≥0)) ∧
  ∃ K : State S ϰ a ε δ γ₀ × TestedWienerPath Conn → C(Torus2, Conn),
    Measurable[_, borel C(Torus2, Conn)] K ∧
    ∀ i, D.transfer i = K (i.1, fun j =>
      i.2 (min j.1 (plannedHalf D k i.1), j.2.1, WithLp.toLp 2 (j.2.2, 0)))

/-- Internal (#98; L14192–14258, L15079–15091). C3, C4, C6 and C7 with the same ordinary
maps and the same coefficients used by the trigger and both transfer groups. -/
@[expose] def OrdinaryRowsAt (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients)
    (χ ρ : ℝ → ℝ) (C₀ c C : ℝ) (Krem : ℝ → ℝ) (P : Measure Ω)
    (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Noise) : Prop :=
  (∀ (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime 𝓕 σ), (∀ᵐ x ∂P, σ x ≠ ⊤) →
    ∀ b : Ω → State S ϰ a ε δ γ₀, Measurable[hσ.measurableSpace] b →
    LifetimeAtConclusion χ ρ c P W σ hσ b (D.base.plan ∘ b) (D.base.continuation ∘ b)) ∧
  RestartEndpointAt k.γ₁ P 𝓕 W D.base ∧ remainderAt_candidate χ ρ Krem P 𝓕 W D.base ∧
  ordinaryStepEstimatesAt_candidate C₀ k.γ₁ k.c₄ k.cᵣ k.Kmid C P 𝓕 W D.base ∧
  expectationOneStepAt_candidate k.γ₁ k.Kmid k.Cchange P 𝓕 W D.base

/-- Internal (#98; L14146–14258). The ordinary and modified laws at one actual stopped input. -/
@[expose] def RunStepData (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients) (χ ρ : ℝ → ℝ)
    {𝓕 : Filtration ℝ≥0 mΩ} (W : Ω → ℝ → TestDual Noise)
    (R : ModifiedRun S ϰ a ε δ γ₀ 𝓕) (m : ℕ) (x : Ω) : Prop :=
  let i := R.runInput W m x
  let τ := R.τNN D W (m+1) x
  let T := R.TNN (m+1) x
  let d := D.base.plan i.1
  let w := shiftNoise W (R.t m) x
  let u := D.base.path i
  0 < τ ∧ τ ≤ T ∧ τ = ordinaryLifetime S ϰ T χ ρ d (D.base.continuation i.1) w ∧
  certifiedAt S ϰ T τ χ ρ d (D.base.continuation i.1) w ∧ IsClosedStep S ϰ τ χ ρ d w u ∧
  WindowData D k χ ρ i w ∧ EqOn u.U (D.fullA i) (Icc 0 (τ : ℝ)) ∧
  EqOn u.Z (D.fullH i) (Icc 0 (τ : ℝ)) ∧ R.state (m+1) x = D.next i ∧
  (D.next i).val.1 = modifiedSplitAt D k i τ ∧
  IsLeast (endpointIndices S ϰ a ε δ γ₀ k.γ₁ (D.next i).val.1) (D.next i).val.2 ∧
  (0 < plannedHalf D k i.1 → τ = T →
    D.fullA i T = torusContinuousTestDual (D.transfer i) +
      windowConn D k i ((T : ℝ) - plannedHalf D k i.1))

/-- Internal (#98; L14146–14258). The actual chain, with `m+1` the source index of the slab
out of `t_m`. Its almost-sure step laws come from the common Wiener events. -/
@[expose] def RunData (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients) (χ ρ : ℝ → ℝ)
    (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Noise)
    (b₀ : State S ϰ a ε δ γ₀) (R : ModifiedRun S ϰ a ε δ γ₀ 𝓕) : Prop :=
  R.t 0 = (fun _ => 0) ∧ R.state 0 = (fun _ => b₀) ∧
  (∀ m x, R.t (m+1) x = R.t m x + (R.τNN D W (m+1) x : WithTop ℝ≥0)) ∧
  (∀ m : ℕ, Measurable[R.G m] (R.state m) ∧ Measurable[R.G m] (R.TNN (m+1)) ∧
    Measurable[R.G m] (plannedHalf D k ∘ R.state m) ∧
    Measurable[R.G (m+1)] (R.τNN D W (m+1)) ∧ IsStoppingTime 𝓕 (R.midpoint D k W m) ∧
    Measurable[R.G m, borel ℝ] (R.decPlanned D k (m+1)) ∧
    Measurable[R.G (m+1), borel ℝ] (R.decActual D k W (m+1))) ∧
  ∀ m, ∀ᵐ x ∂P, RunStepData D k χ ρ W R m x

private theorem ae_input_mem {Ω : Type uLaw} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {W : Ω → ℝ → TestDual Noise} (hW : IsCylindricalWiener 𝓕 P W)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) (hfin : ∀ᵐ x ∂P, σ x ≠ ⊤)
    {b : Ω → State S ϰ a ε δ γ₀} (hb : Measurable[hσ.measurableSpace] b)
    {E : Set (Input S ϰ a ε δ γ₀)} (hE : MeasurableSet E)
    (hFull : WienerFull.{uLaw, _, _, _} E) : ∀ᵐ x ∂P, restartInput W σ b x ∈ E := by
  apply hW.ae_ordinaryRestart_mem_of_ae_ae hσ hfin hb hE
  exact Eventually.of_forall fun q =>
    (ae_map_iff hW.measurable_testedWienerPath.aemeasurable
      (hE.preimage measurable_prodMk_left)).2 (hFull P 𝓕 W hW q)

/-- Internal (#98; L14146–14258). Lift both common Wiener events to a finite stopped input. -/
theorem ae_runStepData {Ω : Type uLaw} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {W : Ω → ℝ → TestDual Noise} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}
    {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {χ ρ : ℝ → ℝ} {C₀ Krough : ℝ}
    {E Emod : Set (Input S ϰ a ε δ γ₀)} (hW : IsCylindricalWiener 𝓕 P W)
    (hOrd : OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E)
    (hMod : ModifiedMapData.{uLaw, _, _} D k χ ρ Emod) (m : ℕ)
    (hfin : ∀ᵐ x ∂P, R.t m x ≠ ⊤) (hb : Measurable[R.G m] (R.state m))
    (hNext : ∀ᵐ x ∂P, R.state (m + 1) x = D.next (R.runInput W m x)) :
    ∀ᵐ x ∂P, RunStepData D k χ ρ W R m x := by
  obtain ⟨_, _, _, _, _, _, hE, hFull, hPath⟩ := hOrd
  obtain ⟨hEmod, hFullMod, hModPath⟩ := hMod
  have hHit := ae_input_mem hW (R.stop m) hfin hb hE hFull
  have hModHit := ae_input_mem hW (R.stop m) hfin hb hEmod hFullMod
  filter_upwards [hHit, hModHit, hNext] with x hx hxmod hNx
  let w := shiftNoise W (R.t m) x
  have hw : RegularNoisePath w := ⟨hW.isDistribution_shiftNoise (R.t m) x,
    hW.continuous_shiftNoise (R.t m) x⟩
  obtain ⟨hPos, hCap, hLifetime, hCertified, _, hClosed, _, _⟩ := hPath (R.state m x) w hw hx
  obtain ⟨hWindow, hU, hZ, hSplit, hIndex, hTransfer⟩ := hModPath (R.state m x) w hw hxmod
  exact ⟨hPos, hCap, hLifetime, hCertified, hClosed, hWindow, hU, hZ, hNx, hSplit, hIndex,
    hTransfer⟩

/-- Internal (#98; L14601–14641). The unrestricted forecast at partial history and its
identification on completion. The forecast YM flow uses time measured from `t*_j`. -/
@[expose] def PartialData (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients)
    (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Noise)
    (R : ModifiedRun S ϰ a ε δ γ₀ 𝓕) : Prop :=
  ∀ m : ℕ, let j := m+1
    R.G m ≤ R.H D k W j ∧ R.H D k W j ≤ mΩ ∧
    Measurable[R.H D k W j, borel C(Torus2, Conn)] (D.transfer ∘ R.runInput W m) ∧
    (∀ y, Measurable[R.H D k W j, borel Conn] (fun x => R.plannedPlus D W j x y) ∧
      Measurable[R.H D k W j, borel V] (fun x => R.plannedHiggs D j x y)) ∧
    Measurable[R.H D k W j] (R.forecastLevel D k W j) ∧
    Measurable[R.H D k W j] (R.T₂NN D k W j) ∧
    Measurable[R.H D k W j, borel ℝ≥0∞] (R.XstarENN D k W j) ∧
    Measurable[(R.H D k W j).prod inferInstance, borel Conn]
      (fun z : Ω × ℝ × Torus2 => R.forecastFlow j z.1 z.2.1 z.2.2) ∧
    (∀ᵐ x ∂P, 0 < R.T₂NN D k W j x ∧
      ContDiff ℝ (⊤ : ℕ∞) (R.plannedPlus D W j x ∘ torusProj) ∧
      ContDiff ℝ (⊤ : ℕ∞) (R.plannedHiggs D j x ∘ torusProj) ∧
      IsSmoothYMFlowFrom S (R.plannedPlus D W j x) (R.forecastFlow j x)) ∧
    (∀ᵐ x ∂P, x ∈ R.whole D W j →
      (R.state j x).val.1.Aplus = R.plannedPlus D W j x ∧
      (R.state j x).val.1.Hplus = R.plannedHiggs D j x)

/-- Internal (#98; L14521–14552, L15079–15128). Stopped measurable first-group selections
and the unrestricted forecast row on the joined parameter and fresh component paths. -/
@[expose] def TermData (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients)
    (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Noise)
    (R : ModifiedRun S ϰ a ε δ γ₀ 𝓕) : Prop :=
  (∀ m, Measurable[R.G m, borel ℝ] (R.first m) ∧ Measurable[R.G m, borel ℝ≥0∞] (R.XENN k m)) ∧
  (∀ m, Measurable[R.H D k W (m+1), borel ℝ] (R.second D k W (m+1))) ∧
  ∀ m : ℕ, let j := m+1
    (∀ᵐ x ∂P,
      let i := R.runInput W m x
      let b := R.state j x
      let d := D.base.plan b
      let t := R.τ D W (j+1) x
      let Row := IsStepEnergyTransfer S ϰ t d b.val.1 (endpointLinear D k i)
        ((D.base.path i).Z (R.τ D W j x))
      (∃ h Hplus v vlin, Row h Hplus v vlin) ∧ ∀ h Hplus v vlin, Row h Hplus v vlin →
        R.first (j+1) x = iterationTerms S k.γ₁ k.Kmid t d.Bplus b.val.1.Hplus vlin) ∧
    (∀ᵐ x ∂P,
      let i := R.runInput W m x
      let h : ℝ := plannedHalf D k i.1
      ∃ Hplus, IsRepresentedBy Hplus (R.plannedHiggs D j x) ∧
        IsTransfer S (kappaOf ϰ) (R.T₂ D k W j x) (R.forecastFlow j x) Hplus
          (windowConn D k i (R.T j x - h)) (D.fullH i (R.T j x)) (R.forecastRows (j+1) x)) ∧
    (∃ K : Ω × ((ℝ≥0 × testFunctions × Conn) → ℝ) × ((ℝ≥0 × testFunctions × V) → ℝ) → ℝ,
      Measurable[(R.H D k W j).prod inferInstance, borel ℝ] K ∧
      R.firstForecast D k W (j+1) =ᵐ[P] fun x => K (x,
        testedConnectionPath (shiftNoise W (R.plannedMidpoint D k m)) x,
        testedHiggsPath (shiftNoise W (R.t m)) x))

/-- Internal (#98; L14134–14258, L14601–14641, L15079–15128). The common run predicate.
The construction laws sit in the witness of `WithModifiedRun`. -/
@[expose] def IsModifiedRun (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients) (χ ρ : ℝ → ℝ)
    (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Noise)
    (b₀ : State S ϰ a ε δ γ₀) (R : ModifiedRun S ϰ a ε δ γ₀ 𝓕) : Prop :=
  RunData D k χ ρ P 𝓕 W b₀ R ∧ PartialData D k P 𝓕 W R ∧ TermData D k P 𝓕 W R

/-- Internal (#98; L14227–14240). The physical clock is the sum of its finite increments. -/
theorem clock_sum {𝓕 : Filtration ℝ≥0 mΩ} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}
    {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {χ ρ : ℝ → ℝ}
    {P : Measure Ω} {W : Ω → ℝ → TestDual Noise} {b₀ : State S ϰ a ε δ γ₀}
    (h : RunData D k χ ρ P 𝓕 W b₀ R) (m : ℕ) (x : Ω) :
    R.t m x = ((∑ j ∈ Finset.range m, R.τNN D W (j+1) x : ℝ≥0) : WithTop ℝ≥0) := by
  induction m with
  | zero => simp [h.1]
  | succ m ih => rw [h.2.2.1 m x, ih, Finset.sum_range_succ, WithTop.coe_add]

/-- Internal (#98; L14227–14240). Finite clock times, in particular almost surely finite. -/
theorem clock_ne_top {𝓕 : Filtration ℝ≥0 mΩ} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}
    {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {χ ρ : ℝ → ℝ}
    {P : Measure Ω} {W : Ω → ℝ → TestDual Noise} {b₀ : State S ϰ a ε δ γ₀}
    (h : RunData D k χ ρ P 𝓕 W b₀ R) (m : ℕ) : ∀ᵐ x ∂P, R.t m x ≠ ⊤ :=
  ae_of_all _ fun x => (clock_sum h m x) ▸ WithTop.coe_ne_top

/-- Internal (#98; L14227–14240, L15300–15318). The real clock is the sum read by #87. -/
theorem realClock_sum {𝓕 : Filtration ℝ≥0 mΩ} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}
    {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {χ ρ : ℝ → ℝ}
    {P : Measure Ω} {W : Ω → ℝ → TestDual Noise} {b₀ : State S ϰ a ε δ γ₀}
    (h : RunData D k χ ρ P 𝓕 W b₀ R) (m : ℕ) (x : Ω) :
    R.tReal m x = ∑ j ∈ Finset.range m, R.τ D W (j+1) x := by
  rw [ModifiedRun.tReal, clock_sum h, WithTop.untopD_coe, NNReal.coe_sum]
  rfl

/-- Internal (#98; L15300–15318). The first index crossing a positive physical time. -/
theorem crossing_eq_clock {𝓕 : Filtration ℝ≥0 mΩ} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}
    {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {χ ρ : ℝ → ℝ}
    {P : Measure Ω} {W : Ω → ℝ → TestDual Noise} {b₀ : State S ϰ a ε δ γ₀}
    (h : RunData D k χ ρ P 𝓕 W b₀ R) {s : ℝ≥0} (hs : 0 < s) (x : Ω) :
    R.crossing D W s x = sInf {m | (s : WithTop ℝ≥0) ≤ R.t m x} := by
  unfold ModifiedRun.crossing crossingIndex
  congr 1
  ext m
  simp only [mem_ofPred_eq, clock_sum h, WithTop.coe_le_coe, ModifiedRun.τ, ← NNReal.coe_sum,
    NNReal.coe_le_coe]
  cases m with
  | zero => simp [hs.not_ge]
  | succ m => simp

private theorem smoothEnergy_lt_top (k : Coefficients) (hγ : 0 ≤ k.γ₁)
    {A : AField} {H : HField} (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    (hH : ContDiff ℝ (⊤ : ℕ∞) (H ∘ torusProj)) : covEnergy S (rOf ϰ) k.γ₁ 3 A H < ⊤ := by
  have hF := eLpNorm_twoFormNorm_curvature_lt_top S (hA.of_le (by simp))
  have hHc := continuous_of_continuous_comp_torusProj hH.continuous
  have hHlp (p : ℝ≥0∞) := hHc.memLp_of_hasCompactSupport (μ := volume) (p := p)
    (HasCompactSupport.of_compactSpace _)
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr
        ⟨ENNReal.pow_lt_top hF, ENNReal.rpow_lt_top_of_nonneg hγ (hHlp 4).eLpNorm_ne_top⟩,
        ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hHlp (ENNReal.ofReal (rOf ϰ))).eLpNorm_ne_top⟩,
      ENNReal.ofNat_lt_top⟩

/-- Internal (#98; L14250–14255, L14886–14950). A.e. finiteness for the real actual energy. -/
theorem actualEnergy_lt_top {𝓕 : Filtration ℝ≥0 mΩ} (R : ModifiedRun S ϰ a ε δ γ₀ 𝓕)
    (P : Measure Ω) (k : Coefficients) (hγ : 0 ≤ k.γ₁) (m : ℕ) : ∀ᵐ x ∂P, R.XENN k m x < ⊤ :=
  ae_of_all _ fun x => smoothEnergy_lt_top k hγ (R.state m x).property.2.1
    (R.state m x).property.2.2.1

/-- Internal (#98; L14614–14617, L14708–14739). A.e. finiteness for the real planned energy. -/
theorem forecastEnergy_lt_top {𝓕 : Filtration ℝ≥0 mΩ} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}
    {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {P : Measure Ω}
    {W : Ω → ℝ → TestDual Noise} (h : PartialData D k P 𝓕 W R) (hγ : 0 ≤ k.γ₁) (m : ℕ) :
    ∀ᵐ x ∂P, R.XstarENN D k W (m+1) x < ⊤ :=
  (h m).2.2.2.2.2.2.2.2.1.mono fun _ hx => smoothEnergy_lt_top k hγ hx.2.1 hx.2.2.1

/-- Internal (#98; L14618–14638, L14647–14652). The one-star and two-star next caps
coincide after the first two agreement tests. -/
theorem nextCap_eq_forecast {𝓕 : Filtration ℝ≥0 mΩ} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}
    {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {P : Measure Ω}
    {W : Ω → ℝ → TestDual Noise} (h : PartialData D k P 𝓕 W R) (m : ℕ) :
    ∀ᵐ x ∂P, x ∈ R.whole D W (m+1) → (R.state (m+1) x).val.2 = R.forecastLevel D k W (m+1) x →
      R.TNN (m+2) x = R.T₂NN D k W (m+1) x := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hComplete⟩ := h m
  filter_upwards [hComplete] with x hx hFull hLevel
  obtain ⟨hA, hH⟩ := hx hFull
  change capOf S ε δ (rOf ϰ) γ₀ (R.state (m+1) x).val.1.Aplus
    (R.state (m+1) x).val.1.Hplus (R.state (m+1) x).val.2 =
    capOf S ε δ (rOf ϰ) γ₀ (R.plannedPlus D W (m+1) x) (R.plannedHiggs D (m+1) x)
      (R.forecastLevel D k W (m+1) x)
  rw [hA, hH, hLevel]

/-- Internal (#98; L14134–14145, using L6745–6749). J0a selects the large-Higgs field
on the ordinary preparation, before the trigger coefficients are chosen. -/
@[expose] def ModifiedLargeHiggsFrom (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, ∀ᶠ a : ℝ in 𝓝[>] 0,
  ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
  ∃ ε₀ ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)), ∀ ε ∈ Ioc 0 ε₀, ∀ δ > (0 : ℝ),
  ∀ (base : RestartMaps S ϰ a ε δ γ₀), MeasurablePreparation S base.plan base.continuation →
    (∀ φ, Measurable[_, borel V] (fun b => (base.plan b).Hrough φ)) →
    (∀ b, let T := stateCap S ϰ a ε δ γ₀ b
      IsCapPreparation S C₀ ϰ T b.val.1 (base.plan b) (base.continuation b) ∧
      PreparedSlabBounds S C₀ ϰ a γ₀ T b.val.1 (base.plan b)) →
    ∃ large : State S ϰ a ε δ γ₀ → ℝ → HField,
      Measurable[_, borel V] (fun p : State S ϰ a ε δ γ₀ × ℝ × Torus2 => large p.1 p.2.1 p.2.2) ∧
      ∀ b, let d := base.plan b
        IsLargeHiggs S (rOf ϰ) (stateCap S ϰ a ε δ γ₀ b) d.B d.C
          (fun y => S.ρ (d.g 0 y) (b.val.1.Hplus y)) (large b)

/-- Internal (#98; L14134–14255). J0a constructs the modified maps for any trigger
coefficients on the ordinary maps and large-Higgs field selected by the assembly. -/
@[expose] def ModifiedMapsFrom (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ χ ∈ dyadicCutoffClass, ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2,
  ∀ᶠ γ₁ : ℝ in 𝓝[>] 4, ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
  ∀ Krough > (0 : ℝ), ∃ ε₀ ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)), ∀ ε ∈ Ioc 0 ε₀,
  ∀ δ > (0 : ℝ), ∀ ρ ∈ mollifierClass,
  ∀ (base : RestartMaps S ϰ a ε δ γ₀) (large : State S ϰ a ε δ γ₀ → ℝ → HField)
    (E : Set (Input S ϰ a ε δ γ₀)),
    OrdinaryBaseData.{uLaw, _, _} base large γ₁ χ ρ C₀ Krough E →
    ∀ k : Coefficients, k.γ₁ = γ₁ → 0 < k.Cchange →
    ∃ (D : ModifiedData S ϰ a ε δ γ₀) (Emod : Set (Input S ϰ a ε δ γ₀)),
      D.base = base ∧ D.large = large ∧ ModifiedMapData.{uLaw, _, _} D k χ ρ Emod ∧
        ModifiedMapMeasurability D k ∧ ({ D.base with next := D.next }).IsCausal

/-- Internal (#98; L14169–14258, L14601–14641). J0b builds the stopped chain and its
partial-history forecast from the same maps. -/
@[expose] def ModifiedChainFrom (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ {ϰ a ε δ γ₀ C₀ Krough : ℝ} {χ ρ : ℝ → ℝ}
    {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {E Emod : Set (Input S ϰ a ε δ γ₀)},
    Proofs.IterationParameterBounds γ₀ k.γ₁ a ϰ → ε ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)) → 0 < δ →
    OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E → ModifiedMapData.{uLaw, _, _} D k χ ρ Emod →
    ModifiedMapMeasurability D k → ({ D.base with next := D.next }).IsCausal →
    ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous] (W : Ω → ℝ → TestDual Noise),
      IsCylindricalWiener 𝓕 P W → (∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N) →
      ∀ b₀ : State S ϰ a ε δ γ₀,
        ∃ R : ModifiedRun S ϰ a ε δ γ₀ 𝓕, RunData D k χ ρ P 𝓕 W b₀ R ∧ PartialData D k P 𝓕 W R

/-- Internal (#98; L14489–14552, L15104–15128). J0c selects both first-group observables
on the chain of J0b, with the forecast kernel recorded by `TermData`. -/
@[expose] def ModifiedTermsFrom (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ {ϰ a ε δ γ₀ C₀ Krough : ℝ} {χ ρ : ℝ → ℝ}
    {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {E : Set (Input S ϰ a ε δ γ₀)},
    Proofs.IterationParameterBounds γ₀ k.γ₁ a ϰ → ε ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)) → 0 < δ →
    χ ∈ dyadicCutoffClass → ρ ∈ mollifierClass → OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E →
    ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous] (W : Ω → ℝ → TestDual Noise),
      IsCylindricalWiener 𝓕 P W → (∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N) →
      ∀ {b₀ : State S ϰ a ε δ γ₀} (R : ModifiedRun S ϰ a ε δ γ₀ 𝓕),
        RunData D k χ ρ P 𝓕 W b₀ R → PartialData D k P 𝓕 W R →
        ∃ (firstTerms : ℕ → Ω → ℝ) (forecastRows : ℕ → Ω → TransferRows 𝔤 V),
          TermData D k P 𝓕 W { R with firstTerms := firstTerms, forecastRows := forecastRows }

/-- Internal (#98; L14134–14258). The modified scheme exists for every coefficient set on a
fixed ordinary base. -/
@[expose] def ModifiedConstructionFrom (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ χ ∈ dyadicCutoffClass, ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2,
  ∀ᶠ γ₁ : ℝ in 𝓝[>] 4, ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
  ∃ Krough > (0 : ℝ), ∃ ε₀ ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)), ∀ ε ∈ Ioc 0 ε₀,
  ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ ρ ∈ mollifierClass,
  ∃ (base : RestartMaps S ϰ a ε δ γ₀) (large : State S ϰ a ε δ γ₀ → ℝ → HField)
    (E : Set (Input S ϰ a ε δ γ₀)),
  ∀ k : Coefficients, k.γ₁ = γ₁ → 0 < k.Cchange →
  ∃ (D : ModifiedData S ϰ a ε δ γ₀) (Emod : Set (Input S ϰ a ε δ γ₀)),
    D.base = base ∧ D.large = large ∧ OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E ∧
    ModifiedMapData.{uLaw, _, _} D k χ ρ Emod ∧ ({ D.base with next := D.next }).IsCausal ∧
    ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous] (W : Ω → ℝ → TestDual Noise),
      IsCylindricalWiener 𝓕 P W → (∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N) →
      ∀ (L₀ : ℝ) (_ : 1 ≤ L₀) (z : Split 𝔤 V) (hz : IsLAdmissible S ϰ a ε δ γ₀ ⌈L₀⌉₊ z),
        z.Aminus ∈ negHolderSpace (-kappaOf ϰ) → z.Hminus ∈ negHolderSpace (-kappaOf ϰ) →
        ∃ R : ModifiedRun S ϰ a ε δ γ₀ 𝓕, IsModifiedRun D k χ ρ P 𝓕 W ⟨(z, ⌈L₀⌉₊), hz⟩ R

/-- Internal (#98; L14300–14308, L14353–14424, L14866–14950, L15300–15344).
Use the eventual source prefix and uniform ordinary ε intervals. The same existential
run and maps serve the additional conclusion `Q`. -/
@[expose] def WithModifiedRun (S : YMHSetting n 𝔤 V) (Bound : Type*)
    (Q : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ → (ℝ → ℝ) → Bound → ℝ → Split 𝔤 V →
      ∀ {ϰ a ε δ γ₀ : ℝ} {Ω : Type uLaw} [mΩ : MeasurableSpace Ω]
      (𝓕 : Filtration ℝ≥0 mΩ), ModifiedData S ϰ a ε δ γ₀ → Coefficients →
      ModifiedRun S ϰ a ε δ γ₀ 𝓕 → Measure Ω → (Ω → ℝ → TestDual Noise) → Prop) : Prop :=
  ∀ χ ∈ dyadicCutoffClass, ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2,
  ∀ᶠ γ₁ : ℝ in 𝓝[>] 4, ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
  ∃ ε₀ ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)), ∀ ε ∈ Ioc 0 ε₀,
  ∃ k : Coefficients, k.γ₁ = γ₁ ∧ 0 < k.c₄ ∧ 0 < k.cᵣ ∧ 0 < k.Kmid ∧ 0 < k.Cchange ∧
  ∃ Krough c δ₀ : ℝ, 0 < Krough ∧ 0 < c ∧ 0 < δ₀ ∧
  ∃ (Krem : ℝ → ℝ) (B : Bound) (C : ℝ), (∀ β, 0 < Krem β) ∧ 0 < C ∧
  ∀ ρ ∈ mollifierClass, ∀ δ ∈ Ioc 0 δ₀,
  ∃ (D : ModifiedData S ϰ a ε δ γ₀) (E Emod : Set (Input S ϰ a ε δ γ₀)),
    OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E ∧
    ModifiedMapData.{uLaw, _, _} D k χ ρ Emod ∧ ({ D.base with next := D.next }).IsCausal ∧
    ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous] (W : Ω → ℝ → TestDual Noise),
      IsCylindricalWiener 𝓕 P W → (∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N) →
      OrdinaryRowsAt D k χ ρ C₀ c C Krem P 𝓕 W ∧
      ∀ (L₀ : ℝ) (_ : 1 ≤ L₀) (z : Split 𝔤 V)
        (hz : IsLAdmissible S ϰ a ε δ γ₀ ⌈L₀⌉₊ z),
        z.Aminus ∈ negHolderSpace (-kappaOf ϰ) → z.Hminus ∈ negHolderSpace (-kappaOf ϰ) →
        let b₀ : State S ϰ a ε δ γ₀ := ⟨(z, ⌈L₀⌉₊), hz⟩
        ∃ R : ModifiedRun S ϰ a ε δ γ₀ 𝓕, IsModifiedRun D k χ ρ P 𝓕 W b₀ R ∧
          Q χ ρ C₀ Krough c C Krem B L₀ z 𝓕 D k R P W

/-- Internal (#98; L14134–14258, L14601–14641). Existence statement of the modified scheme
from the natural initial level `⌈L̃₀⌉₊` in the input `RestartState`. -/
@[expose] def modifiedConstructionCandidate (S : YMHSetting n 𝔤 V) : Prop :=
  WithModifiedRun.{uLaw} S Unit fun _ _ _ _ _ _ _ _ _ _ {_ _ _ _ _ _} [_] _ _ _ _ _ _ => True

end YangMillsGlobal.Modified
