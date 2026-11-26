module

public import YangMillsGlobal.Global.OrdinaryPreparationSelection

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import YangMillsGlobal.Global.Admissibility
import YangMillsGlobal.Global.InitialClassHorizon
import YangMillsGlobal.Global.MeasurableRestartState
import YangMillsGlobal.Global.OrdinaryAdjacentBasic
import YangMillsGlobal.Global.OrdinaryCertificateClosure
import YangMillsGlobal.Global.OrdinaryForecastMajorantThree
import YangMillsGlobal.Global.OrdinaryRemainderUniform
import YangMillsGlobal.Global.OrdinaryRestartMeasurability
import YangMillsGlobal.Global.OrdinaryStepEnergyTwo
import YangMillsGlobal.LocalTheory.WeightedSchauder

/-! # Stopped remainder and step-estimate clauses of the ordinary restart packet -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

/-- Internal (#100; packet clauses). C4. The chosen maps use the ordinary closed slab and give
one common remainder version. -/
@[expose] def remainderAt_internal {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ} (χ ρ : ℝ → ℝ) (Krem : ℝ → ℝ)
    (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Noise)
    (M : RestartMaps S ϰ a ε δ γ₀) : Prop :=
  ∀ (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime 𝓕 σ),
    (∀ᵐ x ∂P, σ x ≠ ⊤) →
    ∀ b : Ω → RestartState S ϰ a ε δ γ₀, Measurable[hσ.measurableSpace] b →
    ∀ᵐ x ∂P,
      let i := restartInput W σ b x
      let T := stateCap S ϰ a ε δ γ₀ (b x)
      let d := M.plan (b x)
      let Bext := M.continuation (b x)
      let w := shiftNoise W σ x
      let τ := M.duration i
      let u := M.path i
      0 < τ ∧ τ ≤ T ∧ τ = ordinaryLifetime S ϰ T χ ρ d Bext w ∧
      certifiedAt S ϰ T τ χ ρ d Bext w ∧ IsClosedStep S ϰ τ χ ρ d w u ∧
      ∀ β, 2 * deltaLossOf ϰ ≤ β → β < 1 - lambdaOf ϰ →
        RemainderBounds S ϰ ε δ γ₀ (Krem β) τ β u

/-- Internal (#100; packet clauses). C6. The estimates for one expansion with the preceding
accepted slab computed at the base. -/
@[expose] def ordinaryStepEstimatesAt_internal {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ} (C₀ γ₁ c₄ cᵣ Kmid C : ℝ)
    (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Noise)
    (M : RestartMaps S ϰ a ε δ γ₀) : Prop :=
  4 < γ₁ →
  ∀ (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime 𝓕 σ),
    (∀ᵐ x ∂P, σ x ≠ ⊤) →
    ∀ b : Ω → RestartState S ϰ a ε δ γ₀, Measurable[hσ.measurableSpace] b →
    ∀ᵐ x ∂P,
      let p := adjacentSlabs W σ b M x
      let z := p.second.1.val.1
      let L := p.second.1.val.2
      let d := M.plan p.second.1
      let T := stateCap S ϰ a ε δ γ₀ p.second.1
      let τ := M.duration p.first
      let t := M.duration p.second
      let zd := (M.path p.second).state t
      let U := (M.path p.first).U τ
      let Z := (M.path p.first).Z τ
      PreparedSlabBounds S C₀ ϰ a γ₀ (stateCap S ϰ a ε δ γ₀ p.first.1)
        p.first.1.val.1 (M.plan p.first.1) ∧
      PreparedSlabBounds S C₀ ϰ a γ₀ T z d ∧
      OrdinaryBasicBounds S ϰ a ε δ γ₀ C T τ L d z U Z ∧
      StepEnergyBounds S ϰ γ₁ c₄ cᵣ Kmid C t d z zd U Z

/-- Internal (#100; packet clauses). A stopped C5 input belongs to its common full event,
so closed-step uniqueness transfers the uniform remainder bounds to the selected path. -/
theorem remainderAt_of_closeAndSelect_internal (S : YMHSetting n 𝔤 V) :
    ∀ χ ∈ dyadicCutoffClass, ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2,
    ∀ᶠ γ₁ : ℝ in 𝓝[>] 4, 4 < γ₁ ∧
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ Krough > (0 : ℝ), ∃ ε₀ ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)), ∃ δ₀ > (0 : ℝ),
    ∃ Krem : ℝ → ℝ, (∀ β, 0 < Krem β) ∧
    ∀ ε ∈ Ioc 0 ε₀, ∀ δ ∈ Ioc 0 δ₀, ∀ ρ ∈ mollifierClass,
    ∀ (d : RestartState S ϰ a ε δ γ₀ → Prepared S)
      (Bext : RestartState S ϰ a ε δ γ₀ → ℝ → Torus2 → Conn),
      MeasurablePreparation S d Bext →
      (∀ φ, Measurable[_, borel V] (fun b => (d b).Hrough φ)) →
      (∀ b, let T := stateCap S ϰ a ε δ γ₀ b
        IsCapPreparation S C₀ ϰ T b.val.1 (d b) (Bext b) ∧
        PreparedSlabBoundsWeak S C₀ ϰ a γ₀ T b.val.1 (d b) ∧
        HasIterationWitness S C₀ ϰ a Krough T b.val.1 (d b)) →
      ∀ (M : RestartMaps S ϰ a ε δ γ₀)
        (E : Set (RestartState S ϰ a ε δ γ₀ × TestedWienerPath Noise)),
      (M.plan = d ∧ M.continuation = Bext ∧ M.IsCausal ∧ M.IsPathMeasurable ∧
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
            IsLeast (endpointIndices S ϰ a ε δ γ₀ γ₁ (u.state τ)) (M.next i).val.2) →
      ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous] (W : Ω → ℝ → TestDual Noise),
        IsCylindricalWiener 𝓕 P W → (∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N) →
        remainderAt_internal χ ρ Krem P 𝓕 W M := by
  intro χ hχ
  have hRemainder := closedStepRemaindersAtThreshold_internal_thm S χ hχ
  have hSelection := selectPreparationForIteration_uniform_internal_thm S
  unfold selectPreparationForIteration_uniform_internal at hSelection
  filter_upwards [hRemainder, hSelection, eventually_ge_atTop (0 : ℝ)] with
    C₀ hRemainder hSelection hC₀
  filter_upwards [hRemainder, hSelection, (self_mem_nhdsWithin : ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, 2 < γ₀)]
    with γ₀ hRemainder hSelection hγ₀
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ γ₁ : ℝ in 𝓝[>] 4, 4 < γ₁)] with γ₁ hγ₁
  refine ⟨hγ₁, ?_⟩
  filter_upwards [hRemainder, hSelection] with a hRemainder hSelection
  filter_upwards [hRemainder, hSelection, (self_mem_nhdsWithin : ∀ᶠ ϰ : ℝ in 𝓝[>] 0, 0 < ϰ)]
    with ϰ hRemainder hSelection hϰ
  obtain ⟨Krough, hKrough, ePrep, hePrep, _⟩ := hSelection
  obtain ⟨eRem, heRem, Krem, hKrem, hRemainder⟩ := hRemainder
  have hCeiling : (0 : ℝ) < 10 ^ (-10 : ℤ) := zpow_pos (by norm_num) _
  let ε₀ := min ePrep (min eRem (10 ^ (-10 : ℤ)))
  refine ⟨Krough, hKrough, ε₀, ⟨lt_min hePrep (lt_min heRem hCeiling), ?_⟩,
    1, zero_lt_one, Krem, hKrem, ?_⟩
  · exact (min_le_right ..).trans (min_le_right ..)
  intro ε hε δ hδ ρ hρ d Bext _hMeas _hRoughMeas hPrep M E hC5
    Ω _mΩ P _hP 𝓕 _hRight W hW _hNull
  obtain ⟨hPlan, hContinuation, _, _, hEm, hFull, hPath⟩ := hC5
  intro σ hσ hFinite b hb
  have hSection (s : RestartState S ϰ a ε δ γ₀) :
      ∀ᵐ x ∂(P.map (testedWienerPath W)), (s, x) ∈ E :=
    (ae_map_iff hW.measurable_testedWienerPath.aemeasurable
      (hEm.preimage measurable_prodMk_left)).2 (hFull P 𝓕 W hW s)
  have hStopped : ∀ᵐ x ∂P, restartInput W σ b x ∈ E :=
    hW.ae_ordinaryRestart_mem_of_ae_ae hσ hFinite hb hEm (Eventually.of_forall hSection)
  filter_upwards [hStopped] with x hx
  let i := restartInput W σ b x
  let τ := M.duration i
  let T := stateCap S ϰ a ε δ γ₀ (b x)
  let w := shiftNoise W σ x
  have hRegular : RegularNoisePath w :=
    ⟨hW.isDistribution_shiftNoise σ x, hW.continuous_shiftNoise σ x⟩
  obtain ⟨hτ, hτT, hLifetime, hCertified, hLinear, hClosed, _, _⟩ :=
    hPath (b x) w hRegular hx
  have hPrepared : IsPrepared S ϰ T (b x).val.1 (d (b x)) := (hPrep (b x)).1.1
  obtain ⟨hInitial, hLoss, hSplit, hHiggs, _⟩ := (hPrep (b x)).2.1
  have hτreal : 0 < (τ : ℝ) := NNReal.coe_pos.mpr hτ
  have hle : (τ : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hτT
  obtain ⟨hκ, hκHalf, _⟩ := hPrepared.exponents_internal
  have hWeight : roughDataWeightOf ϰ ≤ 1 := by
    change 2 * kappaOf ϰ ≤ 1
    linarith only [hκHalf]
  have hLossτ : lossFactor S C₀ ϰ τ (d (b x)).B ≤
      ENNReal.ofReal ((τ : ℝ) ^ (-deltaLossOf ϰ)) :=
    ((lossFactor_mono_time S hC₀ hWeight _ hle).trans hLoss).trans
      (ENNReal.ofReal_le_ofReal (AdmissibleRestart.rpow_neg_le_rpow_neg_of_le hτreal hle
        (pow_nonneg hϰ.le _)))
  have hγ₀pos : 0 ≤ γ₀ := (by norm_num : (0 : ℝ) ≤ 2).trans hγ₀.le
  have hHiggsτ := ((max_le_max le_rfl
    (covHolderNorm_le_of_horizon_le (higgsAct S) hle (d (b x)).B (d (b x)).Hrough)).trans
      hHiggs).trans (ENNReal.ofReal_le_ofReal
      (AdmissibleRestart.rpow_neg_le_rpow_neg_of_le hτreal hle (inv_nonneg.mpr hγ₀pos)))
  have hεRem : ε ∈ Ioc 0 eRem :=
    ⟨hε.1, hε.2.trans ((min_le_right ..).trans (min_le_left ..))⟩
  obtain ⟨u, huClosed, huRemainder⟩ := hRemainder ε hεRem δ hδ.1 ρ hρ (b x).property
    hτ hτT hPrepared (hInitial.mono_horizon hτreal hle) hLossτ hSplit hHiggsτ hLinear hCertified
  dsimp only
  rw [hPlan, hContinuation]
  refine ⟨hτ, hτT, hLifetime, hCertified, hClosed, fun β hβ hβ' t ht => ?_⟩
  obtain ⟨_, _, hU, hZ, hState⟩ := closedRestart_eqOn_internal_thm S
    (u := M.path (restartInput W σ b x)) hκ hκHalf hτ hτT hPrepared hClosed huClosed t ht
  change RemainderAtSplit S ϰ ε δ γ₀ (Krem β) τ β
    ((M.path (restartInput W σ b x)).state t) ((M.path (restartInput W σ b x)).U t)
    ((M.path (restartInput W σ b x)).Z t)
  rw [hState, hU, hZ]
  exact huRemainder β hβ hβ' t ht

/-- Internal (#100; packet clauses). C6 with the weak preparation bounds at the two caps. -/
@[expose] def ordinaryStepEstimatesAtWeak_internal {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ} (C₀ γ₁ c₄ cᵣ Kmid C : ℝ)
    (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Noise)
    (M : RestartMaps S ϰ a ε δ γ₀) : Prop :=
  4 < γ₁ →
  ∀ (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime 𝓕 σ),
    (∀ᵐ x ∂P, σ x ≠ ⊤) →
    ∀ b : Ω → RestartState S ϰ a ε δ γ₀, Measurable[hσ.measurableSpace] b →
    ∀ᵐ x ∂P,
      let p := adjacentSlabs W σ b M x
      let z := p.second.1.val.1
      let L := p.second.1.val.2
      let d := M.plan p.second.1
      let T := stateCap S ϰ a ε δ γ₀ p.second.1
      let τ := M.duration p.first
      let t := M.duration p.second
      let zd := (M.path p.second).state t
      let U := (M.path p.first).U τ
      let Z := (M.path p.first).Z τ
      PreparedSlabBoundsWeak S C₀ ϰ a γ₀ (stateCap S ϰ a ε δ γ₀ p.first.1)
        p.first.1.val.1 (M.plan p.first.1) ∧
      PreparedSlabBoundsWeak S C₀ ϰ a γ₀ T z d ∧
      OrdinaryBasicBounds S ϰ a ε δ γ₀ C T τ L d z U Z ∧
      StepEnergyBounds S ϰ γ₁ c₄ cᵣ Kmid C t d z zd U Z

/-- Internal (#100; packet clauses). The basic bounds persist when their constant increases. -/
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

/-- Internal (#100; packet clauses). The energy inequalities persist when their error increases. -/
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

/-- Internal (#100; packet clauses). C5 identifies both accepted slabs and yields the weak
preparation bounds, the basic estimates and the energy estimates with a common constant
for each fixed mollifier. -/
theorem ordinaryStepEstimatesAtWeak_of_closeAndSelect_internal (S : YMHSetting n 𝔤 V) :
    ∀ χ ∈ dyadicCutoffClass, ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2,
    ∀ᶠ γ₁ : ℝ in 𝓝[>] 4, 4 < γ₁ ∧
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ Krough > (0 : ℝ), ∃ c₄ > (0 : ℝ), ∃ cᵣ > (0 : ℝ), ∃ Kmid > (0 : ℝ),
    ∃ ε₀ ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)), ∃ δ₀ > (0 : ℝ),
    ∃ Krem : ℝ → ℝ, (∀ β, 0 < Krem β) ∧
    ∀ ε ∈ Ioc 0 ε₀, ∀ ρ ∈ mollifierClass, ∃ C > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀,
    ∀ (d : RestartState S ϰ a ε δ γ₀ → Prepared S)
      (Bext : RestartState S ϰ a ε δ γ₀ → ℝ → Torus2 → Conn),
      MeasurablePreparation S d Bext →
      (∀ φ, Measurable[_, borel V] (fun b => (d b).Hrough φ)) →
      (∀ b, let T := stateCap S ϰ a ε δ γ₀ b
        IsCapPreparation S C₀ ϰ T b.val.1 (d b) (Bext b) ∧
        PreparedSlabBoundsWeak S C₀ ϰ a γ₀ T b.val.1 (d b) ∧
        HasIterationWitness S C₀ ϰ a Krough T b.val.1 (d b)) →
      ∀ (M : RestartMaps S ϰ a ε δ γ₀)
        (E : Set (RestartState S ϰ a ε δ γ₀ × TestedWienerPath Noise)),
      (M.plan = d ∧ M.continuation = Bext ∧ M.IsCausal ∧ M.IsPathMeasurable ∧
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
            IsLeast (endpointIndices S ϰ a ε δ γ₀ γ₁ (u.state τ)) (M.next i).val.2) →
      ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous] (W : Ω → ℝ → TestDual Noise),
        IsCylindricalWiener 𝓕 P W → (∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N) →
        ordinaryStepEstimatesAtWeak_internal C₀ γ₁ c₄ cᵣ Kmid C P 𝓕 W M := by
  intro χ hχ
  have hC4 := remainderAt_of_closeAndSelect_internal S χ hχ
  have hAdjacent := ordinaryAdjacentBasic_internal_thm S χ hχ
  have hEnergy := restartEnergyAndReplacement_internal_thm S χ hχ
  filter_upwards [hC4, hAdjacent, hEnergy] with C₀ hC4 hAdjacent hEnergy
  filter_upwards [hC4, hAdjacent, hEnergy] with γ₀ hC4 hAdjacent hEnergy
  filter_upwards [hC4, hEnergy] with γ₁ hC4 hEnergy
  obtain ⟨hγ₁, hC4⟩ := hC4
  refine ⟨hγ₁, ?_⟩
  filter_upwards [hC4, hAdjacent, hEnergy] with a hC4 hAdjacent hEnergy
  filter_upwards [hC4, hAdjacent, hEnergy, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)]
    with ϰ hC4 hAdjacent hEnergy hϰ
  have hβRoom : 2 * deltaLossOf ϰ < 1 - lambdaOf ϰ := by
    have hΔ : deltaLossOf ϰ ≤ ϰ := pow_le_of_le_one hϰ.1.le (by linarith [hϰ.2]) (by decide)
    have hLambda : lambdaOf ϰ ≤ ϰ := pow_le_of_le_one hϰ.1.le (by linarith [hϰ.2]) (by decide)
    linarith only [hΔ, hLambda, hϰ.2]
  obtain ⟨Krough, hKrough, eRem, heRem, δ₀, hδ₀, Krem, hKrem, hC4⟩ := hC4
  obtain ⟨eBasic, heBasic, hAdjacent⟩ := hAdjacent
  obtain ⟨c₄, hc₄, cᵣ, hcᵣ, hEnergy⟩ := hEnergy
  obtain ⟨Kmid, hKmid, eEnergy, heEnergy, hEnergy⟩ := hEnergy Krough hKrough
  let ε₀ := min eRem (min eBasic eEnergy)
  have hε₀ : ε₀ ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)) :=
    ⟨lt_min heRem.1 (lt_min heBasic heEnergy), (min_le_left ..).trans heRem.2⟩
  refine ⟨Krough, hKrough, c₄, hc₄, cᵣ, hcᵣ, Kmid, hKmid, ε₀, hε₀, δ₀, hδ₀,
    Krem, hKrem, ?_⟩
  intro ε hε ρ hρ
  have hεRem : ε ∈ Ioc 0 eRem := ⟨hε.1, hε.2.trans (min_le_left ..)⟩
  have hεBasic : ε ∈ Ioc 0 eBasic :=
    ⟨hε.1, hε.2.trans ((min_le_right ..).trans (min_le_left ..))⟩
  have hεEnergy : ε ∈ Ioc 0 eEnergy :=
    ⟨hε.1, hε.2.trans ((min_le_right ..).trans (min_le_right ..))⟩
  obtain ⟨Cb, hCb, hAdjacent⟩ :=
    hAdjacent ε hεBasic ρ hρ γ₁ Krough δ₀ Krem hγ₁ hKrough hδ₀ hKrem
  obtain ⟨Ce, hCe, hEnergy⟩ := hEnergy ε hεEnergy ρ hρ Cb δ₀ Krem hCb hδ₀ hKrem hγ₁
  refine ⟨max Cb Ce, hCe.trans_le (le_max_right ..), ?_⟩
  intro δ hδ d Bext hMeas hRoughMeas hPrep M E hClose Ω _mΩ P _hP 𝓕 _hRight W hW hNull
  have hRemainder := hC4 ε hεRem δ hδ ρ hρ d Bext hMeas hRoughMeas hPrep M E hClose P 𝓕 W hW hNull
  obtain ⟨hPlan, _, hCausal, _, hEm, hFull, hPath⟩ := hClose
  intro _hγ₁ σ hσ hFinite b hb
  let π := restartEnd M W σ b
  let next := fun x => M.next (restartInput W σ b x)
  have hStrict := fun q x x' r hp hd => (hCausal.2.2 q x x' r hp hd).1
  have hπ : IsStoppingTime 𝓕 π :=
    hW.isStoppingTime_ordinaryRestartEndpoint hσ hb hCausal.1 hStrict
  have hπFinite : ∀ᵐ x ∂P, π x ≠ ⊤ := hFinite.mono fun _ hx =>
    WithTop.add_ne_top.mpr ⟨hx, WithTop.coe_ne_top⟩
  have hNext : Measurable[hπ.measurableSpace] next :=
    hW.measurable_ordinaryRestartEndpointState hσ hb hCausal.1 hStrict hCausal.2.1
      (fun q x x' r hp hd => (hCausal.2.2 q x x' r hp hd).2)
  have hSection (s : RestartState S ϰ a ε δ γ₀) :
      ∀ᵐ x ∂(P.map (testedWienerPath W)), (s, x) ∈ E :=
    (ae_map_iff hW.measurable_testedWienerPath.aemeasurable
      (hEm.preimage measurable_prodMk_left)).2 (hFull P 𝓕 W hW s)
  have hStopped : ∀ᵐ x ∂P, restartInput W σ b x ∈ E :=
    hW.ae_ordinaryRestart_mem_of_ae_ae hσ hFinite hb hEm (Eventually.of_forall hSection)
  filter_upwards [hStopped, hRemainder σ hσ hFinite b hb, hRemainder π hπ hπFinite next hNext]
    with x hx hFirst hSecond
  let p := adjacentSlabs W σ b M x
  have hPrep₁ := hPrep p.first.1
  have hPrep₂ := hPrep p.second.1
  have hRegular : RegularNoisePath (shiftNoise W σ x) :=
    ⟨hW.isDistribution_shiftNoise σ x, hW.continuous_shiftNoise σ x⟩
  obtain ⟨_, _, _, _, _, _, hEndpoint, _⟩ := hPath (b x) (shiftNoise W σ x) hRegular hx
  dsimp only at hFirst hSecond
  rw [hPlan] at hFirst hSecond
  obtain ⟨hτ, hτCap, _, _, hClosed₁, hRem⟩ := hFirst
  obtain ⟨ht, htCap, _, _, hClosed₂, _⟩ := hSecond
  have hz : p.second.1.val.1 = (M.path p.first).state (M.duration p.first) := hEndpoint
  have hBasic := hAdjacent δ hδ (b₁ := p.first.1) (b₂ := p.second.1) hτ hτCap
    hPrep₁.1 hPrep₂.1 hPrep₁.2.1 hPrep₂.2.1 hPrep₁.2.2 hPrep₂.2.2 hClosed₁ hz
    (hRem _ le_rfl hβRoom)
  have hRemAt (β : ℝ) (hβ : 2 * deltaLossOf ϰ ≤ β) (hβ' : β < 1 - lambdaOf ϰ) :
      RemainderAtSplit S ϰ ε δ γ₀ (Krem β) (M.duration p.first) β p.second.1.val.1
        ((M.path p.first).U (M.duration p.first)) ((M.path p.first).Z (M.duration p.first)) := by
    rw [hz]
    exact hRem β hβ hβ' _ ⟨NNReal.coe_pos.mpr hτ, le_rfl⟩
  have hStep := hEnergy δ hδ (z₂ := p.second.1.val.1) (L := p.second.1.val.2)
    p.second.1.property hτ ht htCap hPrep₂.1 hPrep₂.2.1 hPrep₂.2.2 hClosed₂ hBasic hRemAt
  dsimp only
  rw [hPlan]
  exact ⟨hPrep₁.2.1, hPrep₂.2.1, packetBasicBounds_mono_internal (le_max_left ..) hBasic,
    packetStepEnergyBounds_mono_internal (M.duration p.second).coe_nonneg (le_max_right ..) hStep⟩

end YangMillsGlobal
