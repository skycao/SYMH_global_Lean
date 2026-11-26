module

public import YangMillsGlobal.Global.ModifiedContracts

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatPropagation
import YangMillsGlobal.Frozen.Renorm.MollifierClassNonempty
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Global.InitialClassHorizon
import YangMillsGlobal.Global.ModifiedAdjacentBasic
import YangMillsGlobal.Global.ModifiedCompletedMoments
import YangMillsGlobal.Global.ModifiedEnergyExpansion
import YangMillsGlobal.Global.ModifiedIterationExists
import YangMillsGlobal.Global.ModifiedRareEvents
import YangMillsGlobal.Global.ModifiedRemainder
import YangMillsGlobal.Global.ModifiedShortenedMoments
import YangMillsGlobal.Global.ModifiedTransferExpansion
import YangMillsGlobal.Global.OrdinaryAdjacentBasic
import YangMillsGlobal.Global.OrdinaryCertificateClosure
import YangMillsGlobal.Global.OrdinaryCloseAndSelectFive
import YangMillsGlobal.Global.OrdinaryCloseAndSelectTwo
import YangMillsGlobal.Global.OrdinaryForecastMajorantThree
import YangMillsGlobal.Global.OrdinaryLifetimeAtThree
import YangMillsGlobal.Global.OrdinaryPacketC7
import YangMillsGlobal.Global.OrdinaryRemainderUniform
import YangMillsGlobal.Global.OrdinaryRestartMeasurability
import YangMillsGlobal.Global.OrdinaryStepEnergyTwo
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.Probability.CondLExp
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.RoughBackgroundRestartIdentification

/-! # The common step estimates of the modified iteration -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal.Modified

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "State" => RestartState

/-- Internal (#98; J13). The uniform C3 conclusion at a fixed cap and tail coefficient. -/
@[expose] def StepLifetimeOn (S : YMHSetting n 𝔤 V) (χ : ℝ → ℝ)
    (C₀ ϰ T₀ c : ℝ) : Prop :=
  ∀ ρ ∈ mollifierClass, ∀ (a ε δ γ₀ : ℝ), 0 < ε → 0 < δ →
  ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous] (W : Ω → ℝ → TestDual Noise),
    IsCylindricalWiener 𝓕 P W → (∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N) →
    ∀ (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime 𝓕 σ),
      (∀ᵐ x ∂P, σ x ≠ ⊤) → ∀ b : Ω → State S ϰ a ε δ γ₀, Measurable[hσ.measurableSpace] b →
      let T := stateCap S ϰ a ε δ γ₀ ∘ b
      (∀ x, (T x : ℝ) ∈ Ioc 0 T₀) →
      ∀ (d : Ω → Prepared S) (Bext : Ω → ℝ → Torus2 → Conn),
        (∀ x, IsCapPreparation S C₀ ϰ (T x) (b x).val.1 (d x) (Bext x)) →
        (letI : MeasurableSpace Ω := hσ.measurableSpace
         MeasurablePreparation S d Bext) →
        LifetimeAtConclusion χ ρ c P W σ hσ b d Bext

/-- Internal (#98; J13). Select the ordinary tail coefficient from the uniform C3 row
at the fixed dyadic cutoff and exponents, before the mollifier and cap parameter. -/
@[expose] noncomputable def stepLifetimeCoefficient (S : YMHSetting n 𝔤 V) (χ : ℝ → ℝ)
    (C₀ ϰ : ℝ) : ℝ := by
  classical
  exact if h : ∃ c > (0 : ℝ), ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128),
      StepLifetimeOn.{uLaw} S χ C₀ ϰ T₀ c then h.choose else 1

private theorem eventually_stepLifetime (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
      ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128), 0 < stepLifetimeCoefficient.{uLaw} S χ C₀ ϰ ∧
        StepLifetimeOn.{uLaw} S χ C₀ ϰ T₀ (stepLifetimeCoefficient.{uLaw} S χ C₀ ϰ) := by
  filter_upwards [universalLifetimeAtSmallCap_internal_thm.{uLaw} S χ hχ] with C₀ hTail
  filter_upwards [hTail] with ϰ hTail
  obtain ⟨T₀, hT₀, c, hc, hTail⟩ := hTail
  classical
  have h : ∃ c > (0 : ℝ), ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128),
      StepLifetimeOn.{uLaw} S χ C₀ ϰ T₀ c := ⟨c, hc, T₀, hT₀, hTail⟩
  obtain ⟨hc, T₀, hT₀, hTail⟩ := h.choose_spec
  exact ⟨T₀, hT₀, by simpa only [stepLifetimeCoefficient, dite_eq_left h] using hc,
    by simpa only [stepLifetimeCoefficient, dite_eq_left h] using hTail⟩

private theorem stepLifetimeAt_of_ordinaryMapData
    {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ C₀ Krough T₀ c : ℝ} {χ ρ : ℝ → ℝ}
    {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients}
    {E : Set (Input S ϰ a ε δ γ₀)}
    {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] {W : Ω → ℝ → TestDual Noise}
    (hTail : StepLifetimeOn.{uLaw} S χ C₀ ϰ T₀ c) (hε : ε ∈ Ioc 0 T₀) (hδ : 0 < δ)
    (hρ : ρ ∈ mollifierClass) (hOrd : OrdinaryMapData.{uLaw} D k χ ρ C₀ Krough E)
    (hW : IsCylindricalWiener 𝓕 P W) (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N)
    (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime 𝓕 σ) (hFinite : ∀ᵐ x ∂P, σ x ≠ ⊤)
    (b : Ω → State S ϰ a ε δ γ₀) (hb : Measurable[hσ.measurableSpace] b) :
    LifetimeAtConclusion χ ρ c P W σ hσ b (D.base.plan ∘ b) (D.base.continuation ∘ b) := by
  have hMeas := hOrd.1
  have hData := hOrd.2.2.2.1
  have hCap (x : Ω) := ordinaryRestart_preparedCap_range_internal hε (b x) (hData (b x)).1.1
  apply hTail ρ hρ a ε δ γ₀ hε.1 hδ P 𝓕 W hW hNull σ hσ hFinite b hb hCap
    (D.base.plan ∘ b) (D.base.continuation ∘ b) (fun x => (hData (b x)).1)
  let : MeasurableSpace Ω := hσ.measurableSpace
  have hProd {X : Type} [MeasurableSpace X] : Measurable (fun q : Ω × X => (b q.1, q.2)) :=
    (hb.comp measurable_fst).prodMk measurable_snd
  exact ⟨fun φ => ⟨(hMeas.1 φ).1.comp hb, (hMeas.1 φ).2.comp hb⟩,
    fun F hF => (hMeas.2.1 F hF).comp hProd, hMeas.2.2.1.comp hProd,
    hMeas.2.2.2.1.comp hProd, hMeas.2.2.2.2.1.comp hProd,
    fun F hF => (hMeas.2.2.2.2.2.1 F hF).comp hProd, hMeas.2.2.2.2.2.2.comp hProd⟩

section Moments

variable {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ C₀ Krough : ℝ}
  {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}
  {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}
  {χ ρ : ℝ → ℝ} {E : Set (Input S ϰ a ε δ γ₀)} {b₀ : State S ϰ a ε δ γ₀}

private theorem normPower_le_two_add_sq {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (x : ℝ≥0∞) : x ^ p ≤ 1 + x ^ (2 : ℝ) := by
  rcases le_total x 1 with hx | hx
  · exact ((ENNReal.rpow_le_rpow hx (zero_le_one.trans hp)).trans_eq (ENNReal.one_rpow p)).trans
      le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le hx hp₂).trans le_add_self

private theorem combinedMoments {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}
    (hOrd : OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E)
    (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R) (hW : IsCylindricalWiener 𝓕 P W)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N)
    (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    (hε : ε ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ))) (hδ : 0 < δ)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    {C : ℝ} {Cshort : ℝ → ℝ}
    (hCompleted : CompletedAt D k R P W C) (hShort : ShortenedAt D k R P W Cshort) :
    ModifiedMomentsAt D k R P W
      (fun p => (C * Real.sqrt (max 2 p)) ^ (max 2 p) + 2 + Cshort p) := by
  unfold ModifiedMomentsAt
  intro p hp
  obtain ⟨hCshort, hShort⟩ := hShort p hp
  let q := max 2 p
  let K := (C * Real.sqrt q) ^ q
  have hK : 0 ≤ K := Real.rpow_nonneg (mul_nonneg hCompleted.1.le (Real.sqrt_nonneg _)) _
  refine ⟨by dsimp only [q, K] at hK ⊢; linarith, fun m => ?_⟩
  let j := m + 1
  let A := R.whole D W j
  let F (r : ℝ) := endpointNormPowerSum D k R W r m
  have hGH : R.G m ≤ R.H D k W j := (hRun.2.1 m).1
  have hH : R.H D k W j ≤ mΩ := (hRun.2.1 m).2.1
  obtain ⟨hFq, hBound⟩ := hCompleted.2 m q (le_max_left _ _)
  obtain ⟨hFS, hBoundS⟩ := hShort m
  have hAtG : condLExp (R.G m) P (A.indicator (F q)) ≤ᵐ[P] fun _ => ENNReal.ofReal K := by
    refine (condLExp_condLExp_of_le hGH hH _).symm.le.trans ?_
    rw [← condLExp_const (R.G.le m) P (ENNReal.ofReal K)]
    exact condLExp_mono hBound
  have hWhole : MeasurableSet[mΩ] A := measurableSet_eq_fun
    ((hRun.1.2.2.2.1 m).2.2.2.1.mono (R.G.le j) le_rfl)
    ((hRun.1.2.2.2.1 m).2.1.mono (R.G.le m) le_rfl)
  have hLow : AEMeasurable (A.indicator (F p)) P ∧
      condLExp (R.G m) P (A.indicator (F p)) ≤ᵐ[P] fun _ => ENNReal.ofReal (K + 2) := by
    by_cases hq : 2 ≤ p
    · have he : q = p := max_eq_right hq
      refine ⟨he ▸ hFq, ?_⟩
      have hAtG' : condLExp (R.G m) P (A.indicator (F p)) ≤ᵐ[P] fun _ => ENNReal.ofReal K :=
        he ▸ hAtG
      exact hAtG'.mono fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal (by linarith))
    · obtain ⟨NA, NH, hNA, hNH, hId, _⟩ :=
        exists_completed_tested_norm_kernels_internal hOrd hκ hκ' hε hδ hχ hρ hW
          hRun.1 hNull hRun.2.1 m
      let obs (x : Ω) :=
        (x, testedConnectionPath (shiftNoise W (R.plannedMidpoint D k m)) x,
          testedHiggsPath (shiftNoise W (R.t m)) x)
      let J : Ω × TestedWienerPath Conn × TestedWienerPath V → ℝ≥0∞ :=
        fun y => NA y ^ p + NH y ^ p
      have hJ : Measurable[(R.H D k W j).prod inferInstance] J :=
        (hNA.pow_const p).add (hNH.pow_const p)
      have hMeas : Measurable[mΩ] (fun x => NA (obs x) ^ p + NH (obs x) ^ p) :=
        (@condLExp_testedComponentPaths_partialHistory_internal 𝔤 V _ _ _ _ _ _
          Ω mΩ P _ 𝓕 W hW (R.t m) (R.stop m) (clock_ne_top hRun.1 m)
          (plannedHalf D k ∘ R.state m) (hRun.1.2.2.2.1 m).2.2.1 Ω (R.H D k W j)
          id measurable_id J hJ).1
      refine ⟨(hMeas.indicator hWhole).aemeasurable.congr ?_, ?_⟩
      · filter_upwards [hId p] with x hx
        by_cases ha : x ∈ A
        · simpa only [indicator_of_mem ha] using (hx ha).symm
        · simp only [indicator_of_notMem ha]
      have he : q = 2 := max_eq_left (le_of_not_ge hq)
      have hLe : A.indicator (F p) ≤ᵐ[P]
          (fun _ => (2 : ℝ≥0∞)) + A.indicator (F q) := by
        filter_upwards [hId p, hId q] with x hpId hqId
        by_cases ha : x ∈ A
        · simp only [Pi.add_apply, indicator_of_mem ha]
          have hpEq : F p x = NA (obs x) ^ p + NH (obs x) ^ p := hpId ha
          have hqEq : F q x = NA (obs x) ^ q + NH (obs x) ^ q := hqId ha
          rw [hpEq, hqEq, he]
          have h := add_le_add (normPower_le_two_add_sq hp (le_of_not_ge hq) (NA (obs x)))
            (normPower_le_two_add_sq hp (le_of_not_ge hq) (NH (obs x)))
          exact h.trans_eq (by rw [← (one_add_one_eq_two : (1 : ℝ≥0∞) + 1 = 2)]; ac_rfl)
        · simp only [Pi.add_apply, indicator_of_notMem ha, zero_le]
      refine (condLExp_mono hLe).trans
        ((condLExp_add_left (mΩ := R.G m) (P := P) (A.indicator (F q))
          aemeasurable_const).le.trans ?_)
      rw [condLExp_const (R.G.le m) P 2]
      filter_upwards [hAtG] with x hx
      rw [ENNReal.ofReal_add hK (by norm_num), add_comm (ENNReal.ofReal K), ENNReal.ofReal_ofNat]
      exact add_le_add_right hx _
  have hDecomp : A.indicator (F p) + Aᶜ.indicator (F p) = F p := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  change AEMeasurable (F p) P ∧
    condLExp (R.G m) P (F p) ≤ᵐ[P] fun _ => ENNReal.ofReal (K + 2 + Cshort p)
  rw [← hDecomp]
  refine ⟨hLow.1.add hFS,
    (condLExp_add_left (mΩ := R.G m) (Aᶜ.indicator (F p)) hLow.1).le.trans ?_⟩
  filter_upwards [hLow.2, hBoundS] with x hx hy
  rw [ENNReal.ofReal_add (by linarith : 0 ≤ K + 2) hCshort.le]
  exact add_le_add hx hy

private theorem inverseMomentsOfLifetime (c p : ℝ) (hc : 0 < c) (hp : 1 ≤ p)
    (hℓ : 0 < lambda1Of ϰ) :
    ∃ K ≥ (0 : ℝ), ∀ {a ε δ γ₀ : ℝ} {χ ρ : ℝ → ℝ}
      {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {𝓕 : Filtration ℝ≥0 mΩ} {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients}
      {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕} {W : Ω → ℝ → TestDual Noise}
      {b₀ : State S ϰ a ε δ γ₀},
    RunData D k χ ρ P 𝓕 W b₀ R → ∀ m : ℕ, (∀ x, R.T (m + 1) x ≤ 1) →
    LifetimeAtConclusion χ ρ c P W (R.t m) (R.stop m) (R.state m)
      (D.base.plan ∘ R.state m) (D.base.continuation ∘ R.state m) →
    Measurable[mΩ] (R.τNN D W (m + 1)) ∧
    (condLExp (R.G m) P (fun x => ENNReal.ofReal (R.τ D W (m + 1) x ^ (-p))) ≤ᵐ[P]
      fun x => ENNReal.ofReal (R.T (m + 1) x ^ (-p) +
        p / (lambda1Of ϰ * c ^ (1 + p / lambda1Of ϰ)) * Real.Gamma (p / lambda1Of ϰ))) ∧
    condLExp (R.G m) P ((R.whole D W (m + 1))ᶜ.indicator
      (fun x => ENNReal.ofReal (R.τ D W (m + 1) x ^ (-p)))) ≤ᵐ[P] fun _ => ENNReal.ofReal K := by
  have hp₀ := zero_lt_one.trans_le hp
  obtain ⟨K, hK, hMoment⟩ := inverseTail_moments_internal c (lambda1Of ϰ) p hc hℓ hp₀
  refine ⟨K, hK, ?_⟩
  intro a ε δ γ₀ χ ρ Ω mΩ P hProb 𝓕 D k R W b₀ hRun m hCap hLife
  let T := R.T (m + 1)
  let τ := R.τ D W (m + 1)
  have hG : (R.G m) ≤ mΩ := R.G.le m
  have hTN : Measurable[R.G m] (R.TNN (m + 1)) := (hRun.2.2.2.1 m).2.1
  have hTm : Measurable[R.G m, borel ℝ] T := hTN.coe_nnreal_real
  have hτm : Measurable[mΩ] (R.τNN D W (m + 1)) :=
    ((hRun.2.2.2.1 m).2.2.2.1).mono (R.G.le _) le_rfl
  have hPos : ∀ᵐ x ∂P, 0 < R.τNN D W (m + 1) x ∧ R.τNN D W (m + 1) x ≤ R.TNN (m + 1) x :=
    (hRun.2.2.2.2 m).mono fun _ hx => ⟨hx.1, hx.2.1⟩
  have hTail (s : Ω → ℝ) (hs : Measurable[R.G m, borel ℝ] s)
      (hTs : ∀ᵐ x ∂P, (T x)⁻¹ ≤ s x) :
      condLExp (R.G m) P ({x | R.τNN D W (m + 1) x < Real.toNNReal (s x)⁻¹}.indicator
        (1 : Ω → ℝ≥0∞)) ≤ᵐ[P]
          fun x => ENNReal.ofReal (c⁻¹ * Real.exp (-c * (s x) ^ lambda1Of ϰ)) := by
    refine (condLExp_congr_ae (mΩ := (R.G m)) ?_).le.trans (hLife.2.2.2.2 s hs hTs)
    filter_upwards [hRun.2.2.2.2 m] with x hx
    simp only [indicator_apply, mem_ofPred_eq, hx.2.2.1, Function.comp_apply, Pi.one_apply]
    rfl
  refine ⟨hτm, inverseMoment_layerCake_internal P (R.G m) (R.TNN (m + 1)) (R.τNN D W (m + 1))
    c (lambda1Of ϰ) hG hTN hτm hc hℓ hPos hTail p hp, ?_⟩
  have hPosReal : ∀ᵐ x ∂P, 0 < τ x ∧ τ x ≤ T x ∧ T x ≤ 1 :=
    hPos.mono fun x hx => ⟨NNReal.coe_pos.mpr hx.1, NNReal.coe_le_coe.mpr hx.2, hCap x⟩
  have hFixed (u : ℝ) (hu : 0 < u) : ∀ᵐ x ∂P, u ≤ T x →
      condLExp (R.G m) P ({y | τ y < u}.indicator (fun _ => 1)) x ≤
        ENNReal.ofReal (c⁻¹ * Real.exp (-c * u ^ (-lambda1Of ϰ))) := by
    let A : Set Ω := {x | u ≤ T x}
    let s (x : Ω) := max (T x)⁻¹ u⁻¹
    let I : Ω → ℝ≥0∞ := {y | τ y < u}.indicator 1
    let J : Ω → ℝ≥0∞ := {y | R.τNN D W (m + 1) y < Real.toNNReal (s y)⁻¹}.indicator 1
    have hs : Measurable[R.G m, borel ℝ] s := hTm.inv.max measurable_const
    have hA : MeasurableSet[R.G m] A := measurableSet_le measurable_const hTm
    have hAt {x : Ω} (hx : x ∈ A) : s x = u⁻¹ :=
      max_eq_right ((inv_le_inv₀ (hu.trans_le hx) hu).2 hx)
    have hEq : A.indicator I = A.indicator J := by
      ext x
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx, indicator_of_mem hx]
        simp only [I, J, indicator_apply, mem_ofPred_eq, hAt hx, inv_inv, ← NNReal.coe_lt_coe,
          Real.coe_toNNReal _ hu.le, τ, ModifiedRun.τ]
      · simp only [indicator_of_notMem hx]
    have hI : AEMeasurable I P := (measurable_const.indicator
      (measurableSet_lt hτm.coe_nnreal_real measurable_const)).aemeasurable
    have hJ : AEMeasurable J P := (measurable_const.indicator (measurableSet_lt hτm
      (continuous_real_toNNReal.measurable.comp (hs.mono hG le_rfl).inv))).aemeasurable
    have hPull (F : Ω → ℝ≥0∞) (hF : AEMeasurable F P) :
        condLExp (R.G m) P (A.indicator F) =ᵐ[P] A.indicator (condLExp (R.G m) P F) := by
      have hmul (f : Ω → ℝ≥0∞) : (fun x => A.indicator 1 x * f x) = A.indicator f := by
        ext x
        by_cases hx : x ∈ A <;> simp [hx]
      rw [← hmul F, ← hmul (condLExp (R.G m) P F)]
      exact condLExp_mul_of_measurable_left hG
        ((measurable_const : Measurable[R.G m] (1 : Ω → ℝ≥0∞)).indicator hA) hF
    have hCond := (hPull I hI).symm.trans (hEq ▸ hPull J hJ)
    have hh := hTail s hs (ae_of_all _ fun x => le_max_left _ _)
    filter_upwards [hh, hCond] with x h hx hux
    have hax : x ∈ A := hux
    rw [indicator_of_mem hax, indicator_of_mem hax] at hx
    change condLExp (R.G m) P I x ≤ _
    rw [hx]
    change condLExp (R.G m) P J x ≤ ENNReal.ofReal (c⁻¹ * Real.exp (-c * s x ^ lambda1Of ϰ)) at h
    simpa only [hAt hax, Real.inv_rpow hu.le, Real.rpow_neg hu.le] using h
  have hShort :=
    (hMoment P ⟨(R.G m), hG⟩ τ T hτm.coe_nnreal_real.aemeasurable hTm hPosReal hFixed).2
  refine (condLExp_congr_ae (mΩ := (R.G m)) ?_).le.trans hShort
  filter_upwards [hPosReal] with x hx
  change (R.whole D W (m + 1))ᶜ.indicator (fun y => ENNReal.ofReal (τ y ^ (-p))) x =
    ENNReal.ofReal ({y | τ y < T y}.indicator (fun y => τ y ^ (-(1 : ℝ))) x) ^ p
  by_cases hlt : τ x < T x
  · have hs : x ∈ (R.whole D W (m + 1))ᶜ := fun he => hlt.ne (congrArg NNReal.toReal he)
    rw [indicator_of_mem hs, indicator_of_mem (show x ∈ {y | τ y < T y} from hlt),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hx.1.le _) hp₀.le,
      ← Real.rpow_mul hx.1.le, neg_one_mul]
  · have hfull : x ∈ R.whole D W (m + 1) :=
      NNReal.coe_injective (le_antisymm hx.2.1 (le_of_not_gt hlt))
    rw [indicator_of_notMem (not_not_intro hfull), indicator_of_notMem hlt,
      ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp₀]

end Moments

/-- Internal (#100; C6). The scalar replacement exponent is in the Young range under the
packet's small-parameter choices. -/
private theorem packetHiggsParameters :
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

private theorem packetDecrease_le (S : YMHSetting n 𝔤 V)
    {r γ₁ c₄ cᵣ c₄' cᵣ' t : ℝ} (ht : 0 ≤ t) (h₄ : c₄ ≤ c₄') (hᵣ : cᵣ ≤ cᵣ')
    (B A : ℝ → Torus2 → Conn) (H : Torus2 → V) (h : ℝ → Torus2 → V) :
    deterministicDecrease S r γ₁ c₄ cᵣ t B A H h ≤
      deterministicDecrease S r γ₁ c₄' cᵣ' t B A H h := by
  unfold deterministicDecrease
  refine add_le_add (add_le_add_right ?_ _) ?_
  · split
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hᵣ (by positivity)) ht
    · exact le_rfl
  · split
    · exact max_le_max le_rfl
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₄ (by positivity)) ht)
    · exact le_rfl

-- Use the existing C6 midpoint inequality at its original coefficients. The absolute
-- replacement estimate is reapplied at the selected coefficients, using its two summands.
private theorem ordinaryEnergyInCoefficientRanges (S : YMHSetting n 𝔤 V) :
    ∀ χ ∈ dyadicCutoffClass, ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2,
    ∀ᶠ γ₁ : ℝ in 𝓝[>] 4, ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ c₄max > (0 : ℝ), ∃ cᵣmax > (0 : ℝ), ∀ Krough > (0 : ℝ),
    ∃ KmidMin > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
    ∀ ε ∈ Ioc 0 ε₀, ∀ ρ ∈ mollifierClass, ∀ (Cbasic δ₀ : ℝ) (Krem : ℝ → ℝ),
    0 < Cbasic → 0 < δ₀ → (∀ β, 0 < Krem β) → 4 < γ₁ →
    ∀ c₄ ∈ Ioc 0 c₄max, ∀ cᵣ ∈ Ioc 0 cᵣmax, ∀ Kmid ≥ KmidMin,
    ∃ C > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀,
    ∀ {z : Split 𝔤 V} {L : ℕ} {d : Prepared S} {Bext : ℝ → Torus2 → Conn}
      {w : ℝ → TestDual Noise} {u : StepPath S} {τ t : ℝ≥0}
      {U : TestDual Conn} {Z : TestDual V},
    let T := capOf S ε δ (rOf ϰ) γ₀ z.Aplus z.Hplus L
    IsLAdmissible S ϰ a ε δ γ₀ L z → 0 < τ → 0 < t → t ≤ T →
    IsCapPreparation S C₀ ϰ T z d Bext →
    PreparedSlabBounds S C₀ ϰ a γ₀ T z d →
    HasIterationWitness S C₀ ϰ a Krough T z d →
    IsClosedStep S ϰ t χ ρ d w u →
    OrdinaryBasicBounds S ϰ a ε δ γ₀ Cbasic T τ L d z U Z →
    (∀ β, 2 * deltaLossOf ϰ ≤ β → β < 1 - lambdaOf ϰ →
      RemainderAtSplit S ϰ ε δ γ₀ (Krem β) τ β z U Z) →
    StepEnergyBounds S ϰ γ₁ c₄ cᵣ Kmid C t d z (u.state t) U Z := by
  intro χ hχ
  have hEnergy := restartEnergyAndReplacement_internal_thm S χ hχ
  have hMid := ordinaryStep_midEnergy_internal S
  have hCurv := ordinaryStep_curvatureReplacement_internal_thm S
  unfold ordinaryStep_curvatureReplacement_internal at hCurv
  filter_upwards [hEnergy, hMid, hCurv] with C₀ hEnergy hMid hCurv
  filter_upwards [hEnergy, hMid, hCurv, packetHiggsParameters,
    Proofs.eventually_iterationParameterBounds_internal] with γ₀ hEnergy hMid hCurv hScalar hParams
  filter_upwards [hEnergy, hMid, hCurv, hScalar, hParams] with γ₁ hEnergy hMid hCurv hScalar hParams
  filter_upwards [hEnergy, hMid, hCurv, hParams] with a hEnergy hMid hCurv hParams
  filter_upwards [hEnergy, hMid, hCurv, hScalar, hParams]
    with ϰ hEnergy hMid hCurv hScalar hParams
  obtain ⟨hP, he, hb, hRatio, hRoom⟩ := hScalar
  obtain ⟨c₄max, h₄, cᵣmax, hᵣ, hEnergy⟩ := hEnergy
  obtain ⟨_, _, _, _, hMid⟩ := hMid
  refine ⟨c₄max, h₄, cᵣmax, hᵣ, fun Krough hKrough => ?_⟩
  obtain ⟨KmidMin, hKmidMin, eEnergy, heEnergy, hEnergy⟩ := hEnergy Krough hKrough
  obtain ⟨_, _, eMid, heMid, hMid⟩ := hMid Krough hKrough
  refine ⟨KmidMin, hKmidMin, min eEnergy eMid, lt_min heEnergy heMid.1, ?_⟩
  intro ε hε ρ hρ Cbasic δ₀ Krem hCbasic hδ₀ hKrem hγ c₄ hc₄ cᵣ hcᵣ Kmid hKmid
  have hεM := Ioc_subset_Ioc_right (min_le_right eEnergy eMid) hε
  have hε₁ := Ioc_subset_Ioc_right heMid.2 hεM
  obtain ⟨C, hC, hEnergy⟩ := hEnergy ε (Ioc_subset_Ioc_right (min_le_left _ _) hε)
    ρ hρ Cbasic δ₀ Krem hCbasic hδ₀ hKrem hγ
  obtain ⟨CF, hCF, hCurv⟩ := hCurv ε Cbasic δ₀ Krem hε₁ hCbasic hδ₀ hKrem
  let β := 2 * deltaLossOf ϰ
  obtain ⟨CH, hCH, hHiggs⟩ := ordinaryStep_higgsReplacement_internal S (a := a) hγ
    ⟨hParams.kappa_pos, hParams.kappa_lt_half⟩ hε₁ hc₄.1 hcᵣ.1 (hKmidMin.le.trans hKmid)
    hCbasic (hKrem β).le hP he ⟨hb, hRatio⟩
  refine ⟨max C (CF + CH), hC.trans_le (le_max_left _ _), ?_⟩
  intro δ hδ z L d Bext w u τ t U Z T hAdm hτ ht htT hCap hSlab hWitness hClosed hBasic hRem _
  obtain ⟨hFin, hFin', hExists, hOriginal⟩ :=
    hEnergy δ hδ hAdm hτ ht htT hCap hSlab hWitness hClosed hBasic hRem hγ
  refine ⟨hFin, hFin', hExists, fun h Hplus v vlin hTransfer => ?_⟩
  have ht' := NNReal.coe_pos.mpr ht
  have htT' := NNReal.coe_le_coe.mpr htT
  have hTε : (T : ℝ) ≤ ε := by
    dsimp only [T, capOf]
    rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]
    exact AdmissibleRestart.restartHorizon_le_eps S δ (rOf ϰ) γ₀ L hε.1.le z.Aplus z.Hplus
  obtain ⟨_, Href, vref, _, hRepRef, hTransferRef, _, hRef⟩ :=
    hMid ⟨ht'.trans_le htT', hTε.trans hεM.2⟩ hAdm.2.2.1 hCap.1 hSlab hWitness
  have hFour : eLpNorm (v.hplus t) 4 volume ≤ eLpNorm z.Hplus 4 volume := by
    obtain ⟨Aplus, _, hAplus, _, hBs, _⟩ := hCap.1
    have hFlow : IsYMFlowOn S (Icc 0 (t : ℝ)) d.Bplus := hBs.1.mono Icc_subset_Ici_self
    have hInit := Proofs.restart_isInitialClassFlow_of_smooth_slab S hParams.kappa_pos
      ⟨ht', htT'.trans (hTε.trans hε₁.2)⟩ hFlow (hBs.2.symm ▸ hAplus)
    obtain ⟨⟨_, hFlow', A, hA, _, hRep⟩, hF, hDF⟩ := hInit
    have hProp := hTransfer.2.2.1.2.1
    have hTrace : Hplus ∈ negHolderSpace (-kappaOf ϰ) := by
      obtain ⟨f, hf, heq, _⟩ := hProp.2.1
      exact heq ▸ hf.1 0 ⟨le_rfl, ht'.le⟩
    have hEq : Href = Hplus := hRepRef.testDual_eq hTransfer.2.1
    have hPropRef := isPropagationFrom_of_horizon_le htT' (hEq ▸ hTransferRef.2.1)
    have hV := (existsUnique_isCovHeatPropagation S hParams.kappa_pos hParams.kappa_lt_half
      ht' hFlow' ⟨A, hA, hRep⟩ hF hDF hTrace).2 _ _ hProp hPropRef t ⟨ht', le_rfl⟩
    exact hV ▸ (hRef t ⟨ht', htT'⟩).2
  have hF := hCurv δ hδ hAdm hτ ht htT hCap.1 hSlab hBasic hRem h Hplus v vlin hTransfer
  have hH := hHiggs hAdm hτ ht htT hCap.1 hBasic (hRem β le_rfl hRoom) h Hplus v vlin
    hTransfer hFour
  let Dec := deterministicDecrease S (rOf ϰ) γ₁ c₄ cᵣ t d.Bplus (d.B + d.C) z.Hplus h
  let term := iterationTerms S γ₁ Kmid t d.Bplus z.Hplus
  let err := (t : ℝ) ^ (-1 + kappaOf ϰ)
  have hErr : 0 ≤ err := Real.rpow_nonneg ht'.le _
  have hTerm (K : ℝ) (v : TransferRows 𝔤 V) :
      iterationTerms S γ₁ K t d.Bplus z.Hplus v =
        iterationTerms S γ₁ 0 t d.Bplus z.Hplus v +
          ordinaryStep_higgsTerm_internal γ₁ K t z.Hplus v := by
    simp only [ordinaryStep_higgsTerm_internal, lpNorm, iterationTerms, zero_mul, add_zero]
  have hReplacement : |term v - term vlin| ≤ Dec / 4 + (CF + CH) * err := by
    change |iterationTerms S γ₁ Kmid t d.Bplus z.Hplus v -
      iterationTerms S γ₁ Kmid t d.Bplus z.Hplus vlin| ≤ _
    rw [hTerm Kmid v, hTerm Kmid vlin, add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add hF hH).trans_eq (by ring))
  have hD := packetDecrease_le S (r := rOf ϰ) (γ₁ := γ₁) ht'.le hc₄.2 hcᵣ.2
    d.Bplus (d.B + d.C) z.Hplus h
  have hK : iterationTerms S γ₁ KmidMin t d.Bplus z.Hplus v ≤ term v := by
    change _ ≤ iterationTerms S γ₁ Kmid t d.Bplus z.Hplus v
    unfold iterationTerms
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKmid (Real.rpow_nonneg ENNReal.toReal_nonneg _))
      (abs_nonneg _)) _
  have hOld := (hOriginal h Hplus v vlin hTransfer).1
  dsimp only at hOld ⊢
  have hError₁ := mul_le_mul_of_nonneg_right (le_max_left C (CF + CH)) hErr
  have hError₂ := mul_le_mul_of_nonneg_right (le_max_right C (CF + CH)) hErr
  have hMidpoint :
      (covEnergy S (rOf ϰ) γ₁ 3 (u.state t).Aplus (u.state t).Hplus).toReal ≤
        (covEnergy S (rOf ϰ) γ₁ 3 z.Aplus z.Hplus).toReal - Dec / 2 +
          max C (CF + CH) * err + term v := by
    dsimp only [Dec, err, term] at *
    linarith only [hOld, hD, hK, hError₁]
  have hBias := (le_abs_self _).trans hReplacement
  dsimp only [Dec, err, term] at hMidpoint hBias hReplacement hError₂
  exact ⟨hMidpoint, by linarith only [hReplacement, hError₂],
    by linarith only [hMidpoint, hBias, hError₂]⟩

private theorem forModifiedRuns_prod {S : YMHSetting n 𝔤 V} {A B : Type}
    {Q₁ : _} {Q₂ : _}
    (h₁ : ForModifiedRuns.{uLaw} S A Q₁) (h₂ : ForModifiedRuns.{uLaw} S B Q₂) :
    ForModifiedRuns.{uLaw} S (A × B)
      (fun C₀ χ ρ b L₀ z {_ _ _ _ _ _} [_] 𝓕 D k R P W =>
        Q₁ C₀ χ ρ b.1 L₀ z 𝓕 D k R P W ∧ Q₂ C₀ χ ρ b.2 L₀ z 𝓕 D k R P W) := by
  intro χ hχ
  filter_upwards [h₁ χ hχ, h₂ χ hχ] with C₀ h₁ h₂
  filter_upwards [h₁, h₂] with γ₀ h₁ h₂
  filter_upwards [h₁, h₂] with γ₁ h₁ h₂
  filter_upwards [h₁, h₂] with a h₁ h₂
  filter_upwards [h₁, h₂] with ϰ h₁ h₂
  obtain ⟨c₄₁, cᵣ₁, hc₄₁, hcᵣ₁, h₁⟩ := h₁
  obtain ⟨c₄₂, cᵣ₂, hc₄₂, hcᵣ₂, h₂⟩ := h₂
  refine ⟨min c₄₁ c₄₂, min cᵣ₁ cᵣ₂, lt_min hc₄₁ hc₄₂, lt_min hcᵣ₁ hcᵣ₂, ?_⟩
  intro c₄ hc₄ cᵣ hcᵣ Krough hKrough
  obtain ⟨K₁, hK₁, h₁⟩ := h₁ c₄ (Ioc_subset_Ioc_right (min_le_left _ _) hc₄)
    cᵣ (Ioc_subset_Ioc_right (min_le_left _ _) hcᵣ) Krough hKrough
  obtain ⟨K₂, hK₂, h₂⟩ := h₂ c₄ (Ioc_subset_Ioc_right (min_le_right _ _) hc₄)
    cᵣ (Ioc_subset_Ioc_right (min_le_right _ _) hcᵣ) Krough hKrough
  refine ⟨max K₁ K₂, hK₁.trans_le (le_max_left _ _), fun Kmid hKmid => ?_⟩
  obtain ⟨e₁, he₁, h₁⟩ := h₁ Kmid ((le_max_left _ _).trans hKmid)
  obtain ⟨e₂, he₂, h₂⟩ := h₂ Kmid ((le_max_right _ _).trans hKmid)
  refine ⟨min e₁ e₂, ⟨lt_min he₁.1 he₂.1, (min_le_left _ _).trans he₁.2⟩, fun ε hε => ?_⟩
  obtain ⟨C₁, hC₁, h₁⟩ := h₁ ε (Ioc_subset_Ioc_right (min_le_left _ _) hε)
  obtain ⟨C₂, _, h₂⟩ := h₂ ε (Ioc_subset_Ioc_right (min_le_right _ _) hε)
  refine ⟨max C₁ C₂, hC₁.trans_le (le_max_left _ _), fun Cchange hCchange => ?_⟩
  obtain ⟨d₁, hd₁, h₁⟩ := h₁ Cchange ((le_max_left _ _).trans hCchange)
  obtain ⟨d₂, hd₂, h₂⟩ := h₂ Cchange ((le_max_right _ _).trans hCchange)
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, fun ρ hρ => ?_⟩
  obtain ⟨b₁, h₁⟩ := h₁ ρ hρ
  obtain ⟨b₂, h₂⟩ := h₂ ρ hρ
  refine ⟨(b₁, b₂), ?_⟩
  intro δ hδ D E hOrd Ω mΩ P hProb 𝓕 hRight W hW hNull L₀ hL₀ z hz hAz hHz R hRun
  exact ⟨h₁ δ (Ioc_subset_Ioc_right (min_le_left _ _) hδ) D E hOrd P 𝓕 W
    hW hNull L₀ hL₀ z hz hAz hHz R hRun,
    h₂ δ (Ioc_subset_Ioc_right (min_le_right _ _) hδ) D E hOrd P 𝓕 W
      hW hNull L₀ hL₀ z hz hAz hHz R hRun⟩

private theorem ordinaryMean_mono {S : YMHSetting n 𝔤 V}
    {ϰ a ε δ γ₀ γ₁ K C C' : ℝ} {Ω : Type uLaw} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}
    {M : RestartMaps S ϰ a ε δ γ₀} (hC : C ≤ C')
    (hMean : expectationOneStepAt_candidate γ₁ K C P 𝓕 W M) :
    expectationOneStepAt_candidate γ₁ K C' P 𝓕 W M := by
  intro hγ σ hσ hFinite b hb
  obtain ⟨hSet, hTime, X, hX, hId, hTrim, hBound, hInt⟩ := hMean hγ σ hσ hFinite b hb
  refine ⟨hSet, hTime, X, hX, hId, hTrim, ?_, fun h => ?_⟩
  · exact hBound.mono fun x hx => ⟨hx.1, hx.2.1,
      hx.2.2.trans (mul_le_mul_of_nonneg_right hC (inv_nonneg.mpr (NNReal.coe_nonneg _)))⟩
  · exact (hInt h).mono fun x hx =>
      hx.trans (mul_le_mul_of_nonneg_right hC (inv_nonneg.mpr (NNReal.coe_nonneg _)))

private theorem stepEnergyBounds_mono_error {S : YMHSetting n 𝔤 V}
    {ϰ γ₁ c₄ cᵣ Kmid C C' t : ℝ} {d : Prepared S} {z zd : Split 𝔤 V}
    {U : TestDual Conn} {Z : TestDual V} (ht : 0 ≤ t) (hC : C ≤ C')
    (h : StepEnergyBounds S ϰ γ₁ c₄ cᵣ Kmid C t d z zd U Z) :
    StepEnergyBounds S ϰ γ₁ c₄ cᵣ Kmid C' t d z zd U Z := by
  intro hγ
  obtain ⟨hFin, hFin', hExists, hRows⟩ := h hγ
  refine ⟨hFin, hFin', hExists, fun h Hplus v vlin hTransfer => ?_⟩
  obtain ⟨hMid, hReplace, hFinal⟩ := hRows h Hplus v vlin hTransfer
  have hError := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg ht (-1 + kappaOf ϰ))
  dsimp only at hMid hReplace hFinal ⊢
  exact ⟨by linarith only [hMid, hError], by linarith only [hReplace, hError],
    by linarith only [hFinal, hError]⟩

/-- Internal (#98; J13). The step estimates hold on every lawful run in the common
parameter ranges, with the ordinary C3 coefficient fixed before the mollifier and δ. -/
theorem stepEstimates_forModifiedRuns_internal (S : YMHSetting n 𝔤 V) :
    ForModifiedRuns.{uLaw} S StepBounds
      (fun C₀ χ _ B _ _ {ϰ _ _ _ _ _} [_] _ D k R P W =>
        StepEstimatesAt D k R P W (stepLifetimeCoefficient.{uLaw} S χ C₀ ϰ) C₀ B) := by
  classical
  intro χ hχ
  have hTransfer := transferExpansionGoal_internal_thm.{uLaw, _, _} S
  have hRemainder := modifiedRemainderGoal_internal_thm.{uLaw, _, _} S
  have hBasic := modifiedBasicGoal_internal_thm.{uLaw, _, _} S
  have hExpansion := modifiedExpansionGoal_internal_thm.{uLaw, _, _} S
  have hCompleted := modifiedCompletedGoal_internal_thm.{uLaw, _, _} S
  have hShortened := modifiedShortenedGoal_internal_thm.{uLaw, _, _} S
  have hRare := modifiedRareGoal_internal_thm.{uLaw, _, _} S
  unfold transferExpansionGoal at hTransfer
  unfold modifiedRemainderGoal at hRemainder
  unfold modifiedBasicGoal at hBasic
  unfold modifiedExpansionGoal at hExpansion
  unfold modifiedCompletedGoal at hCompleted
  unfold modifiedShortenedGoal at hShortened
  unfold modifiedRareGoal at hRare
  have hRows := forModifiedRuns_prod hTransfer
    (forModifiedRuns_prod hRemainder (forModifiedRuns_prod hBasic
      (forModifiedRuns_prod hExpansion (forModifiedRuns_prod hCompleted
        (forModifiedRuns_prod hShortened hRare)))))
  filter_upwards [hRows χ hχ, eventually_stepLifetime.{uLaw} S hχ] with C₀ hRows hTail
  filter_upwards [hRows, inverseCap_internal S, Proofs.eventually_iterationParameterBounds_internal]
    with γ₀ hRows hInverse hParams
  filter_upwards [hRows, hInverse, hParams] with γ₁ hRows hInverse hParams
  filter_upwards [hRows, hInverse, hParams] with a hRows hInverse hParams
  filter_upwards [hRows, hInverse, hParams, hTail] with ϰ hRows hInverse hParams hTail
  obtain ⟨T₀, hT₀, hc, hTail⟩ := hTail
  obtain ⟨c₄max, cᵣmax, hc₄max, hcᵣmax, hRows⟩ := hRows
  refine ⟨c₄max, cᵣmax, hc₄max, hcᵣmax, fun c₄ hc₄ cᵣ hcᵣ Krough hKrough => ?_⟩
  obtain ⟨KmidMin, hKmidMin, hRows⟩ := hRows c₄ hc₄ cᵣ hcᵣ Krough hKrough
  refine ⟨KmidMin, hKmidMin, fun Kmid hKmid => ?_⟩
  obtain ⟨εRows, hεRows, hRows⟩ := hRows Kmid hKmid
  refine ⟨min T₀ εRows, ⟨lt_min hT₀.1 hεRows.1, (min_le_right _ _).trans hεRows.2⟩, ?_⟩
  intro ε hε
  have hεTail : ε ∈ Ioc 0 T₀ := Ioc_subset_Ioc_right (min_le_left _ _) hε
  have hε' : ε ∈ Ioc 0 εRows := Ioc_subset_Ioc_right (min_le_right _ _) hε
  have hεSource : ε ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)) := ⟨hε'.1, hε'.2.trans hεRows.2⟩
  obtain ⟨Cmin, hCmin, hRows⟩ := hRows ε hε'
  obtain ⟨δInv, hδInv, hInvCap⟩ := hInverse ε hεSource
  have hℓ : 0 < lambda1Of ϰ := pow_pos hParams.base_pos _
  choose Cshort hCshort hInv using fun p : ℝ =>
    inverseMomentsOfLifetime (S := S) (ϰ := ϰ) _ (max 1 p) hc (le_max_left _ _) hℓ
  refine ⟨Cmin, hCmin, fun Cchange hCchange => ?_⟩
  obtain ⟨δRows, hδRows, hRows⟩ := hRows Cchange hCchange
  refine ⟨min δRows δInv, lt_min hδRows hδInv, fun ρ hρ => ?_⟩
  obtain ⟨b, hRows⟩ := hRows ρ hρ
  obtain ⟨Ctransfer, Kremainder, Cbasic, Cexpansion, Ccompleted, Cshortened, crare, Crare⟩ := b
  let B : StepBounds :=
    { transfer := Ctransfer
      remainder := Kremainder
      basic := Cbasic
      expansion := Cexpansion
      rareCoefficient := crare
      rareConstant := Crare
      inverseShortened := Cshort
      completed := Ccompleted
      shortened := Cshortened
      moments := fun δ p =>
        (Ccompleted δ * Real.sqrt (max 2 p)) ^ (max 2 p) + 2 + Cshortened δ p }
  refine ⟨B, ?_⟩
  intro δ hδ D E hOrd Ω mΩ P hP 𝓕 hRight W hW hNull L₀ hL₀ z hz hA hH R hRun
  obtain ⟨⟨hCT, hTransfer⟩, ⟨hKR, hRemainder⟩, ⟨hCB, hBasic⟩, ⟨hCE, hExpansion⟩,
    hCompleted, hShortened, hRare⟩ :=
    hRows δ (Ioc_subset_Ioc_right (min_le_left _ _) hδ) D E hOrd
      P 𝓕 W hW hNull L₀ hL₀ z hz hA hH R hRun
  have hCap (x : Ω) (m : ℕ) : R.T (m + 1) x ∈ Ioc 0 T₀ :=
    ordinaryRestart_preparedCap_range_internal hεTail (R.state m x)
      (hOrd.2.2.2.1 (R.state m x)).1.1
  have hMoment := combinedMoments hOrd hRun hW hNull hParams.kappa_pos hParams.kappa_lt_half
    hεSource hδ.1 hχ hρ hCompleted hShortened
  refine ⟨hCT, hCB, hCE, hKR, ?_, hTransfer, hRemainder, hBasic, hExpansion, hCompleted,
    hShortened, hRare, hMoment⟩
  refine ⟨hc, fun m x => hInvCap δ (Ioc_subset_Ioc_right (min_le_right _ _) hδ) (R.state m x),
    fun p hp => ⟨hCshort p, ?_⟩⟩
  intro m
  have hLife := stepLifetimeAt_of_ordinaryMapData hTail hεTail hδ.1 hρ hOrd hW hNull
    (R.t m) (R.stop m) (clock_ne_top hRun.1 m) (R.state m) (hRun.1.2.2.2.1 m).1
  simpa only [max_eq_right hp] using hInv p hRun.1 m
    (fun x => (hCap x m).2.trans (hT₀.2.trans (by norm_num))) hLife

/-- Internal (#98; J13/M). Intersect the requested row ranges with the ordinary
C3, C4, C6 and C7 ranges, then evaluate the rows on the run built by J0d. -/
theorem withModifiedRun_of_forModifiedRuns_internal (S : YMHSetting n 𝔤 V) {A B : Type}
    {row : _}
    {conclusion : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ → (ℝ → ℝ) → B → ℝ → Split 𝔤 V →
      ∀ {ϰ a ε δ γ₀ : ℝ} {Ω : Type uLaw} [mΩ : MeasurableSpace Ω]
        (𝓕 : Filtration ℝ≥0 mΩ), ModifiedData S ϰ a ε δ γ₀ → Coefficients →
        ModifiedRun S ϰ a ε δ γ₀ 𝓕 → Measure Ω → (Ω → ℝ → TestDual Noise) → Prop}
    (hRows : ForModifiedRuns.{uLaw} S A row) (pack : A → B)
    (finish : ∀ (χ ρ : ℝ → ℝ) (C₀ Krough C : ℝ) (Krem : ℝ → ℝ) (b : A)
      (L₀ : ℝ) (z : Split 𝔤 V) {ϰ a ε δ γ₀ : ℝ} {Ω : Type uLaw} [mΩ : MeasurableSpace Ω]
      (𝓕 : Filtration ℝ≥0 mΩ) (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients)
      (R : ModifiedRun S ϰ a ε δ γ₀ 𝓕) (P : Measure Ω) (W : Ω → ℝ → TestDual Noise),
      row C₀ χ ρ b L₀ z 𝓕 D k R P W →
      conclusion χ ρ C₀ Krough (stepLifetimeCoefficient.{uLaw} S χ C₀ ϰ) C Krem
        (pack b) L₀ z 𝓕 D k R P W) :
    WithModifiedRun.{uLaw} S ((ℝ → ℝ) → B)
      (fun χ ρ C₀ Krough c C Krem bounds L₀ z {_ _ _ _ _ _} [_] 𝓕 D k R P W =>
        conclusion χ ρ C₀ Krough c C Krem (bounds ρ) L₀ z 𝓕 D k R P W) := by
  classical
  intro χ hχ
  specialize hRows χ hχ
  have hBuild := modifiedConstructionFrom_internal_thm.{uLaw, _, _} S χ hχ
  have hTail := eventually_stepLifetime.{uLaw} S hχ
  have hRem := closedStepRemaindersAtThreshold_internal_thm S χ hχ
  have hOrdBasic := ordinaryAdjacentBasic_internal_thm S χ hχ
  have hEnergy := ordinaryEnergyInCoefficientRanges S χ hχ
  have hChange := expectationOneStepAt_of_closeAndSelect_internal.{uLaw, _, _} S χ hχ
  filter_upwards [hRows, hBuild, hTail, hRem, hOrdBasic, hEnergy, hChange,
    eventually_ge_atTop (0 : ℝ)] with C₀ hRows hBuild hTail hRem hOrdBasic hEnergy hChange hC₀
  filter_upwards [hRows, hBuild, hRem, hOrdBasic, hEnergy, hChange,
    self_mem_nhdsWithin (a := (2 : ℝ)) (s := Ioi 2)]
    with γ₀ hRows hBuild hRem hOrdBasic hEnergy hChange hγ₀
  filter_upwards [hRows, hBuild, hEnergy, hChange]
    with γ₁ hRows hBuild hEnergy hChange
  obtain ⟨hγ₁, hChange⟩ := hChange
  filter_upwards [hRows, hBuild, hRem, hOrdBasic, hEnergy, hChange]
    with a hRows hBuild hRem hOrdBasic hEnergy hChange
  filter_upwards [hRows, hBuild, hTail, hRem, hOrdBasic, hEnergy, hChange,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)]
    with ϰ hRows hBuild hTail hRem hOrdBasic hEnergy hChange hϰ
  have hβRoom : 2 * deltaLossOf ϰ < 1 - lambdaOf ϰ := by
    have hϰ₁ : ϰ ≤ 1 := hϰ.2.le.trans (by norm_num)
    have hΔ : deltaLossOf ϰ ≤ ϰ := pow_le_of_le_one hϰ.1.le hϰ₁ (by decide)
    have hΛ : lambdaOf ϰ ≤ ϰ := pow_le_of_le_one hϰ.1.le hϰ₁ (by decide)
    linarith only [hΔ, hΛ, hϰ.2]
  have hγ₀pos : 0 < γ₀ := (by norm_num : (0 : ℝ) < 2).trans hγ₀
  obtain ⟨Krough, hKrough, εBuild, hεBuild, hBuild⟩ := hBuild
  obtain ⟨T₀, hT₀, hc, hTail⟩ := hTail
  obtain ⟨εRem, hεRem₀, Krem, hKrem, hRem⟩ := hRem
  obtain ⟨εBasic, hεBasic₀, hBasic⟩ := hOrdBasic
  obtain ⟨c₄E, hc₄E, cᵣE, hcᵣE, hEnergy⟩ := hEnergy
  obtain ⟨c₄M, cᵣM, hc₄M, hcᵣM, hRows⟩ := hRows
  let c₄ := min c₄E c₄M
  let cᵣ := min cᵣE cᵣM
  have hc₄ : 0 < c₄ := lt_min hc₄E hc₄M
  have hcᵣ : 0 < cᵣ := lt_min hcᵣE hcᵣM
  obtain ⟨KE, hKE, εEnergy, hεEnergy₀, hEnergy⟩ := hEnergy Krough hKrough
  obtain ⟨KM, hKM, hRows⟩ := hRows c₄ ⟨hc₄, min_le_right _ _⟩ cᵣ ⟨hcᵣ, min_le_right _ _⟩
    Krough hKrough
  let Kmid := max KE KM
  have hKmid : 0 < Kmid := hKE.trans_le (le_max_left _ _)
  obtain ⟨εRows, hεRows₀, hRows⟩ := hRows Kmid (le_max_right _ _)
  obtain ⟨εChange, hεChange₀, hChange⟩ := hChange
  let ε₀ := min εBuild (min T₀ (min εRem (min εBasic (min εEnergy (min εChange εRows)))))
  have hε₀ : 0 < ε₀ :=
    lt_min hεBuild.1 (lt_min hT₀.1 (lt_min hεRem₀
      (lt_min hεBasic₀ (lt_min hεEnergy₀ (lt_min hεChange₀ hεRows₀.1)))))
  have hε₀source : ε₀ ≤ 10 ^ (-10 : ℤ) := (min_le_left _ _).trans hεBuild.2
  refine ⟨ε₀, ⟨hε₀, hε₀source⟩, ?_⟩
  intro ε hε
  have hεAll : ε ≤ εBuild ∧ ε ≤ T₀ ∧ ε ≤ εRem ∧ ε ≤ εBasic ∧ ε ≤ εEnergy ∧
      ε ≤ εChange ∧ ε ≤ εRows := by
    simpa only [ε₀, le_min_iff] using hε.2
  obtain ⟨heBuild, heTail, heRem, heBasic, heEnergy, heChange, heRows⟩ := hεAll
  have hεTail : ε ∈ Ioc 0 T₀ := ⟨hε.1, heTail⟩
  have hεRem : ε ∈ Ioc 0 εRem := ⟨hε.1, heRem⟩
  obtain ⟨C₇, hC₇, hChange⟩ := hChange Krough hKrough ε ⟨hε.1, heChange⟩ 1 zero_lt_one
  obtain ⟨Cmin, _, hRows⟩ := hRows ε ⟨hε.1, heRows⟩
  let Cchange := max (C₇ Kmid) Cmin
  have hCchange : 0 < Cchange := (hC₇ Kmid hKmid).trans_le (le_max_left _ _)
  obtain ⟨δRows, hδRows, hRows⟩ := hRows Cchange (le_max_right _ _)
  let δ₀ := min 1 δRows
  have hδ₀ : 0 < δ₀ := lt_min zero_lt_one hδRows
  choose bounds hRows using hRows
  obtain ⟨ρ₀, hρ₀⟩ := mollifierClass_nonempty
  let packed (ρ : ℝ → ℝ) : B :=
    pack (if hρ : ρ ∈ mollifierClass then bounds ρ hρ else bounds ρ₀ hρ₀)
  let k : Coefficients := ⟨γ₁, c₄, cᵣ, Kmid, Cchange⟩
  refine ⟨k, rfl, hc₄, hcᵣ, hKmid, hCchange, Krough, _, δ₀, hKrough, hc,
    hδ₀, Krem, packed, hKrem, ?_⟩
  intro ρ hρ
  obtain ⟨Cb, hCb, hBasic⟩ := hBasic ε ⟨hε.1, heBasic⟩ ρ hρ
    γ₁ Krough δ₀ Krem hγ₁ hKrough hδ₀ hKrem
  obtain ⟨Ce, hCe, hEnergy⟩ := hEnergy ε ⟨hε.1, heEnergy⟩ ρ hρ
    Cb δ₀ Krem hCb hδ₀ hKrem hγ₁ c₄ ⟨hc₄, min_le_left _ _⟩ cᵣ ⟨hcᵣ, min_le_left _ _⟩
    Kmid (le_max_left _ _)
  refine ⟨max Cb Ce, hCe.trans_le (le_max_right ..), ?_⟩
  intro δ hδ
  have hδOne : δ ∈ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc_right (min_le_left _ _) hδ
  obtain ⟨base, large, E, hBuild⟩ := hBuild ε ⟨hε.1, heBuild⟩ δ hδOne ρ hρ
  obtain ⟨D, Emod, _, _, hOrd, hMod, hCausalMod, hRun⟩ := hBuild k rfl hCchange
  refine ⟨D, E, Emod, hOrd, hMod, hCausalMod, ?_⟩
  intro Ω mΩ P hP 𝓕 hRight W hW hNull
  have hOrdinary := hOrd
  obtain ⟨hMeas, hRoughMeas, _, hData, hCausal, hPathMeas, hE, hFull, hPath⟩ := hOrdinary
  have hPrep b := And.intro (hData b).1 (And.intro (hData b).2.1 (hData b).2.2.1)
  have hClose := And.intro (Eq.refl D.base.plan) (And.intro (Eq.refl D.base.continuation)
    (And.intro hCausal (And.intro hPathMeas (And.intro hE (And.intro @hFull hPath)))))
  have hEnd : RestartEndpointAt k.γ₁ P 𝓕 W D.base :=
    RestartEndpointAt_of_closeAndSelect_internal P 𝓕 W hW D.base.plan D.base.continuation
      hMeas hRoughMeas hPrep D.base E hClose
  have hRemainder : remainderAt_candidate χ ρ Krem P 𝓕 W D.base := by
    intro σ hσ hFinite b hb
    have hSection (q : RestartState S ϰ a ε δ γ₀) :
        ∀ᵐ p ∂(P.map (testedWienerPath W)), (q, p) ∈ E :=
      (ae_map_iff hW.measurable_testedWienerPath.aemeasurable
        (hE.preimage measurable_prodMk_left)).2 (hFull P 𝓕 W hW q)
    have hStopped := hW.ae_ordinaryRestart_mem_of_ae_ae hσ hFinite hb hE
      (Eventually.of_forall hSection)
    filter_upwards [hStopped] with x hx
    let i := restartInput W σ b x
    let τ := D.base.duration i
    let w := shiftNoise W σ x
    have hRegular : RegularNoisePath w :=
      ⟨hW.isDistribution_shiftNoise σ x, hW.continuous_shiftNoise σ x⟩
    obtain ⟨hτ, hτCap, hLifetime, hCertified, hLinear, hClosed, _, _⟩ := hPath (b x) w hRegular hx
    have hPrepared := (hData (b x)).1.1
    obtain ⟨hInitial, hLoss, hSplit, hHiggs, _⟩ := (hData (b x)).2.1
    have ht : 0 < (τ : ℝ) := NNReal.coe_pos.mpr hτ
    have htCap := NNReal.coe_le_coe.mpr hτCap
    obtain ⟨hκ, hκHalf, _⟩ := hPrepared.exponents_internal
    have hWeight : roughDataWeightOf ϰ ≤ 1 := by
      change 2 * kappaOf ϰ ≤ 1
      linarith only [hκHalf]
    have hLossτ := ((lossFactor_mono_time S hC₀ hWeight _ htCap).trans hLoss).trans
      (ENNReal.ofReal_le_ofReal (AdmissibleRestart.rpow_neg_le_rpow_neg_of_le ht htCap
        (show 0 ≤ deltaLossOf ϰ from pow_nonneg hϰ.1.le _)))
    have hHiggsτ := ((max_le_max le_rfl
      (covHolderNorm_le_of_horizon_le (higgsAct S) htCap (D.base.plan (b x)).B
        (D.base.plan (b x)).Hrough)).trans hHiggs).trans
      (ENNReal.ofReal_le_ofReal (AdmissibleRestart.rpow_neg_le_rpow_neg_of_le ht htCap
        (inv_nonneg.mpr hγ₀pos.le)))
    obtain ⟨u, huClosed, huRem⟩ := hRem ε hεRem δ hδ.1 ρ hρ
      (b x).property hτ hτCap hPrepared (hInitial.mono_horizon ht htCap) hLossτ hSplit hHiggsτ
      hLinear hCertified
    refine ⟨hτ, hτCap, hLifetime, hCertified, hClosed, fun β hβ hβ' t ht' => ?_⟩
    obtain ⟨_, _, hU, hZ, hState⟩ := closedRestart_eqOn_internal_thm S
      (u := D.base.path i) hκ hκHalf hτ hτCap hPrepared hClosed huClosed t ht'
    change RemainderAtSplit S ϰ ε δ γ₀ (Krem β) τ β
      ((D.base.path i).state t) ((D.base.path i).U t) ((D.base.path i).Z t)
    rw [hState, hU, hZ]
    exact huRem β hβ hβ' t ht'
  have hLifetime := stepLifetimeAt_of_ordinaryMapData hTail hεTail hδ.1 hρ hOrd hW hNull
  refine ⟨⟨hLifetime, hEnd, hRemainder, ?_, ?_⟩, ?_⟩
  · intro _ σ hσ hFinite b hb
    obtain ⟨hπ, hNext, hEndpoint⟩ := hEnd hγ₁ σ hσ hFinite b hb
    have hπFinite : ∀ᵐ x ∂P, restartEnd D.base W σ b x ≠ ⊤ := hFinite.mono fun _ hx =>
      WithTop.add_ne_top.mpr ⟨hx, WithTop.coe_ne_top⟩
    filter_upwards [hEndpoint, hRemainder σ hσ hFinite b hb,
      hRemainder _ hπ hπFinite _ hNext] with x hx hFirst hSecond
    let p := adjacentSlabs W σ b D.base x
    have hPrep₁ := hPrep p.first.1
    have hPrep₂ := hPrep p.second.1
    obtain ⟨hτ, hτCap, _, _, hClosed₁, hRem₁⟩ := hFirst
    obtain ⟨ht, htCap, _, _, hClosed₂, _⟩ := hSecond
    have hz : p.second.1.val.1 = (D.base.path p.first).state (D.base.duration p.first) := hx.1
    have hBasic := hBasic δ hδ (b₁ := p.first.1) (b₂ := p.second.1) hτ hτCap
      hPrep₁.1 hPrep₂.1 hPrep₁.2.1 hPrep₂.2.1 hPrep₁.2.2 hPrep₂.2.2 hClosed₁ hz
      (hRem₁ _ le_rfl hβRoom)
    have hRemAt (β : ℝ) (hβ : 2 * deltaLossOf ϰ ≤ β) (hβ' : β < 1 - lambdaOf ϰ) :
        RemainderAtSplit S ϰ ε δ γ₀ (Krem β) (D.base.duration p.first) β p.second.1.val.1
          ((D.base.path p.first).U (D.base.duration p.first))
          ((D.base.path p.first).Z (D.base.duration p.first)) := by
      rw [hz]
      exact hRem₁ β hβ hβ' _ ⟨NNReal.coe_pos.mpr hτ, le_rfl⟩
    have hStep := hEnergy δ hδ (z := p.second.1.val.1) (L := p.second.1.val.2)
      p.second.1.property hτ ht htCap hPrep₂.1 hPrep₂.2.1 hPrep₂.2.2 hClosed₂ hBasic hRemAt
    refine ⟨hPrep₁.2.1, hPrep₂.2.1, ?_, ?_⟩
    · obtain ⟨hCurv, hL2, hDiss, hTime, hScale, hConn, hHiggs, hRemConn, hRemHiggs⟩ := hBasic
      have hLe := le_max_left Cb Ce
      exact ⟨fun s hs => (hCurv s hs).trans hLe,
        fun s hs => (hL2 s hs).trans (mul_le_mul_of_nonneg_right hLe (by positivity)),
        hDiss.trans (mul_le_mul_of_nonneg_right hLe (le_min (by positivity) ENNReal.toReal_nonneg)),
        hTime.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hLe) le_rfl),
        hScale.trans (mul_le_mul_of_nonneg_right hLe (by positivity)),
        hConn.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hLe (by positivity))),
        hHiggs.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hLe (by positivity))),
        hRemConn.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hLe (by positivity))),
        hRemHiggs.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hLe (by positivity)))⟩
    · exact stepEnergyBounds_mono_error (D.base.duration p.second).coe_nonneg
        (le_max_right ..) hStep
  · exact ordinaryMean_mono (le_max_left (C₇ Kmid) Cmin)
      (hChange δ hδOne ρ hρ D.base.plan D.base.continuation hMeas hRoughMeas hPrep
        D.base E hClose P 𝓕 W hW hNull Kmid hKmid)
  · intro L₀ hL₀ z hz hA hH
    obtain ⟨R, hR⟩ := hRun P 𝓕 W hW hNull L₀ hL₀ z hz hA hH
    refine ⟨R, hR, ?_⟩
    simp only [packed, dite_eq_left hρ]
    exact finish χ ρ C₀ Krough (max Cb Ce) Krem (bounds ρ hρ) L₀ z 𝓕 D k R P W
      (hRows ρ hρ δ (Ioc_subset_Ioc_right (min_le_right _ _) hδ) D E hOrd
        P 𝓕 W hW hNull L₀ hL₀ z hz hA hH R hR)

/-- Internal (#98; TeX L14335–14740). The step estimates hold on one modified run
whose ordinary restart satisfies C3, C4, C6 and C7 at the selected coefficients. -/
theorem modifiedStepEstimatesGoal_internal_thm (S : YMHSetting n 𝔤 V) :
    modifiedStepEstimatesGoal.{uLaw, _, _} S := by
  unfold modifiedStepEstimatesGoal
  refine withModifiedRun_of_forModifiedRuns_internal.{uLaw} S
    (conclusion := fun _ _ C₀ _ c _ _ B _ _ {_ _ _ _ _ _} [_] _ D k R P W =>
      StepEstimatesAt D k R P W c C₀ B)
    (stepEstimates_forModifiedRuns_internal S) id ?_
  intros
  assumption

end YangMillsGlobal.Modified
