/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryPacketVocabulary
public import YangMillsGlobal.Global.OrdinaryCertificateSize
public import YangMillsGlobal.Stochastic.CutoffEnhancementDefs

import YangMillsGlobal.Global.MeasurableRestartState
import YangMillsGlobal.Global.MeasurableSmoothFlow
import YangMillsGlobal.Global.OrdinaryCertificateClosure
import YangMillsGlobal.Global.OrdinaryCertificateMeasurability
import YangMillsGlobal.Global.OrdinaryCertificateSizeTwo
import YangMillsGlobal.Global.OrdinaryLifetimeTail
import YangMillsGlobal.Global.OrdinaryRestartMeasurability
import YangMillsGlobal.Global.RestartMomentTail
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Gauge.HolderMultiplierExtension
import YangMillsGlobal.Gauge.NegHolderCompleteness
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.WeightedSpaces
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Stochastic.CutoffEnhancementRealizations
import YangMillsGlobal.Stochastic.CutoffPathwiseRegularityFour
import YangMillsGlobal.YMFlow.Gauge.ChartSmoothBootstrap

/-! # Ordinary lifetime at a stopped state -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
open scoped TensorProduct

namespace YangMillsGlobal

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

/-- Internal (#100; C3). The raw lifetime at a stopped state, its conditional lower tail,
and certification at its endpoint. -/
@[expose] def universalLifetimeAtSmallCap_internal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ χ ∈ dyadicCutoffClass, ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128), ∃ c > (0 : ℝ),
    ∀ ρ ∈ mollifierClass, ∀ (a ε δ γ₀ : ℝ), 0 < ε → 0 < δ →
    ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous]
      (W : Ω → ℝ → TestDual Noise), IsCylindricalWiener 𝓕 P W →
      (∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N) →
      ∀ (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime 𝓕 σ),
        (∀ᵐ x ∂P, σ x ≠ ⊤) →
        ∀ b : Ω → RestartState S ϰ a ε δ γ₀, Measurable[hσ.measurableSpace] b →
        let T := stateCap S ϰ a ε δ γ₀ ∘ b
        (∀ x, (T x : ℝ) ∈ Ioc 0 T₀) →
        ∀ (d : Ω → Prepared S) (Bext : Ω → ℝ → Torus2 → Conn),
          (∀ x, IsCapPreparation S C₀ ϰ (T x) (b x).val.1 (d x) (Bext x)) →
          (letI : MeasurableSpace Ω := hσ.measurableSpace
           MeasurablePreparation S d Bext) →
          LifetimeAtConclusion χ ρ c P W σ hσ b d Bext

/-- Internal (#100; C3). The cap is measurable in the evaluations of the indexed split. -/
theorem measurable_stateCap_internal (S : YMHSetting n 𝔤 V) {ϰ a ε δ γ₀ : ℝ}
    (hε : 0 ≤ ε) : Measurable (stateCap S ϰ a ε δ γ₀) := by
  let X := RestartState S ϰ a ε δ γ₀
  let z (x : X) := x.val.1
  let L (x : X) := x.val.2
  let : MeasurableSpace Conn := borel Conn
  let : MeasurableSpace V := borel V
  let f (x : X) := (L x, (z x).Aplus, (z x).Hplus,
    (fun φ : testFunctions => (z x).Aminus φ), (fun φ : testFunctions => (z x).Hminus φ))
  have hf : Measurable f := Measurable.of_comap_le le_rfl
  have hA y : Measurable[_, borel Conn] (fun x : X => (z x).Aplus y) :=
    (measurable_pi_apply y).comp (measurable_snd.fst.comp hf)
  have hH y : Measurable[_, borel V] (fun x : X => (z x).Hplus y) :=
    (measurable_pi_apply y).comp ((measurable_snd.snd.fst).comp hf)
  have h₁ := measurable_timeScale1_internal S ε δ (rOf ϰ) γ₀
    (fun x : X => (z x).Aplus) (fun x : X => (z x).Hplus)
    (fun x => x.property.2.1) (fun x => x.property.2.2.1) hA hH
  obtain ⟨B, hB, hBm⟩ := measurable_smoothYMFlow_internal S (fun x : X => (z x).Aplus)
    (fun x => x.property.2.1) hA
  have h₂ := measurable_timeScale2_of_smooth_family_internal S ε hε _ B hB hBm
  exact measurable_capOf_of_timeScales_internal S ε δ (rOf ϰ) γ₀ _ _ L h₁ h₂
    (measurable_fst.comp hf)

/-- Internal (#100; C3). The measurable causal lifetime has the conditional tail at a
stopped input and agrees with the attained raw lifetime on each fixed-input section. -/
theorem exists_ordinaryLifetimeAtVersion_internal (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
      ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128), ∃ c > (0 : ℝ),
      ∀ ρ ∈ mollifierClass,
      ∀ {X : Type*} [mX : MeasurableSpace X]
        (T : X → ℝ≥0) (_hTm : Measurable[mX] T) (_hT : ∀ y, (T y : ℝ) ∈ Ioc 0 T₀)
        (z : X → Split 𝔤 V) (d : X → Prepared S) (Bext : X → ℝ → Torus2 → Conn),
        (∀ y, IsCapPreparation S C₀ ϰ (T y) (z y) (d y) (Bext y)) →
        MeasurablePreparation S d Bext →
      ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous]
        (W : Ω → ℝ → TestDual Noise), IsCylindricalWiener 𝓕 P W →
      ∀ (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime 𝓕 σ),
        (∀ᵐ x ∂P, σ x ≠ ⊤) →
        ∀ θ : Ω → X, Measurable[hσ.measurableSpace, mX] θ →
      ∃ D : X × TestedWienerPath Noise → ℝ≥0, Measurable D ∧
        (∀ y, ∀ᵐ x ∂P,
          let τ := ordinaryLifetime S ϰ (T y) χ ρ (d y) (Bext y) (W x)
          D (y, testedWienerPath W x) = τ ∧ 0 < τ ∧ τ ≤ T y ∧
            certifiedAt S ϰ (T y) τ χ ρ (d y) (Bext y) (W x)) ∧
        let Dσ := fun x => D (θ x, testedWienerPath (shiftNoise W σ) x)
        IsStoppingTime 𝓕 (fun x => σ x + (Dσ x : WithTop ℝ≥0)) ∧
        (∀ᵐ x ∂P, 0 < Dσ x ∧ Dσ x ≤ T (θ x)) ∧
        ∀ K : Ω → ℝ, Measurable[hσ.measurableSpace, borel ℝ] K →
          (∀ᵐ x ∂P, (T (θ x) : ℝ)⁻¹ ≤ K x) →
          condLExp hσ.measurableSpace P
              ({x | Dσ x < Real.toNNReal (K x)⁻¹}.indicator (1 : Ω → ℝ≥0∞)) ≤ᵐ[P]
            fun x => ENNReal.ofReal (c⁻¹ * Real.exp (-c * (K x) ^ lambda1Of ϰ)) := by
  have hϰpos : ∀ᶠ ϰ : ℝ in 𝓝[>] 0, 0 < ϰ := self_mem_nhdsWithin
  filter_upwards [ordinaryLifetimeFixedInputTail_internal_thm S χ hχ,
    CertificateSize.exists_measurable_causal_ordinaryCertificate_internal S hχ,
    ae_ordinaryCertificate_capEvent_internal S hχ] with C₀ hTail hKernel hCapEvent
  filter_upwards [hTail, hKernel, hCapEvent, hϰpos] with ϰ hTail hKernel hCapEvent hϰ
  obtain ⟨T₁, hT₁, c, hc, hTail⟩ := hTail
  obtain ⟨T₂, hT₂, hKernel⟩ := hKernel
  obtain ⟨T₃, hT₃, hCapEvent⟩ := hCapEvent
  have hRange : min T₁ (min T₂ T₃) ∈ Ioc (0 : ℝ) (1 / 128) :=
    ⟨lt_min hT₁.1 (lt_min hT₂.1 hT₃.1), (min_le_left ..).trans hT₁.2⟩
  refine ⟨_, hRange, c, hc, ?_⟩
  intro ρ hρ X mX T hTm hT z d Bext hPrep hMd Ω mΩ P hP 𝓕 hRC W hW σ hσ hfin θ hθ
  obtain ⟨_, hBm, _, hBextm, _, hqm, hpm⟩ := hMd
  obtain ⟨_, D, _, hDm, _, hCausal, hRep⟩ := hKernel T hTm
    (fun y => ((hT y).2.trans (min_le_right ..)).trans (min_le_left ..)) z d
    (fun y => (hPrep y).1) Bext (fun y => (hPrep y).2.2.1) (fun y => (hPrep y).2.2.2)
    (hBm _ (Or.inr (Or.inl rfl))) hBextm (hqm _ (Or.inl rfl)) (hqm _ (Or.inr rfl)) hpm ρ hρ
  have hTailFixed (y : X) (K : ℝ) (hK : (T y : ℝ)⁻¹ ≤ K) :
      P {x | ordinaryLifetime S ϰ (T y) χ ρ (d y) (Bext y) (W x) < Real.toNNReal K⁻¹} ≤
        ENNReal.ofReal (c⁻¹ * Real.exp (-c * K ^ lambda1Of ϰ)) :=
    hTail ρ hρ P 𝓕 W hW (T y) (z y) (d y) (Bext y)
      ⟨(hT y).1, (hT y).2.trans (min_le_left ..)⟩ (hPrep y).1 (hPrep y).2.1
      (hPrep y).2.2.1 (hPrep y).2.2.2 K hK
  have hEq (y : X) := (hRep hW y).2.1
  have hFixed (y : X) : ∀ᵐ x ∂P,
      let τ := ordinaryLifetime S ϰ (T y) χ ρ (d y) (Bext y) (W x)
      D (y, testedWienerPath W x) = τ ∧ 0 < τ ∧ τ ≤ T y ∧
        certifiedAt S ϰ (T y) τ χ ρ (d y) (Bext y) (W x) := by
    have hPos : ∀ᵐ x ∂P, 0 < ordinaryLifetime S ϰ (T y) χ ρ (d y) (Bext y) (W x) :=
      ae_certifiedLifetime_pos_of_exp_tail P
        (good := fun t => {x | certifiedAt S ϰ (T y) t χ ρ (d y) (Bext y) (W x)})
        (D := c⁻¹) (lambda₁ := lambda1Of ϰ) hc (pow_pos hϰ _)
        (fun {K} hK => hTailFixed y K hK)
    have hEvt := hCapEvent hW (NNReal.coe_pos.mp (hT y).1)
      (((hT y).2.trans (min_le_right ..)).trans (min_le_right ..)) hρ
      (hPrep y).1 (hPrep y).2.2.2
    have hShort := ((hT y).2.trans (min_le_left ..)).trans hT₁.2
    filter_upwards [hEq y, hPos, hEvt] with x he hp hEvt
    exact ⟨he, hp, certifiedLifetime_le_cap,
      (certifiedAt_mono_and_closed_of_finite_cap_internal S hShort hχ (hPrep y).1
        (hPrep y).2.2.1 (Or.inr hEvt)).2 hp⟩
  refine ⟨D, hDm, hFixed, hW.isStoppingTime_ordinaryRestartEndpoint hσ hθ hDm hCausal,
    ?_, ?_⟩
  · let C : Set (X × TestedWienerPath Noise) := {p | 0 < D p ∧ D p ≤ T p.1}
    have hC : MeasurableSet C :=
      (measurableSet_lt measurable_const hDm).inter
        (measurableSet_le hDm (hTm.comp measurable_fst))
    apply hW.ae_ordinaryRestart_mem_of_ae_ae hσ hfin hθ hC
    exact Eventually.of_forall fun y =>
      (ae_map_iff hW.measurable_testedWienerPath.aemeasurable
        (hC.preimage measurable_prodMk_left)).2 <| (hFixed y).mono fun x hx =>
        show (y, testedWienerPath W x) ∈ C from ⟨hx.1 ▸ hx.2.1, hx.1 ▸ hx.2.2.1⟩
  · intro K hK hTK
    have hKm : Measurable[hσ.measurableSpace] (fun x => Real.toNNReal (K x)⁻¹) :=
      continuous_real_toNNReal.measurable.comp hK.inv
    apply hW.condLExp_lt_ordinaryRestart_le hσ hfin hθ hDm hKm
    filter_upwards [hTK] with x hx
    have hs : MeasurableSet {y | D (θ x, y) < Real.toNNReal (K x)⁻¹} :=
      measurableSet_lt (hDm.comp measurable_prodMk_left) measurable_const
    rw [Measure.map_apply hW.measurable_testedWienerPath hs]
    have hSet : {y | D (θ x, testedWienerPath W y) < Real.toNNReal (K x)⁻¹} =ᵐ[P]
        {y | ordinaryLifetime S ϰ (T (θ x)) χ ρ (d (θ x)) (Bext (θ x)) (W y) <
          Real.toNNReal (K x)⁻¹} := by
      filter_upwards [hEq (θ x)] with y he
      simpa only [Set.mem_ofPred_eq] using congrArg (· < Real.toNNReal (K x)⁻¹) he
    exact (measure_congr hSet).le.trans (hTailFixed (θ x) (K x) hx)

/-- Internal (#100; C3). Joint almost-sure identification and attainment transfer the
measured lifetime's stopping property and tail to the raw lifetime. -/
theorem lifetimeAtConclusion_of_version_internal {Ω : Type uLaw} [mΩ : MeasurableSpace Ω]
    {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ} {χ ρ : ℝ → ℝ} {c : ℝ}
    {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ)
    {b : Ω → RestartState S ϰ a ε δ γ₀} {d : Ω → Prepared S}
    {Bext : Ω → ℝ → Torus2 → Conn}
    (hComplete : ∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N)
    (hT : Measurable[hσ.measurableSpace] (stateCap S ϰ a ε δ γ₀ ∘ b))
    {Dσ : Ω → ℝ≥0} (hStop : IsStoppingTime 𝓕 (fun x => σ x + (Dσ x : WithTop ℝ≥0)))
    (hPos : ∀ᵐ x ∂P, 0 < Dσ x ∧ Dσ x ≤ stateCap S ϰ a ε δ γ₀ (b x))
    (hTail : ∀ K : Ω → ℝ, Measurable[hσ.measurableSpace, borel ℝ] K →
      (∀ᵐ x ∂P, (stateCap S ϰ a ε δ γ₀ (b x) : ℝ)⁻¹ ≤ K x) →
      condLExp hσ.measurableSpace P
          ({x | Dσ x < Real.toNNReal (K x)⁻¹}.indicator (1 : Ω → ℝ≥0∞)) ≤ᵐ[P]
        fun x => ENNReal.ofReal (c⁻¹ * Real.exp (-c * (K x) ^ lambda1Of ϰ)))
    (hRaw : ∀ᵐ x ∂P,
      let T := stateCap S ϰ a ε δ γ₀ (b x)
      let τ := ordinaryLifetime S ϰ T χ ρ (d x) (Bext x) (shiftNoise W σ x)
      Dσ x = τ ∧ (0 < τ → certifiedAt S ϰ T τ χ ρ (d x) (Bext x) (shiftNoise W σ x))) :
    LifetimeAtConclusion χ ρ c P W σ hσ b d Bext := by
  let T := stateCap S ϰ a ε δ γ₀ ∘ b
  let τ := fun x => ordinaryLifetime S ϰ (T x) χ ρ (d x) (Bext x) (shiftNoise W σ x)
  have hEq : Dσ =ᵐ[P] τ := hRaw.mono fun _ h => h.1
  refine ⟨⟨hσ.measurableSpace_le, inferInstance⟩, hT, fun t => ?_, ?_, ?_⟩
  · apply measurableSet_certificate_of_ae_eq_internal hComplete (hStop t)
    filter_upwards [hEq] with x hx
    change (σ x + (Dσ x : WithTop ℝ≥0) ≤ t) = (σ x + (τ x : WithTop ℝ≥0) ≤ t)
    rw [hx]
  · filter_upwards [hRaw, hPos] with x hx hDx
    have he : Dσ x = τ x := hx.1
    have hτ : 0 < τ x ∧ τ x ≤ T x := he ▸ hDx
    exact ⟨hτ.1, hτ.2, hx.2 hτ.1⟩
  · intro K hK hTK
    have hInd : ({x | τ x < Real.toNNReal (K x)⁻¹}.indicator (1 : Ω → ℝ≥0∞)) =ᵐ[P]
        ({x | Dσ x < Real.toNNReal (K x)⁻¹}.indicator (1 : Ω → ℝ≥0∞)) := by
      filter_upwards [hEq] with x hx
      have he : Dσ x < Real.toNNReal (K x)⁻¹ ↔ τ x < Real.toNNReal (K x)⁻¹ := by rw [hx]
      by_cases ht : τ x < Real.toNNReal (K x)⁻¹ <;> simp [Set.indicator, he, ht]
    exact (condLExp_congr_ae hInd).trans_le (hTail K hK hTK)

end YangMillsGlobal

namespace YangMillsGlobal

section TemporalObservation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- Internal (#100; C3). Holding the primitive constant after the cap preserves its temporal
Hölder norm for a nonnegative exponent. -/
private theorem ordinaryTimeHolder_min_internal {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1)
    {a : ℝ} (ha : 0 ≤ a) (r : ℝ≥0∞) (f : ℝ → Torus2 → E) :
    timeHolderLrENorm 1 a r (fun t => f (min t T)) = timeHolderLrENorm T a r f := by
  refine le_antisymm ?_ ?_
  · unfold timeHolderLrENorm
    apply add_le_add
    · exact iSup₂_le fun t ht =>
        le_iSup₂_of_le (min t T) ⟨le_min ht.1 hT.1.le, min_le_right _ _⟩ le_rfl
    · refine iSup₂_le fun s hs => iSup₂_le fun t ht => ?_
      by_cases h : s < T
      · simp only [min_eq_left h.le]
        have hst : s < min t T := lt_min ht.1 h
        refine le_iSup₂_of_le s ⟨hs.1, h.le⟩
          (le_iSup₂_of_le (min t T) ⟨hst, min_le_right _ _⟩ ?_)
        simp only [div_eq_mul_inv]
        exact mul_le_mul_right (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow (sub_nonneg.mpr hst.le)
            (sub_le_sub_right (min_le_left t T) s) ha))) _
      · simp only [min_eq_right (le_of_not_gt h),
          min_eq_right ((le_of_not_gt h).trans ht.1.le), sub_self, eLpNorm_zero,
          ENNReal.zero_div, zero_le]
  · have h := timeHolderLrENorm_restrict_le (T := (1 : ℝ)) hT.2 a r (fun t => f (min t T))
    refine le_trans ?_ h
    unfold timeHolderLrENorm
    apply add_le_add
    · exact iSup₂_le fun t ht => le_iSup₂_of_le t ht (by simp only [min_eq_left ht.2, le_rfl])
    · exact iSup₂_le fun s hs => iSup₂_le fun t ht => le_iSup₂_of_le s hs
        (le_iSup₂_of_le t ht (by simp only [min_eq_left hs.2, min_eq_left ht.2, le_rfl]))

/-- Internal (#100; C3). Zero extension after a short cap preserves the negative temporal
regularity norm, including its integrability condition. -/
private theorem ordinaryTimeReg_indicator_internal [CompleteSpace E] [SecondCountableTopology E]
    {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1) {a : ℝ} (ha₁ : -1 ≤ a) (ha : a < 0)
    (r : ℝ≥0∞) (f : ℝ → Torus2 → E) (hf : Measurable[_, borel E] (Function.uncurry f)) :
    timeRegLrENorm 1 a r ((Ioc 0 T).indicator f) = timeRegLrENorm T a r f := by
  borelize E
  let g := (Ioc 0 T).indicator f
  have hgm : Measurable (Function.uncurry g) := by
    have hS : MeasurableSet (Prod.fst ⁻¹' Ioc 0 T : Set (ℝ × Torus2)) :=
      measurableSet_Ioc.preimage measurable_fst
    convert hf.indicator hS using 1
    ext p
    by_cases hp : p.1 ∈ Ioc 0 T <;> simp [g, hp, Function.uncurry_def]
  have hg (x : Torus2) : (fun s => g s x) = (Ioc 0 T).indicator (fun s => f s x) := by
    funext s
    by_cases hs : s ∈ Ioc 0 T <;> simp [g, hs]
  have hInt (x : Torus2) : IntegrableOn (fun t => g t x) (Ioc 0 1) ↔
      IntegrableOn (fun t => f t x) (Ioc 0 T) := by
    rw [hg, IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
      Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right hT.2)]
    rfl
  have hPrim (t : ℝ) (ht : 0 ≤ t) (x : Torus2) :
      (∫ s in (0 : ℝ)..t, g s x) = ∫ s in (0 : ℝ)..min t T, f s x := by
    rw [intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_of_le (le_min ht hT.1.le), hg,
      setIntegral_indicator measurableSet_Ioc]
    have he : Ioc 0 t ∩ Ioc 0 T = Ioc 0 (min t T) := by
      ext s
      simp only [mem_inter_iff, mem_Ioc, le_min_iff]
      tauto
    rw [he]
  have hI : (∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => g s x) (Ioc 0 1)) ↔
      ∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => f s x) (Ioc 0 T) :=
    eventually_congr (Eventually.of_forall hInt)
  have hγ : 0 ≤ 1 + a := by linarith only [ha₁]
  by_cases hGood : ∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => f s x) (Ioc 0 T)
  · rw [timeRegLrENorm, ite_eq_left ha, ite_eq_left ⟨hgm.aestronglyMeasurable, hI.mpr hGood⟩,
      timeRegLrENorm, ite_eq_left ha, ite_eq_left ⟨hf.aestronglyMeasurable, hGood⟩]
    calc
      _ = timeHolderLrENorm 1 (1 + a) r
          (fun t x => ∫ s in (0 : ℝ)..min t T, f s x) := by
        unfold timeHolderLrENorm
        congr 1
        · exact iSup_congr fun t => iSup_congr fun ht =>
            congrArg (fun u => eLpNorm u r volume) (funext (hPrim t ht.1))
        · refine iSup_congr fun s => iSup_congr fun hs => iSup_congr fun t =>
            iSup_congr fun ht => ?_
          exact congrArg (fun u => eLpNorm u r volume / ENNReal.ofReal ((t - s) ^ (1 + a)))
            (congrArg₂ (· - ·) (funext (hPrim t (hs.1.trans ht.1.le))) (funext (hPrim s hs.1)))
      _ = _ := ordinaryTimeHolder_min_internal hT hγ r (fun t x => ∫ s in (0 : ℝ)..t, f s x)
  · have hgBad := fun h : AEStronglyMeasurable (Function.uncurry g)
        (((volume : Measure ℝ).restrict (Ioc 0 1)).prod volume) ∧ _ => hGood (hI.mp h.2)
    have hfBad := fun h : AEStronglyMeasurable (Function.uncurry f)
        (((volume : Measure ℝ).restrict (Ioc 0 T)).prod volume) ∧ _ => hGood h.2
    rw [timeRegLrENorm, ite_eq_left ha, ite_eq_right hgBad,
      timeRegLrENorm, ite_eq_left ha, ite_eq_right hfBad]

/-- Internal (#100; C3). Negative temporal regularity norms are jointly measurable at
a measurable short cap. -/
theorem measurable_ordinaryTimeRegAtCap_internal {X : Type*} [mX : MeasurableSpace X]
    [CompleteSpace E] [SecondCountableTopology E]
    (T : X → ℝ) (hTm : Measurable[mX, borel ℝ] T) (hT : ∀ x, T x ∈ Ioc 0 1)
    {a : ℝ} (ha₁ : -1 ≤ a) (ha : a < 0) {r : ℝ≥0∞} (hr₀ : r ≠ 0) (hr : r ≠ ⊤)
    (F : X → ℝ → Torus2 → E)
    (hF : Measurable[_, borel E] (fun p : X × ℝ × Torus2 => F p.1 p.2.1 p.2.2)) :
    Measurable[mX, borel ℝ≥0∞] (fun x => timeRegLrENorm (T x) a r (F x)) := by
  borelize E
  let G (x : X) := (Ioc 0 (T x)).indicator (F x)
  have hS : MeasurableSet {p : X × ℝ × Torus2 | p.2.1 ∈ Ioc 0 (T p.1)} :=
    (measurableSet_lt measurable_const measurable_snd.fst).inter
      (measurableSet_le measurable_snd.fst (hTm.comp measurable_fst))
  have hG : Measurable (fun p : X × ℝ × Torus2 => G p.1 p.2.1 p.2.2) := by
    convert hF.indicator hS using 1
    ext p
    by_cases hp : p.2.1 ∈ Ioc 0 (T p.1)
    · exact (congrFun (indicator_of_mem hp (F p.1)) p.2.2).trans
        (indicator_of_mem (show p ∈ {p | p.2.1 ∈ Ioc 0 (T p.1)} from hp)
          (fun p => F p.1 p.2.1 p.2.2)).symm
    · exact (congrFun (indicator_of_notMem hp (F p.1)) p.2.2).trans
        (indicator_of_notMem (show p ∉ {p | p.2.1 ∈ Ioc 0 (T p.1)} from hp)
          (fun p => F p.1 p.2.1 p.2.2)).symm
  have he (x : X) : timeRegLrENorm 1 a r (G x) = timeRegLrENorm (T x) a r (F x) :=
    ordinaryTimeReg_indicator_internal (hT x) ha₁ ha r (F x)
      (hF.comp (measurable_const.prodMk measurable_id))
  simpa only [he] using measurable_certificateTimeRegLrENorm_internal
    zero_lt_one ha₁ ha hr₀ hr G hG

end TemporalObservation

end YangMillsGlobal

namespace YangMillsGlobal.CertificateSize

section LevelObservers

variable {X Y : Type*} [mX : MeasurableSpace X]
variable {𝔤 E : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Conn" => OneFormVal 𝔤
local notation "XP" => (X × TestedWienerPath Y)
local notation "mXP" => (MeasurableSpace.prod mX MeasurableSpace.pi)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Internal (#100; C3). A measured field has measurable fixed-time evaluations. -/
private theorem measurable_ordinaryFieldEval_internal (F : Field X Y E) (t : ℝ) (x : Torus2) :
    Measurable[mXP, borel E] (fun p => F.value p t x) :=
  F.measured.comp (measurable_id.prodMk (measurable_const (a := (t, x))))


/-- Internal (#100; C3). A nondegenerate real interval has dense rational points,
including when one endpoint is irrational. -/
private theorem dense_ordinaryRatIcc_internal {a b : ℝ} (hab : a < b) :
    Dense {s : Icc a b | ∃ q : ℚ, (q : ℝ) = s} := by
  intro s
  rw [closure_subtype]
  have h := Rat.denseRange_cast.subset_closure_image_preimage_of_isOpen
    (s := Ioo a b) isOpen_Ioo
  have hs : Ioo a b ⊆ closure
      ((↑) '' {s : Icc a b | ∃ q : ℚ, (q : ℝ) = s} : Set ℝ) :=
    h.trans (closure_mono (by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨⟨q, Ioo_subset_Icc_self hq⟩, ⟨q, rfl⟩, rfl⟩))
  exact (closure_minimal hs isClosed_closure) ((closure_Ioo hab.ne).symm ▸ s.2)

/-- Internal (#100; C3). Use absolute rational source times and lags in the slab. -/
private noncomputable def ordinaryRationalSlabSup_internal {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.SeparableSpace α] [Nonempty α]
    (T H : ℝ) (f : ℝ → ℝ → α → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ q : ℚ, ⨆ r : ℚ, ⨆ j : ℕ,
    if (q : ℝ) ∈ Ioc 0 T ∧ (r : ℝ) ∈ Ioc 0 H
    then f q r (TopologicalSpace.denseSeq α j) else 0

/-- Internal (#100; C3). The rational supremum only reads the indicated slab. -/
private theorem ordinaryRationalSlabSup_congr_internal {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.SeparableSpace α] [Nonempty α]
    {T H : ℝ} {f g : ℝ → ℝ → α → ℝ≥0∞}
    (he : ∀ t ∈ Ioc 0 T, ∀ s ∈ Ioc 0 H, ∀ x, f t s x = g t s x) :
    ordinaryRationalSlabSup_internal T H f = ordinaryRationalSlabSup_internal T H g := by
  unfold ordinaryRationalSlabSup_internal
  refine iSup_congr fun q => iSup_congr fun r => iSup_congr fun j => ?_
  split_ifs with h
  · exact he q h.1 r h.2 _
  · rfl

/-- Internal (#100; C3). The moving terminal time bound is a measurable guard. -/
private theorem measurable_ordinaryRationalSlabSup_internal {α M : Type*} [TopologicalSpace α]
    [TopologicalSpace.SeparableSpace α] [Nonempty α] [mM : MeasurableSpace M]
    {T : M → ℝ} (hT : Measurable[mM, borel ℝ] T)
    {f : M → ℝ → ℝ → α → ℝ≥0∞}
    (hf : ∀ t s x, Measurable[mM, borel ℝ≥0∞] (fun b => f b t s x)) :
    Measurable[mM, borel ℝ≥0∞] (fun b => ordinaryRationalSlabSup_internal (T b) 1 (f b)) := by
  classical
  refine Measurable.iSup fun q => Measurable.iSup fun r => Measurable.iSup fun j => ?_
  by_cases h : 0 < (q : ℝ) ∧ (r : ℝ) ∈ Ioc 0 1
  · simpa only [mem_Ioc, h.1, h.2.1, h.2.2, true_and, and_true] using
      (hf q r (TopologicalSpace.denseSeq α j)).ite
        (measurableSet_le measurable_const hT) measurable_const
  · have he (b : M) : ¬ ((q : ℝ) ∈ Ioc 0 (T b) ∧ (r : ℝ) ∈ Ioc 0 1) :=
      fun hh => h ⟨hh.1.1, hh.2⟩
    simp only [he]
    exact measurable_const

/-- Internal (#100; C3). Positive-box continuity makes the rational slab supremum
exact at every point of the closed terminal faces. -/
private theorem ordinaryRationalSlabSup_eq_internal {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.SeparableSpace α] [Nonempty α] {T H : ℝ} {f : ℝ → ℝ → α → ℝ≥0∞}
    (hf : ∀ {a R : ℝ}, 0 < a → a ≤ T → 0 < R → 2 * R ≤ H →
      Continuous (fun p : (Icc a T × Icc R (2 * R)) × α => f p.1.1 p.1.2 p.2)) :
    ordinaryRationalSlabSup_internal T H f = ⨆ t ∈ Ioc 0 T, ⨆ s ∈ Ioc 0 H, ⨆ x, f t s x := by
  classical
  apply le_antisymm
  · refine iSup_le fun q => iSup_le fun r => iSup_le fun j => ?_
    split_ifs with h
    · exact le_iSup₂_of_le (q : ℝ) h.1 (le_iSup₂_of_le (r : ℝ) h.2 (le_iSup _ _))
    · exact zero_le
  · refine iSup₂_le fun t ht => iSup₂_le fun s hs => iSup_le fun x => ?_
    let a := t / 2
    let R := min (3 * s / 4) (H / 2)
    have ha : 0 < a := half_pos ht.1
    have hat : a < t := half_lt_self ht.1
    have hR : 0 < R := lt_min (by linarith [hs.1]) (half_pos (hs.1.trans_le hs.2))
    have hRs : R ≤ s := (min_le_left ..).trans (by linarith [hs.1])
    have hsR : s ≤ 2 * R := by
      by_cases h : 3 * s / 4 ≤ H / 2
      · dsimp only [R]; rw [min_eq_left h]; linarith [hs.1]
      · dsimp only [R]; rw [min_eq_right (le_of_not_ge h)]; linarith [hs.2]
    have hRH : 2 * R ≤ H := by linarith [min_le_right (3 * s / 4) (H / 2)]
    let D : Set ((Icc a T × Icc R (2 * R)) × α) :=
      ({u : Icc a T | ∃ q : ℚ, (q : ℝ) = u} ×ˢ
        {v : Icc R (2 * R) | ∃ r : ℚ, (r : ℝ) = v}) ×ˢ
        range (TopologicalSpace.denseSeq α)
    have hDense : Dense D :=
      ((dense_ordinaryRatIcc_internal (hat.trans_le ht.2)).prod
        (dense_ordinaryRatIcc_internal (by linarith))).prod (TopologicalSpace.denseRange_denseSeq α)
    let S := {p : (Icc a T × Icc R (2 * R)) × α |
      f p.1.1 p.1.2 p.2 ≤ ordinaryRationalSlabSup_internal T H f}
    have hClosed : IsClosed S := isClosed_le (hf ha (hat.le.trans ht.2) hR hRH) continuous_const
    have hDS : D ⊆ S := by
      rintro ⟨⟨u, v⟩, _⟩ ⟨⟨⟨q, hq⟩, ⟨r, hr⟩⟩, ⟨j, rfl⟩⟩
      have hu : (q : ℝ) ∈ Ioc 0 T := hq ▸ ⟨ha.trans_le u.2.1, u.2.2⟩
      have hv : (r : ℝ) ∈ Ioc 0 H := hr ▸ ⟨hR.trans_le v.2.1, v.2.2.trans hRH⟩
      change f u v _ ≤ _
      rw [← hq, ← hr]
      exact le_iSup_of_le q (le_iSup_of_le r (le_iSup_of_le j
        ((ite_eq_left ⟨hu, hv⟩).symm.le)))
    exact closure_minimal hDS hClosed (hDense ((⟨t, hat.le, ht.2⟩, ⟨s, hRs, hsR⟩), x))

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (#100; C3). Measurable space-time word observations recover the
solution-block norm wherever the words are the actual derivatives and the guard holds. -/
private theorem exists_measurable_ordinaryWordNormAt_internal
    {M E : Type*} [mM : MeasurableSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : M → ℝ → Torus2 → Conn)
    (T : M → ℝ) (hT : Measurable[mM, borel ℝ] T) (α η N : ℝ)
    (F : M → ℝ → Torus2 → E) (J : List (Option (Fin 2)) → M → ℝ → Torus2 → E)
    (hJ : ∀ w t x, Measurable[mM, borel E] (fun b => J w b t x)) :
    ∃ U : M → ℝ≥0∞, Measurable[mM, borel ℝ≥0∞] U ∧
      ∀ b, IsParabolicC10On act (B b) (T b) (F b) →
        (∀ w, parabolicOrder w ≤ 10 → ∀ t ∈ Ioc 0 (T b), ∀ x,
          J w b t x = spaceTimeDerivativeWord act (B b) (T b) (F b) w t x) →
        U b = solBlockNorm act (B b) (T b) α η N (F b) := by
  borelize E
  let O (w : List (Option (Fin 2))) (b : M) := ordinaryRationalSlabSup_internal (T b) 1
    (fun t _ x => ENNReal.ofReal (t ^ (-η / 2)) * ‖J w b t x‖ₑ)
  have hO (w : List (Option (Fin 2))) : Measurable[mM, borel ℝ≥0∞] (O w) :=
    measurable_ordinaryRationalSlabSup_internal hT fun t _ x =>
      measurable_const.mul (hJ w t x).enorm
  have hList (l : List (List (Option (Fin 2)))) :
      Measurable[mM, borel ℝ≥0∞] (fun b => (l.map fun w => O w b).sum) := by
    induction l with
    | nil => exact measurable_const
    | cons w l ih => exact (hO w).add ih
  refine ⟨fun b => ⨆ m : Fin 11, ENNReal.ofReal (N ^ (α - (m : ℕ))) *
    ((spaceTimeWords m).map fun w => O w b).sum, ?_, ?_⟩
  · exact Measurable.iSup fun m => measurable_const.mul (hList (spaceTimeWords m))
  · intro b hReg hEq
    rw [solBlockNorm, ite_eq_left hReg]
    have he (w : List (Option (Fin 2))) (hw : parabolicOrder w ≤ 10) :
        O w b = weightedWordSup act (B b) (T b) η (F b) w := by
      let g (t : ℝ) (x : Torus2) :=
        ENNReal.ofReal (t ^ (-η / 2)) * ‖spaceTimeDerivativeWord act (B b) (T b) (F b) w t x‖ₑ
      have hCont {a R : ℝ} (ha : 0 < a) :
          Continuous (fun p : (Icc a (T b) × Icc R (2 * R)) × Torus2 => g p.1.1 p.2) := by
        have ht : Continuous (fun p : (Icc a (T b) × Icc R (2 * R)) × Torus2 => (p.1.1 : ℝ)) :=
          continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
        have hWeight := ENNReal.continuous_ofReal.comp (ht.rpow_const (p := -η / 2)
          (fun p => Or.inl (ha.trans_le p.1.1.2.1).ne'))
        have hWord := ((hReg w hw).1.comp_continuous (ht.prodMk continuous_snd)
          (fun p => ⟨⟨ha.trans_le p.1.1.2.1, p.1.1.2.2⟩, mem_univ _⟩)).enorm
        exact hWeight.ennreal_mul hWord (fun _ => Or.inr enorm_ne_top)
          (fun _ => Or.inr ENNReal.ofReal_ne_top)
      calc
        _ = ordinaryRationalSlabSup_internal (T b) 1 (fun t _ x => g t x) :=
          ordinaryRationalSlabSup_congr_internal fun t ht _ _ x => by rw [hEq w hw t ht x]
        _ = ⨆ t ∈ Ioc 0 (T b), ⨆ s ∈ Ioc (0 : ℝ) 1, ⨆ x, g t x :=
          ordinaryRationalSlabSup_eq_internal (fun {_ _} ha _ _ _ => hCont ha)
        _ = _ := by simp only [biSup_const (nonempty_Ioc.mpr zero_lt_one), weightedWordSup, g]
    apply iSup_congr
    intro m
    unfold weightedSpaceTimeSup
    congr 2
    apply List.map_congr_left
    intro w hw
    exact he w (((mem_spaceTimeWords_iff m w).mp hw).le.trans (Nat.le_of_lt_succ m.isLt))

/-- Internal (#100; C3). Countably sampled words recover the solution-block norm
on its order-ten class, on any field agreeing with the observed values there. -/
private theorem exists_measurable_ordinaryFieldSolBlockAt_internal
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : X → ℝ → Torus2 → Conn)
    (hB : Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => B p.1 p.2.1 p.2.2))
    (F : Field X Y E) (T : X → ℝ) (hTm : Measurable[mX, borel ℝ] T) (α η N : ℝ) :
    ∃ O : XP → ℝ≥0∞, Measurable[mXP, borel ℝ≥0∞] O ∧
      ∀ p : XP, ∀ f : ℝ → Torus2 → E, EqOn (F.value p) f (Ioc 0 (T p.1)) →
        IsParabolicC10On act (B p.1) (T p.1) f →
        O p = solBlockNorm act (B p.1) (T p.1) α η N f := by
  let B₀ : Field X Y Conn := Field.deterministic B hB
  let J (w : List (Option (Fin 2))) := (Field.word act B₀ F w).value
  obtain ⟨U, hU, hEq⟩ := exists_measurable_ordinaryWordNormAt_internal
    act (fun p : XP => B p.1) (fun p : XP => T p.1) (hTm.comp measurable_fst) α η N F.value J
    fun w t x => measurable_ordinaryFieldEval_internal (Field.word act B₀ F w) t x
  refine ⟨U, hU, fun p f hf hReg => ?_⟩
  have hr : IsParabolicC10On act (B p.1) (T p.1) (F.value p) :=
    (isParabolicC10On_congr_Ioc hf).mpr hReg
  refine (hEq p hr fun w hw t ht x => ?_).trans (solBlockNorm_congr_Ioc α η N hf)
  exact congrFun (Field.word_eq act B₀ F (fun _ _ => rfl)
    (fun _ _ => rfl) hr w hw ht) x

/-- Internal (#100; C3). The rational exponents and measured derivative words
recover the modified solution-block norm on the order-ten class. -/
private theorem exists_measurable_ordinaryFieldModSolBlockAt_internal
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : X → ℝ → Torus2 → Conn)
    (hB : Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => B p.1 p.2.1 p.2.2))
    (F : Field X Y E) (ϰ : ℝ) {T : X → ℝ} {α N : ℝ}
    (hTm : Measurable[mX, borel ℝ] T)
    (hTime : ∀ a, -1 ≤ a → a < 0 → ∀ U : Field X Y E,
      Measurable[mXP, borel ℝ≥0∞]
        (fun p => timeRegLrENorm (T p.1) a (ENNReal.ofReal (rOf ϰ)) (U.value p)))
    (hα₁ : -1 < α) (hα : α < 0) (hN : 0 < N)
    :
    ∃ O : XP → ℝ≥0∞, Measurable[mXP, borel ℝ≥0∞] O ∧
      ∀ p : XP, ∀ f : ℝ → Torus2 → E, EqOn (F.value p) f (Ioc 0 (T p.1)) →
        IsParabolicC10On act (B p.1) (T p.1) f →
        O p = modSolBlockNorm act (B p.1) ϰ (T p.1) α N f := by
  obtain ⟨U₀, hU₀, hEq⟩ := exists_measurable_ordinaryFieldSolBlockAt_internal act B hB F T hTm α 0 N
  let B₀ : Field X Y Conn := Field.deterministic B hB
  let J (w : List (Option (Fin 2))) := Field.word act B₀ F w
  let r := ENNReal.ofReal (rOf ϰ)
  let M (a : ℚ) (m : Fin 11) (p : XP) :=
    ENNReal.ofReal (N ^ (-(a : ℝ) + α - (m : ℕ))) *
      ((spaceTimeWords m).map fun w => timeRegLrENorm (T p.1) ((a : ℝ) / 2) r ((J w).value p)).sum
  have hA {a : ℚ} (ha : (a : ℝ) ∈ Icc (-1 : ℝ) α) :
      -1 ≤ (a : ℝ) / 2 ∧ (a : ℝ) / 2 < 0 := by
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hList (a : ℚ) (ha : (a : ℝ) ∈ Icc (-1 : ℝ) α) (l : List (List (Option (Fin 2)))) :
      Measurable[mXP, borel ℝ≥0∞]
        (fun p => (l.map fun w => timeRegLrENorm (T p.1) ((a : ℝ) / 2) r ((J w).value p)).sum) := by
    induction l with
    | nil => exact measurable_const
    | cons w l ih =>
      exact (hTime _ (hA ha).1 (hA ha).2 (J w)).add ih
  refine ⟨fun p => U₀ p + ⨆ a : ℚ, ⨆ (_ : (a : ℝ) ∈ Icc (-1 : ℝ) α), ⨆ m : Fin 11, M a m p,
    hU₀.add (Measurable.iSup fun a => Measurable.iSup fun ha =>
      Measurable.iSup fun m => measurable_const.mul (hList a ha (spaceTimeWords m))), ?_⟩
  intro p f hp hf
  change U₀ p + (⨆ a : ℚ, ⨆ (_ : (a : ℝ) ∈ Icc (-1 : ℝ) α), ⨆ m : Fin 11, M a m p) = _
  rw [modSolBlockNorm_eq_rational_internal act (B p.1) ϰ (T p.1) hα₁ hα hN f, hEq p f hp hf]
  congr 1
  refine iSup_congr fun a => iSup_congr fun ha => iSup_congr fun m => congrArg (_ * ·) ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  have hw' := (((mem_spaceTimeWords_iff m w).mp hw).le.trans (Nat.le_of_lt_succ m.isLt))
  exact timeRegLrENorm_congr_of_neg r (hA ha).2
    (Field.word_eq act B₀ F (fun _ _ => rfl) hp hf w hw')

/-- Internal (#100; C3). The solution-norm supremum reads precisely the admitted
dyadic bands, with order-ten regularity on those bands. -/
private theorem exists_measurable_ordinaryFieldSolNormAt_internal
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : X → ℝ → Torus2 → Conn)
    (hB : Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => B p.1 p.2.1 p.2.2))
    (F : ℕ → Field X Y E) (T : X → ℝ) (hTm : Measurable[mX, borel ℝ] T)
    (hScale : Measurable[mX, borel ℝ] (lowDyadicScale ∘ T)) (α η : ℝ) :
    ∃ O : XP → ℝ≥0∞, Measurable[mXP, borel ℝ≥0∞] O ∧
      ∀ p : XP, ∀ f : ℕ → ℝ → Torus2 → E, (∀ j, EqOn ((F j).value p) (f j) (Ioc 0 (T p.1))) →
        (∀ j, lowDyadicScale (T p.1) ≤ (2 : ℝ) ^ j → IsParabolicC10On act (B p.1) (T p.1) (f j)) →
        O p = solNorm act (B p.1) (T p.1) α η f := by
  choose U hUm hU using fun j : ℕ =>
    exists_measurable_ordinaryFieldSolBlockAt_internal act B hB (F j) T hTm α η ((2 : ℝ) ^ j)
  refine ⟨fun p => ⨆ j : ℕ, if lowDyadicScale (T p.1) ≤ (2 : ℝ) ^ j then U j p else 0,
    ?_, ?_⟩
  · exact Measurable.iSup fun j =>
      (hUm j).ite (measurableSet_le (hScale.comp measurable_fst) measurable_const) measurable_const
  intro p f hf h
  unfold solNorm
  refine iSup_congr fun j => ?_
  by_cases hj : lowDyadicScale (T p.1) ≤ (2 : ℝ) ^ j
  · simp only [ite_eq_left hj, iSup_pos hj, hU j p (f j) (hf j) (h j hj)]
  · simp only [ite_eq_right hj, iSup_neg hj, bot_eq_zero]

/-- Internal (#100; C3). The modified solution norm reads the admitted bands
and their negative temporal norms on the order-ten class. -/
private theorem exists_measurable_ordinaryFieldModSolNormAt_internal
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : X → ℝ → Torus2 → Conn)
    (hB : Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => B p.1 p.2.1 p.2.2))
    (F : ℕ → Field X Y E) (ϰ : ℝ) {T : X → ℝ} {α : ℝ}
    (hTm : Measurable[mX, borel ℝ] T)
    (hScale : Measurable[mX, borel ℝ] (lowDyadicScale ∘ T))
    (hTime : ∀ a, -1 ≤ a → a < 0 → ∀ U : Field X Y E,
      Measurable[mXP, borel ℝ≥0∞]
        (fun p => timeRegLrENorm (T p.1) a (ENNReal.ofReal (rOf ϰ)) (U.value p)))
    (hα₁ : -1 < α) (hα : α < 0) :
    ∃ O : XP → ℝ≥0∞, Measurable[mXP, borel ℝ≥0∞] O ∧
      ∀ p : XP, ∀ f : ℕ → ℝ → Torus2 → E, (∀ j, EqOn ((F j).value p) (f j) (Ioc 0 (T p.1))) →
        (∀ j, lowDyadicScale (T p.1) ≤ (2 : ℝ) ^ j → IsParabolicC10On act (B p.1) (T p.1) (f j)) →
        O p = modSolNorm act (B p.1) ϰ (T p.1) α f := by
  choose U hUm hU using fun j : ℕ =>
    exists_measurable_ordinaryFieldModSolBlockAt_internal act B hB (F j) ϰ
      (N := (2 : ℝ) ^ j) hTm hTime hα₁ hα (by positivity)
  refine ⟨fun p => ⨆ j : ℕ, if lowDyadicScale (T p.1) ≤ (2 : ℝ) ^ j then U j p else 0,
    ?_, ?_⟩
  · exact Measurable.iSup fun j =>
      (hUm j).ite (measurableSet_le (hScale.comp measurable_fst) measurable_const) measurable_const
  intro p f hf h
  unfold modSolNorm
  refine iSup_congr fun j => ?_
  by_cases hj : lowDyadicScale (T p.1) ≤ (2 : ℝ) ^ j
  · simp only [ite_eq_left hj, iSup_pos hj, hU j p (f j) (hf j) (h j hj)]
  · simp only [ite_eq_right hj, iSup_neg hj, bot_eq_zero]

section Enhancement

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

local notation "Noise" => NoiseSpace 𝔤 V
local notation "Noise₂" => (Noise ⊗[ℝ] Noise)
local notation "Noise₃" => (Noise₂ ⊗[ℝ] Noise)
local notation "Input" => (X × TestedWienerPath Noise)

/-- Internal (#100; C3). Recover a cutoff level's possibly infinite enhancement size
from its observed fields and order-ten regularity of the solution blocks. -/
theorem exists_measurable_ordinaryLevelSizeAt_internal
    (S : YMHSetting n 𝔤 V) (B : X → ℝ → Torus2 → Conn)
    (hB : Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => B p.1 p.2.1 p.2.2))
    (L : ℕ → Field X Noise Noise) (Q J : ℕ → Field X Noise Conn) (M : ℕ → Field X Noise V)
    (F : DerivativeFields X 𝔤 V) (P : Fin 2 → Fin 2 → Field X Noise Noise₂)
    (F₂ : Field X Noise Noise₂) (F₃ : Field X Noise Noise₃)
    (ϰ : ℝ) (T : X → ℝ) (hTm : Measurable[mX, borel ℝ] T)
    (hScale : Measurable[mX, borel ℝ] (lowDyadicScale ∘ T))
    (hT : ∀ b, T b ∈ Ioc 0 1) (hr : 0 < rOf ϰ)
    (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    (hθ : 0 < thetaOf ϰ) (hθ' : thetaOf ϰ ≤ 1) :
    ∃ O : Input → ℝ≥0∞, Measurable[mXP, borel ℝ≥0∞] O ∧
      ∀ p : Input, ∀ D : EnhancedData 𝔤 V,
        (∀ j, EqOn ((L j).value p) (D.ansatz.linear j) (Ioc 0 (T p.1))) →
        (∀ j, EqOn ((Q j).value p) (D.ansatz.quadraticConn j) (Ioc 0 (T p.1))) →
        (∀ j, EqOn ((J j).value p) (D.ansatz.quadraticHiggsCurrent j) (Ioc 0 (T p.1))) →
        (∀ j, EqOn ((M j).value p) (D.ansatz.quadraticMixed j) (Ioc 0 (T p.1))) →
        EnhancedDerivative.agreesOn (F.atInput p) D.derivative (Ioc 0 (T p.1)) →
        (∀ i l, EqOn ((P i l).value p) (D.paracontrolled i l) (Ioc 0 (T p.1))) →
        EqOn (F₂.value p) D.powerTwo (Ioc 0 (T p.1)) →
        EqOn (F₃.value p) D.powerThree (Ioc 0 (T p.1)) →
        (∀ j, lowDyadicScale (T p.1) ≤ (2 : ℝ) ^ j →
          IsParabolicC10On (yAct S) (B p.1) (T p.1) (D.ansatz.linear j) ∧
          IsParabolicC10On (oneFormAct S.bracket) (B p.1) (T p.1) (D.ansatz.quadraticConn j) ∧
          IsParabolicC10On (oneFormAct S.bracket) (B p.1) (T p.1)
            (D.ansatz.quadraticHiggsCurrent j) ∧
          IsParabolicC10On (higgsAct S) (B p.1) (T p.1) (D.ansatz.quadraticMixed j)) →
        O p = enhancedDataSize S (B p.1) ϰ (T p.1) D := by
  let κ := kappaOf ϰ
  let θ := thetaOf ϰ
  let r := ENNReal.ofReal (rOf ϰ)
  let A := oneFormAct S.bracket
  let H := higgsAct S
  have hTr : ∀ p : Input, T p.1 ∈ Ioc 0 1 := fun p => hT p.1
  obtain ⟨oL, hmL, heL⟩ := exists_measurable_ordinaryFieldModSolNormAt_internal (yAct S) B hB L ϰ
    (α := -κ) hTm hScale
    (fun _ ha₁ ha F => measurable_ordinaryTimeRegAtCap_internal
      (fun p : Input => T p.1) (hTm.comp measurable_fst) hTr ha₁ ha
      (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top F.value F.measured)
    (by linarith) (neg_lt_zero.mpr hκ)
  obtain ⟨oQ, hmQ, heQ⟩ :=
    exists_measurable_ordinaryFieldSolNormAt_internal A B hB Q T hTm hScale (1 - 2 * κ) 0
  obtain ⟨oJ, hmJ, heJ⟩ :=
    exists_measurable_ordinaryFieldSolNormAt_internal A B hB J T hTm hScale (1 - 2 * κ) 0
  obtain ⟨oM, hmM, heM⟩ :=
    exists_measurable_ordinaryFieldSolNormAt_internal H B hB M T hTm hScale (1 - 2 * κ) 0
  let f₁ (p : Input) := timeRegLrENorm (T p.1) (-θ) r (F.connBracket.value p)
  let f₂ (p : Input) := timeRegLrENorm (T p.1) (-θ) r (F.higgsCurrentBracket.value p)
  let f₃ (p : Input) := timeRegLrENorm (T p.1) (-θ) r (F.mixedCurrent.value p)
  let f₄ (p : Input) := timeRegLrENorm (T p.1) (-θ) r (F.connHiggs.value p)
  let f₅ (p : Input) := timeRegLrENorm (T p.1) (-θ) r (F.higgsCurrentHiggs.value p)
  let f₆ (p : Input) := timeRegLrENorm (T p.1) (-θ) r (F.divConnMixed.value p)
  let g (i l : Fin 2) (p : Input) := timeRegLrENorm (T p.1) (-θ) r ((P i l).value p)
  let w₂ (p : Input) := timeRegLrENorm (T p.1) (-κ) r (F₂.value p)
  let w₃ (p : Input) := timeRegLrENorm (T p.1) (-3 * κ / 2) r (F₃.value p)
  refine ⟨fun p => oL p + (oQ p) ^ (1 / 2 : ℝ) + (oJ p) ^ (1 / 2 : ℝ) +
    (oM p) ^ (1 / 2 : ℝ) + (f₁ p + f₂ p + f₃ p + f₄ p + f₅ p + f₆ p) ^ (1 / 3 : ℝ) +
    (∑ i : Fin 2, ∑ l : Fin 2, g i l p) ^ (1 / 2 : ℝ) +
    (w₂ p) ^ (1 / 2 : ℝ) + (w₃ p) ^ (1 / 3 : ℝ), ?_, ?_⟩
  · have hθ₁ : -1 ≤ -θ := by linarith
    have hθ₂ : -θ < 0 := neg_lt_zero.mpr hθ
    have hf₁ : Measurable[mXP, borel ℝ≥0∞] f₁ :=
      measurable_ordinaryTimeRegAtCap_internal
        (fun p : Input => T p.1) (hTm.comp measurable_fst) hTr hθ₁ hθ₂
        (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
        F.connBracket.value F.connBracket.measured
    have hf₂ : Measurable[mXP, borel ℝ≥0∞] f₂ :=
      measurable_ordinaryTimeRegAtCap_internal
        (fun p : Input => T p.1) (hTm.comp measurable_fst) hTr hθ₁ hθ₂
        (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
        F.higgsCurrentBracket.value F.higgsCurrentBracket.measured
    have hf₃ : Measurable[mXP, borel ℝ≥0∞] f₃ :=
      measurable_ordinaryTimeRegAtCap_internal
        (fun p : Input => T p.1) (hTm.comp measurable_fst) hTr hθ₁ hθ₂
        (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
        F.mixedCurrent.value F.mixedCurrent.measured
    have hf₄ : Measurable[mXP, borel ℝ≥0∞] f₄ :=
      measurable_ordinaryTimeRegAtCap_internal
        (fun p : Input => T p.1) (hTm.comp measurable_fst) hTr hθ₁ hθ₂
        (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top F.connHiggs.value F.connHiggs.measured
    have hf₅ : Measurable[mXP, borel ℝ≥0∞] f₅ :=
      measurable_ordinaryTimeRegAtCap_internal
        (fun p : Input => T p.1) (hTm.comp measurable_fst) hTr hθ₁ hθ₂
        (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
        F.higgsCurrentHiggs.value F.higgsCurrentHiggs.measured
    have hf₆ : Measurable[mXP, borel ℝ≥0∞] f₆ :=
      measurable_ordinaryTimeRegAtCap_internal
        (fun p : Input => T p.1) (hTm.comp measurable_fst) hTr hθ₁ hθ₂
        (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
        F.divConnMixed.value F.divConnMixed.measured
    have hf := ((((hf₁.add hf₂).add hf₃).add hf₄).add hf₅).add hf₆
    have hw₂ : Measurable[mXP, borel ℝ≥0∞] w₂ :=
      measurable_ordinaryTimeRegAtCap_internal
        (fun p : Input => T p.1) (hTm.comp measurable_fst) hTr (by linarith) (neg_lt_zero.mpr hκ)
        (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top F₂.value F₂.measured
    have hw₃ : Measurable[mXP, borel ℝ≥0∞] w₃ :=
      measurable_ordinaryTimeRegAtCap_internal
        (fun p : Input => T p.1) (hTm.comp measurable_fst) hTr (by linarith) (by linarith)
        (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top F₃.value F₃.measured
    have hg := Finset.measurable_sum (Finset.univ : Finset (Fin 2)) fun i _ =>
      Finset.measurable_sum (Finset.univ : Finset (Fin 2)) fun l _ =>
        measurable_ordinaryTimeRegAtCap_internal
          (fun p : Input => T p.1) (hTm.comp measurable_fst) hTr hθ₁ hθ₂
          (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top (P i l).value (P i l).measured
    have hq := ((hmL.add (hmQ.pow_const (1 / 2 : ℝ))).add (hmJ.pow_const (1 / 2 : ℝ))).add
      (hmM.pow_const (1 / 2 : ℝ))
    exact (((hq.add (hf.pow_const _)).add (hg.pow_const _)).add (hw₂.pow_const _)).add
      (hw₃.pow_const _)
  · intro p D hL hQ hJ hM hF hP h₂ h₃ hSmooth
    obtain ⟨h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆⟩ := hF
    simp only [DerivativeFields.atInput] at h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆
    have hθneg : -θ < 0 := neg_lt_zero.mpr hθ
    have hp (i l : Fin 2) : g i l p = timeRegLrENorm (T p.1) (-θ) r (D.paracontrolled i l) :=
      timeRegLrENorm_congr_of_neg r hθneg (hP i l)
    simp only [heL p _ hL (fun j hj => (hSmooth j hj).1),
      heQ p _ hQ (fun j hj => (hSmooth j hj).2.1),
      heJ p _ hJ (fun j hj => (hSmooth j hj).2.2.1),
      heM p _ hM (fun j hj => (hSmooth j hj).2.2.2),
      f₁, f₂, f₃, f₄, f₅, f₆, w₂, w₃, hp,
      timeRegLrENorm_congr_of_neg r hθneg h₁₁, timeRegLrENorm_congr_of_neg r hθneg h₁₂,
      timeRegLrENorm_congr_of_neg r hθneg h₁₃, timeRegLrENorm_congr_of_neg r hθneg h₁₄,
      timeRegLrENorm_congr_of_neg r hθneg h₁₅, timeRegLrENorm_congr_of_neg r hθneg h₁₆,
      timeRegLrENorm_congr_of_neg r (show -κ < 0 from neg_lt_zero.mpr hκ) h₂,
      timeRegLrENorm_congr_of_neg r (show -3 * κ / 2 < 0 by linarith) h₃]
    rfl

end Enhancement

end LevelObservers

section LinearConvergence

variable {X E : Type*} [mX : MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]

omit [SecondCountableTopology E] in
/-- Internal (#100; C3). The heat series is jointly continuous at positive heat times
for a distribution. -/
private theorem continuousOn_ordinaryHeatFlow_internal {u : TestDual E} (hu : IsDistribution u) :
    ContinuousOn (fun p : ℝ × Torus2 => heatFlow p.1 u p.2) (Ioi 0 ×ˢ univ) := by
  apply continuousOn_of_locally_continuousOn
  intro p hp
  let δ := p.1 / 2
  have hδ : 0 < δ := half_pos hp.1
  refine ⟨Ioi δ ×ˢ univ, isOpen_Ioi.prod isOpen_univ,
    ⟨half_lt_self hp.1, mem_univ _⟩, ?_⟩
  have h : ContinuousOn (fun z : ℝ × Torus2 => heatFlow z.1 u z.2)
      (Ioi δ ×ˢ univ) := by
    unfold heatFlow
    apply ContinuousOn.const_smul
    refine continuousOn_tsum (fun k => ?_) (hu.summable_heatWeight_mul_norm_add hδ) ?_
    · refine Continuous.continuousOn ?_
      have hc := (continuous_testFunction (trigCos k)).comp
        (continuous_snd : Continuous (Prod.snd : ℝ × Torus2 → Torus2))
      have hs := (continuous_testFunction (trigSin k)).comp
        (continuous_snd : Continuous (Prod.snd : ℝ × Torus2 → Torus2))
      exact (Real.continuous_exp.comp (continuous_fst.neg.mul continuous_const)).smul
        ((hc.smul continuous_const).add (hs.smul continuous_const))
    · intro k z hz
      have hCos : |(freqAngle k z.2).cos| ≤ 1 :=
        Real.Angle.induction_on (freqAngle k z.2) fun x => by
          rw [Real.Angle.cos_coe]
          exact Real.abs_cos_le_one x
      have hSin : |(freqAngle k z.2).sin| ≤ 1 :=
        Real.Angle.induction_on (freqAngle k z.2) fun x => by
          rw [Real.Angle.sin_coe]
          exact Real.abs_sin_le_one x
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul (Real.exp_le_exp.mpr ?_) ?_ (norm_nonneg _) (Real.exp_pos _).le
      · exact mul_le_mul_of_nonneg_right (neg_le_neg hz.1.le) (by positivity)
      · refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        simpa only [one_mul] using
          add_le_add (mul_le_mul_of_nonneg_right hCos (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hSin (norm_nonneg _))
  exact h.mono inter_subset_right

/-- Internal (#100; C3). The negative Hölder norm of distribution-valued data
is a measurable countable supremum of tested heat evaluations. -/
private theorem exists_measurable_ordinaryNegNorm_internal {α : ℝ} (hα : α < 0)
    (u : X → TestDual E)
    (hcos : ∀ k, Measurable[mX, borel E] (fun b => u b (trigCos k)))
    (hsin : ∀ k, Measurable[mX, borel E] (fun b => u b (trigSin k))) :
    ∃ D : X → ℝ≥0∞, Measurable[mX, borel ℝ≥0∞] D ∧
      ∀ b, IsDistribution (u b) → D b = negHolderNorm α (u b) := by
  borelize E
  let I := Ioc (0 : ℝ) 1 × Torus2
  let f (p : I) (b : X) :=
    ENNReal.ofReal ((p.1 : ℝ) ^ (-α / 2)) * ‖heatFlow p.1 (u b) p.2‖ₑ
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense I
  let : Countable D := hDc.to_subtype
  have hfm (p : I) : Measurable[mX, borel ℝ≥0∞] (f p) :=
    measurable_const.mul (measurable_certificateHeatFlow_internal u hcos hsin _ _).enorm
  refine ⟨fun b => ⨆ p : D, f p b, Measurable.iSup (fun p => hfm p), fun b hu => Eq.symm ?_⟩
  · have hcont : Continuous fun p : I => f p b := by
      have ht : Continuous fun p : I => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
      have hpow := ht.rpow_const (p := -α / 2) (fun p => Or.inl p.1.2.1.ne')
      have hheat := (continuousOn_ordinaryHeatFlow_internal hu).comp_continuous
        (ht.prodMk continuous_snd) (fun p => ⟨p.1.2.1, mem_univ _⟩)
      exact (ENNReal.continuous_ofReal.comp hpow).ennreal_mul hheat.enorm
        (fun _ => Or.inr enorm_ne_top) (fun _ => Or.inr ENNReal.ofReal_ne_top)
    rw [negHolderNorm, ite_eq_left ⟨hα, hu⟩, ← iSup_subtype'' (Ioc (0 : ℝ) 1), iSup_prod']
    change (⨆ p : I, f p b) = ⨆ p : D, f p b
    apply le_antisymm _ (iSup_le fun p : D => le_iSup (fun z : I => f z b) (p : I))
    have hclosed : IsClosed {p : I | f p b ≤ ⨆ z : D, f z b} :=
      isClosed_le hcont continuous_const
    have hsub : D ⊆ {p : I | f p b ≤ ⨆ z : D, f z b} :=
      fun z hz => le_iSup (fun p : D => f p b) ⟨z, hz⟩
    have hall := closure_minimal hsub hclosed
    rw [hDd.closure_eq] at hall
    exact iSup_le fun z => hall (mem_univ z)

/-- Internal (#100; C3). Uniform convergence preserves negative Hölder continuity. -/
private theorem ordinaryContNegHolder_of_uniform_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α : ℝ} (hα : α < 0) {I : Set ℝ} {F : ℕ → ℝ → TestDual E} {u : ℝ → TestDual E}
    (hF : ∀ k, IsContNegHolderOn α I (F k)) (hu : ∀ s ∈ I, IsDistribution (u s))
    (hLim : TendstoNegHolderUniformlyOn α I F u atTop) :
    IsContNegHolderOn α I u := by
  have hDist (s : ℝ) (hs : s ∈ I) (k : ℕ) :
      negHolderNorm α (F k s - u s) ≤ ⨆ t ∈ I, negHolderNorm α (F k t - u t) :=
    le_iSup₂_of_le s hs le_rfl
  refine ⟨fun t ht => mem_negHolderSpace_of_tendsto_negHolderNorm hα (fun k => (hF k).1 t ht)
    (hu t ht) (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
        (fun _ => zero_le) (fun k => hDist t ht k)), fun t ht => ?_⟩
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hε₂ : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hε₄ : 0 < ε / 2 / 2 := ENNReal.half_pos hε₂.ne'
  obtain ⟨k, hk⟩ := (ENNReal.tendsto_nhds_zero.mp hLim _ hε₄).exists
  have hFk (s : ℝ) (hs : s ∈ I) : IsDistribution (F k s) := ((hF k).1 s hs).1
  filter_upwards [eventually_mem_nhdsWithin,
    ENNReal.tendsto_nhds_zero.mp ((hF k).2 t ht) _ hε₂] with s hs hc
  have hrev : negHolderNorm α (u s - F k s) ≤ ε / 2 / 2 := by
    rw [← neg_sub (F k s) (u s), negHolderNorm_neg]
    exact (hDist s hs k).trans hk
  calc
    _ ≤ negHolderNorm α (u s - F k s) + negHolderNorm α (F k s - u t) :=
      negHolderNorm_sub_triangle hα (hu s hs) (hu t ht) (hFk s hs)
    _ ≤ negHolderNorm α (u s - F k s) +
        (negHolderNorm α (F k s - F k t) + negHolderNorm α (F k t - u t)) :=
      add_le_add le_rfl (negHolderNorm_sub_triangle hα (hFk s hs) (hu t ht) (hFk t ht))
    _ ≤ ε / 2 / 2 + (ε / 2 + ε / 2 / 2) :=
      add_le_add hrev (add_le_add hc ((hDist t ht k).trans hk))
    _ = ε := by rw [add_left_comm, ENNReal.add_halves, ENNReal.add_halves]

/-- Internal (#100; C3). A uniformly Cauchy sequence of continuous negative Hölder
paths converges uniformly to a continuous path with the same zero initial value. -/
private theorem ordinaryLinearUniformLimit_internal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {κ T : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2) (hT : 0 < T)
    (F : ℕ → ℝ → TestDual E)
    (hF : ∀ m, IsContNegHolderOn (-κ) (Icc 0 T) (F m)) (hZero : ∀ m, F m 0 = 0)
    (hc : Tendsto (fun mm : ℕ × ℕ => ⨆ t ∈ Icc 0 T,
      negHolderNorm (-κ) (F mm.1 t - F mm.2 t)) atTop (𝓝 0)) :
    ∃ U, IsContNegHolderOn (-κ) (Icc 0 T) U ∧ U 0 = 0 ∧
      TendstoNegHolderUniformlyOn (-κ) (Icc 0 T) F U atTop := by
  classical
  let I := Icc (0 : ℝ) T
  have hα : -κ < 0 := neg_lt_zero.mpr hκ
  have hd {t : ℝ} (ht : t ∈ I) (n m : ℕ) :
      negHolderNorm (-κ) (F n t - F m t) ≤
        ⨆ s ∈ I, negHolderNorm (-κ) (F n s - F m s) :=
    le_iSup₂_of_le t ht le_rfl
  have hUniform (ε : ℝ≥0∞) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ I, negHolderNorm (-κ) (F n t - F m t) ≤ ε := by
    obtain ⟨⟨n₀, m₀⟩, hnm⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 hc ε hε)
    refine ⟨max n₀ m₀, fun n hn m hm t ht => (hd ht n m).trans ?_⟩
    exact hnm (n, m) ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hm⟩
  have hExist (t : I) := exists_mem_negHolderSpace_limit_of_cauchy hκ hκ₂
    (fun m => F m t) (fun m => (hF m).1 t t.2) (fun ε hε => by
      obtain ⟨N, hN⟩ := hUniform (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
      exact ⟨N, fun n hn m hm => hN n hn m hm t t.2⟩)
  choose u hu hU using hExist
  let U (t : ℝ) := if ht : t ∈ I then u ⟨t, ht⟩ else 0
  have huD (t : ℝ) (ht : t ∈ I) : IsDistribution (U t) := by
    simpa only [U, dite_eq_left ht] using (hu ⟨t, ht⟩).1
  have huLim (t : ℝ) (ht : t ∈ I) :
      Tendsto (fun m => negHolderNorm (-κ) (F m t - U t)) atTop (𝓝 0) := by
    simpa only [U, dite_eq_left ht] using hU ⟨t, ht⟩
  have hLim : TendstoNegHolderUniformlyOn (-κ) I F U atTop := by
    apply ENNReal.tendsto_nhds_zero.2
    intro ε hε
    obtain ⟨N, hN⟩ := hUniform ε hε
    apply eventually_atTop.2
    refine ⟨N, fun n hn => iSup₂_le fun t ht => ?_⟩
    have hsum := tendsto_const_nhds (x := ε) |>.add (huLim t ht)
    have hle : ∀ᶠ m in atTop, negHolderNorm (-κ) (F n t - U t) ≤
        ε + negHolderNorm (-κ) (F m t - U t) := by
      filter_upwards [eventually_ge_atTop N] with m hm
      exact (negHolderNorm_sub_triangle hα ((hF n).1 t ht).1 (huD t ht)
        ((hF m).1 t ht).1).trans (add_le_add (hN n hn m hm t ht) le_rfl)
    simpa only [add_zero] using le_of_tendsto_of_tendsto tendsto_const_nhds hsum hle
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, hT.le⟩
  refine ⟨U, ordinaryContNegHolder_of_uniform_internal hα hF huD hLim, ?_, hLim⟩
  have hD0 : IsDistribution (0 : TestDual E) := ⟨0, 0, fun _ => by simp⟩
  have hN0 : negHolderNorm (-κ) (0 : TestDual E) = 0 := by
    simp [negHolderNorm, hα, hD0, heatFlow]
  apply eq_of_tendsto_negHolderNorm hα (u := fun m => F m 0)
    (fun m => ((hF m).1 0 h0).1) (huD 0 h0) hD0 (huLim 0 h0)
  simpa only [hZero, sub_zero, hN0] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))

/-- Internal (#100; C3). Rational times recover the closed-slab supremum of a distance. -/
private theorem ordinaryRationalDistanceSup_internal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {α T : ℝ}
    (hα : α < 0) (hT : 0 < T) {f g : ℝ → TestDual E}
    (hf : IsContNegHolderOn α (Icc 0 T) f) (hg : IsContNegHolderOn α (Icc 0 T) g)
    (N : ℚ → ℝ≥0∞) (hN : ∀ q : ℚ, (q : ℝ) ∈ Icc 0 T →
      N q = negHolderNorm α (f q - g q)) :
    (⨆ q : ℚ, if (q : ℝ) ∈ Icc 0 T then N q else 0) =
      ⨆ t ∈ Icc 0 T, negHolderNorm α (f t - g t) := by
  classical
  let I := Icc (0 : ℝ) T
  let R : Set ℝ := {s | s ∈ I ∧ ∃ q : ℚ, (q : ℝ) = s}
  let D : ℝ≥0∞ := ⨆ q : ℚ, if (q : ℝ) ∈ I then N q else 0
  change D = _
  apply le_antisymm
  · apply iSup_le
    intro q
    split_ifs with hq
    · rw [hN q hq]
      exact le_iSup₂_of_le (q : ℝ) hq le_rfl
    · exact zero_le
  · refine iSup₂_le fun t ht => ?_
    have hDense : t ∈ closure R := by
      have hd := dense_ordinaryRatIcc_internal hT (⟨t, ht⟩ : I)
      rw [closure_subtype] at hd
      refine closure_mono ?_ hd
      rintro _ ⟨u, ⟨q, hq⟩, rfl⟩
      exact ⟨u.2, q, hq⟩
    let : NeBot (𝓝[R] t) := mem_closure_iff_nhdsWithin_neBot.mp hDense
    have hsub : R ⊆ I := fun _ hs => hs.1
    have h₁ : Tendsto (fun s => negHolderNorm α (f t - f s)) (𝓝[R] t) (𝓝 0) := by
      have h := ((hf).2 t ht).mono_left (nhdsWithin_mono _ hsub)
      exact h.congr fun s => by rw [← neg_sub (f s) (f t), negHolderNorm_neg]
    have h₂ := ((hg).2 t ht).mono_left (nhdsWithin_mono _ hsub)
    have hsum := (h₁.add (tendsto_const_nhds (x := D))).add h₂
    have hb : ∀ᶠ s in 𝓝[R] t, negHolderNorm α (f t - g t) ≤
        negHolderNorm α (f t - f s) + D +
          negHolderNorm α (g s - g t) := by
      filter_upwards [eventually_mem_nhdsWithin] with s hs
      obtain ⟨hs, q, rfl⟩ := hs
      have hq : negHolderNorm α (f q - g q) ≤ D := by
        rw [← hN q hs]
        exact le_iSup_of_le q (by rw [ite_eq_left hs])
      have ht₁ := (hf.1 t ht).1
      have ht₂ := (hg.1 t ht).1
      have hq₁ := (hf.1 _ hs).1
      have hq₂ := (hg.1 _ hs).1
      exact (negHolderNorm_sub_triangle hα ht₁ ht₂ hq₂).trans
        (add_le_add ((negHolderNorm_sub_triangle hα ht₁ hq₂ hq₁).trans (add_le_add le_rfl hq))
          le_rfl)
    simpa only [zero_add, add_zero] using ge_of_tendsto hsum hb

/-- Internal (#100; C3). Countable time tests detect uniform convergence of the observed
negative Hölder paths on a variable closed slab. -/
theorem exists_ordinaryLinearCauchyEvent_internal {M E : Type*} [mM : MeasurableSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2)
    (cap : M → ℝ≥0) (hcap : Measurable[mM] cap) (hT : ∀ x, 0 < (cap x : ℝ))
    (A : ℕ → ℝ≥0 → M → TestDual E)
    (hA : ∀ m t φ, Measurable[mM, borel E] (fun x => A m t x φ)) :
    ∃ C : Set M, MeasurableSet[mM] C ∧ ∀ x,
      let F (m : ℕ) (t : ℝ) := A m t.toNNReal x
      (∀ m, IsContNegHolderOn (-κ) (Icc 0 (cap x : ℝ)) (F m)) →
      (∀ m, F m 0 = 0) →
      (x ∈ C ↔ ∃ U, IsContNegHolderOn (-κ) (Icc 0 (cap x : ℝ)) U ∧ U 0 = 0 ∧
        TendstoNegHolderUniformlyOn (-κ) (Icc 0 (cap x : ℝ)) F U atTop) := by
  classical
  borelize E
  have hα : -κ < 0 := neg_lt_zero.mpr hκ
  choose N hNm hN using fun (mm : ℕ × ℕ) (q : ℚ) => exists_measurable_ordinaryNegNorm_internal hα
    (fun x : M => A mm.1 (q : ℝ).toNNReal x - A mm.2 (q : ℝ).toNNReal x)
    (fun k => (hA mm.1 _ _).sub (hA mm.2 _ _)) (fun k => (hA mm.1 _ _).sub (hA mm.2 _ _))
  let d (mm : ℕ × ℕ) (x : M) := ⨆ q : ℚ, if (q : ℝ) ∈ Icc 0 (cap x : ℝ)
    then N mm q x else 0
  have hdm (mm : ℕ × ℕ) : Measurable[mM, borel ℝ≥0∞] (d mm) := by
    refine Measurable.iSup fun q => (hNm mm q).ite ?_ measurable_const
    exact MeasurableSet.inter (MeasurableSet.const _)
      (measurableSet_le measurable_const (measurable_coe_nnreal_real.comp hcap))
  let C : Set M := {x | Tendsto (fun mm => d mm x) atTop (𝓝 0)}
  refine ⟨C, measurableSet_tendsto (𝓝 0) hdm, ?_⟩
  intro x F hF hZero
  let I := Icc (0 : ℝ) (cap x : ℝ)
  have hDist (m : ℕ) {t : ℝ} (ht : t ∈ I) : IsDistribution (F m t) :=
    ((hF m).1 t ht).1
  have he (mm : ℕ × ℕ) :
      d mm x = ⨆ t ∈ I, negHolderNorm (-κ) (F mm.1 t - F mm.2 t) :=
    ordinaryRationalDistanceSup_internal hα (hT x) (hF mm.1) (hF mm.2) (fun q => N mm q x)
      (fun q hq => hN mm q x ((hDist mm.1 hq).sub (hDist mm.2 hq)))
  change Tendsto (fun mm => d mm x) atTop (𝓝 0) ↔ _
  simp only [he]
  refine ⟨ordinaryLinearUniformLimit_internal hκ hκ₂ (hT x) F hF hZero, ?_⟩
  rintro ⟨U, hU, _, hLim⟩
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  obtain ⟨n, hn⟩ := eventually_atTop.1
    (ENNReal.tendsto_nhds_zero.1 hLim _ (ENNReal.half_pos hε.ne'))
  apply eventually_atTop.2
  refine ⟨(n, n), fun mm hm => iSup₂_le fun t ht => ?_⟩
  have hm' : n ≤ mm.1 ∧ n ≤ mm.2 := hm
  have hd (m : ℕ) (hm : n ≤ m) : negHolderNorm (-κ) (F m t - U t) ≤ ε / 2 :=
    (le_iSup₂_of_le t ht le_rfl).trans (hn _ hm)
  rw [← ENNReal.add_halves ε]
  exact (negHolderNorm_sub_triangle hα (hDist _ ht) (hDist _ ht) ((hU.1 t ht).1)).trans
    (add_le_add (hd _ hm'.1) (by rw [← neg_sub, negHolderNorm_neg]; exact hd _ hm'.2))

/-- Internal (#100; C3). Negative Hölder continuity depends only on the values on the slab. -/
theorem ordinaryContNegHolder_congr_internal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ} {I : Set ℝ}
    {f g : ℝ → TestDual E} (he : EqOn f g I) (h : IsContNegHolderOn α I f) :
    IsContNegHolderOn α I g := by
  refine ⟨fun t ht => he ht ▸ h.1 t ht, fun t ht => (h.2 t ht).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [he hs, he ht]

/-- Internal (#100; C3). A sequence can be replaced by its equal representatives on the slab. -/
theorem ordinaryUniformNegHolder_limit_congr_internal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ} {I : Set ℝ}
    {F G : ℕ → ℝ → TestDual E} {f : ℝ → TestDual E}
    (he : ∀ m, EqOn (F m) (G m) I) (h : TendstoNegHolderUniformlyOn α I F f atTop) :
    TendstoNegHolderUniformlyOn α I G f atTop := by
  apply h.congr
  intro m
  exact iSup_congr fun t => iSup_congr fun ht => by rw [he m ht]

/-- Internal (#100; C3). Continuous cutoff fields vanishing near zero give continuous
negative Hölder paths on the closed slab. -/
theorem ordinaryContNegHolder_of_representations_internal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {α T δ : ℝ}
    (hα : α < 0) (hδ : 0 < δ) {f : ℝ → Torus2 → E}
    (hf : ContinuousOn (Function.uncurry f) (Ioc 0 T ×ˢ univ))
    (hEarly : ∀ t ≤ δ, ∀ y, f t y = 0) {A : ℝ → TestDual E}
    (hZero : A 0 = 0) (hRep : ∀ t ∈ Ioc 0 T, IsRepresentedBy (A t) (f t)) :
    IsContNegHolderOn α (Icc 0 T) A := by
  classical
  let I := Icc (0 : ℝ) T
  have hCont : ContinuousOn (Function.uncurry f) (I ×ˢ univ) := by
    apply continuousOn_of_locally_continuousOn
    intro z hz
    by_cases h : 0 < z.1
    · refine ⟨Ioi (0 : ℝ) ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨h, mem_univ _⟩, ?_⟩
      exact hf.mono fun _ hp => ⟨⟨hp.2.1, hp.1.1.2⟩, mem_univ _⟩
    · have hz₀ : z.1 = 0 := le_antisymm (le_of_not_gt h) hz.1.1
      refine ⟨Iio δ ×ˢ univ, isOpen_Iio.prod isOpen_univ, ⟨hz₀ ▸ hδ, mem_univ _⟩, ?_⟩
      exact continuousOn_const.congr fun p hp => hEarly p.1 hp.2.1.le p.2
  let F (t : ℝ) : C(Torus2, E) :=
    if ht : t ∈ I then ⟨f t, hCont.comp_continuous (continuous_const.prodMk continuous_id)
      (fun y => ⟨ht, mem_univ y⟩)⟩ else 0
  have hFe {t : ℝ} (ht : t ∈ I) : (F t : Torus2 → E) = f t := by
    simp only [F, dite_eq_left ht]
    rfl
  have hF : ContinuousOn F I :=
    ContinuousMap.continuousOn_of_continuousOn_uncurry F
      (hCont.congr (fun _ hz => congrFun (hFe hz.1) _))
  have hAc (t : ℝ) (ht : t ∈ I) : IsRepresentedBy (A t) (F t) := by
    rw [hFe ht]
    rcases ht.1.eq_or_lt with ht₀ | ht₀
    · simp only [← ht₀, hZero]
      have hf₀ : f 0 = 0 := funext (hEarly 0 hδ.le)
      rw [hf₀]
      simpa only [map_zero, ContinuousMap.coe_zero] using
        isRepresentedBy_torusContinuousTestDual (0 : C(Torus2, E))
    · exact hRep t ⟨ht₀, ht.2⟩
  refine ⟨fun t ht => (hAc t ht).mem_negHolderSpace hα (F t), fun t ht => ?_⟩
  have hLim : Tendsto (fun s => ‖F s - F t‖) (𝓝[I] t) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using ((hF t ht).sub_const (F t)).norm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hLim)
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  exact negHolderNorm_sub_le_of_isRepresentedBy hα (F s) (F t) (hAc s hs) (hAc t ht)

end LinearConvergence

end YangMillsGlobal.CertificateSize

namespace YangMillsGlobal.Proofs.CutoffEnhancement

/-- Internal (#100; C3). Coordinates for the compact-source differentiation proof. -/
private abbrev Cover := Fin 2 → ℝ
/-- Internal (#100; C3). Coordinates for the compact-source differentiation proof. -/
private abbrev Terminal := ℝ × Cover
/-- Internal (#100; C3). Coordinates for the compact-source differentiation proof. -/
private abbrev Source := ℝ × Torus2
/-- Internal (#100; C3). Coordinates for the compact-source differentiation proof. -/
private abbrev slab (T : ℝ) := Ioc (0 : ℝ) T ×ˢ (univ : Set Cover)
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

section Integral

variable {X Z F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace Z] [CompactSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Internal (#100; C3). Joint continuity on the compact source gives a uniform
derivative remainder. -/
private theorem hasFDerivWithinAt_compact_integral_internal {Q : Set X} (hQ : Convex ℝ Q)
    {f : X × Z → F} {g : X × Z → X →L[ℝ] F}
    (hf : ContinuousOn f (Q ×ˢ univ)) (hg : ContinuousOn g (Q ×ˢ univ))
    (hd : ∀ x ∈ Q, ∀ y, HasFDerivWithinAt (fun v => f (v, y)) (g (x, y)) Q x)
    {x : X} (hx : x ∈ Q) :
    HasFDerivWithinAt (fun v => ∫ y, f (v, y) ∂μ) (∫ y, g (x, y) ∂μ) Q x := by
  have hfi (z : X) (hz : z ∈ Q) : Integrable (fun y => f (z, y)) μ := by
    have hc : Continuous (fun y => f (z, y)) :=
      hf.comp_continuous (continuous_const.prodMk continuous_id) (fun y => ⟨hz, mem_univ y⟩)
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hgi : Integrable (fun y => g (x, y)) μ := by
    have hc : Continuous (fun y => g (x, y)) :=
      hg.comp_continuous (continuous_const.prodMk continuous_id) (fun y => ⟨hx, mem_univ y⟩)
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [hasFDerivWithinAt_iff_isLittleO]
  refine Asymptotics.IsLittleO.of_bound fun e he => ?_
  let η := e / (μ.real univ + 1)
  have hm : 0 ≤ μ.real (univ : Set Z) := measureReal_nonneg
  have hη : 0 < η := div_pos he (by linarith)
  obtain ⟨U, hU, hUV⟩ := isCompact_univ.mem_uniformity_of_prod (f := fun v y => g (v, y)) hg hx
    (Metric.dist_mem_uniformity hη)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
  filter_upwards [inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr))] with z hz
  let L := Q ∩ Metric.ball x r
  have hxL : x ∈ L := ⟨hx, Metric.mem_ball_self hr⟩
  have hzL : z ∈ L := hz
  have hbound (y : Z) : ‖f (z, y) - f (x, y) - g (x, y) (z - x)‖ ≤ η * ‖z - x‖ := by
    have h := (hQ.inter (convex_ball x r)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun v => f (v, y) - g (x, y) (v - x))
      (s := L) (fun v hv => ((hd v hv.1 y).sub
        (((g (x, y)).hasFDerivAt.comp v ((hasFDerivAt_id v).sub_const x)).hasFDerivWithinAt)).mono
          inter_subset_left)
      (fun v hv => by
        have h : dist (g (v, y)) (g (x, y)) < η := hUV v (hball ⟨hv.2, hv.1⟩) y (mem_univ y)
        simpa only [dist_eq_norm, ContinuousLinearMap.comp_id] using h.le) hxL hzL
    simpa [sub_right_comm] using h
  have hsub : Integrable (fun y => f (z, y) - f (x, y)) μ := (hfi z hz.1).sub (hfi x hx)
  rw [← integral_sub (hfi z hz.1) (hfi x hx), ContinuousLinearMap.integral_apply hgi,
    ← integral_sub hsub (hgi.apply_continuousLinearMap (z - x))]
  apply (norm_integral_le_of_norm_le_const (ae_of_all μ hbound)).trans
  have hημ : η * μ.real (univ : Set Z) ≤ e := by
    dsimp [η]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < μ.real (univ : Set Z) + 1)]
    nlinarith
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hημ (norm_nonneg _)

end Integral

universe u

/-- Internal (#100; C3). Every terminal derivative integrates over the same compact source. -/
private theorem contDiffOn_fixed_source_integral_internal {a T : ℝ} (ha : 0 < a) (k : ℕ) :
    ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {f : Terminal → Source → F},
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Terminal × Terminal =>
        f p.1 (p.2.1, torusProj p.2.2)) (slab T ×ˢ slab T) →
      ContDiffOn ℝ (k : WithTop ℕ∞) (fun z => ∫ y in Icc a T ×ˢ univ, f z y) (slab T) := by
  classical
  let B : Set Source := Icc a T ×ˢ univ
  have hB : IsCompact B := isCompact_Icc.prod isCompact_univ
  have hBm : MeasurableSet B := hB.measurableSet
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let μ : Measure B := (volume : Measure Source).comap Subtype.val
  let : IsFiniteMeasure μ := ⟨by
    change Measure.comap Subtype.val (volume : Measure Source) (univ : Set B) < ⊤
    rw [Measure.comap_apply _ Subtype.val_injective
      (MeasurableEmbedding.subtype_coe hBm).measurableSet_image' _ MeasurableSet.univ]
    simpa using hB.measure_lt_top (μ := (volume : Measure Source))⟩
  let π : Terminal × Terminal → Terminal × Source := Prod.map id (Prod.map id torusProj)
  have hπ : IsOpenQuotientMap π :=
    IsOpenQuotientMap.id.prodMap (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap)
  let Q := slab T
  have hQ : Convex ℝ Q := (convex_Ioc _ _).prod convex_univ
  have hU : UniqueDiffOn ℝ Q := (uniqueDiffOn_Ioc _ _).prod uniqueDiffOn_univ
  have hCont {F : Type u} [TopologicalSpace F] {f : Terminal → Source → F}
      (hf : ContinuousOn (fun p : Terminal × Terminal => f p.1 (p.2.1, torusProj p.2.2))
        (Q ×ˢ Q)) :
      ContinuousOn (fun p : Terminal × B => f p.1 p.2) (Q ×ˢ univ) := by
    have hf' : ContinuousOn (Function.uncurry f) (Q ×ˢ (Ioc 0 T ×ˢ univ)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (hπ.restrictPreimage _).continuous_comp_iff.mp
        (continuousOn_iff_continuous_domRestrict.mp hf)
    exact hf'.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
      (fun p hp => ⟨hp.1, ⟨ha.trans_le p.2.2.1.1, p.2.2.1.2⟩, mem_univ _⟩)
  have hInt {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (f : Terminal → Source → F) (z : Terminal) :
      (∫ y : B, f z y ∂μ) = ∫ y in B, f z y := integral_subtype_comap hBm _
  induction k with
  | zero =>
    intro F _ _ _ f hf
    rw [Nat.cast_zero, contDiffOn_zero]
    have hf' := hCont (f := f) hf.continuousOn
    have h := continuousOn_integral_bilinear_of_locally_integrable_of_compact_support
      (f := fun z (y : B) => f z y)
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) isCompact_univ hf'
      (fun _ y _ hy => (hy (mem_univ y)).elim)
      ((integrable_const (μ := μ) (1 : ℝ)).integrableOn (s := univ))
    simp only [ContinuousLinearMap.lsmul_apply, one_smul] at h
    exact h.congr fun z _ => (hInt f z).symm
  | succ k ih =>
    intro F _ _ _ f hf
    let g (z : Terminal) (y : Source) := fderivWithin ℝ (fun v => f v y) Q z
    let L := ContinuousLinearMap.inl ℝ Terminal Terminal
    have hd (z : Terminal) (hz : z ∈ Q) (y : Source) (hy : y.1 ∈ Ioc 0 T) :
        HasFDerivWithinAt (fun v => f v y) (g z y) Q z := by
      obtain ⟨η, hη⟩ := torusProj_surjective y.2
      have hxy : (z, y.1, η) ∈ Q ×ˢ Q := ⟨hz, hy, mem_univ _⟩
      have hs := hf.differentiableOn (by simp) _ hxy
      have hmap : MapsTo (fun v : Terminal => (v, y.1, η)) Q (Q ×ˢ Q) :=
        fun _ hv => ⟨hv, hxy.2⟩
      have hin : HasFDerivWithinAt (fun v : Terminal => (v, y.1, η)) L Q z :=
        ((hasFDerivAt_id z).prodMk (hasFDerivAt_const (y.1, η) z)).hasFDerivWithinAt
      have h := (hs.hasFDerivWithinAt.comp z hin hmap).differentiableWithinAt
      have h' : DifferentiableWithinAt ℝ (fun v => f v y) Q z := by
        change DifferentiableWithinAt ℝ (fun v => f v (y.1, torusProj η)) Q z at h
        rwa [hη] at h
      exact h'.hasFDerivWithinAt
    have hg : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Terminal × Terminal =>
        g p.1 (p.2.1, torusProj p.2.2)) (Q ×ˢ Q) := by
      let M := (ContinuousLinearMap.compL ℝ Terminal (Terminal × Terminal) F).flip L
      refine (M.contDiff.comp_contDiffOn
        (hf.fderivWithin (hU.prod hU) (by simp))).congr ?_
      intro p hp
      have hin : HasFDerivWithinAt (fun v : Terminal => (v, p.2)) L Q p.1 :=
        ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)).hasFDerivWithinAt
      have hm : MapsTo (fun v : Terminal => (v, p.2)) Q (Q ×ˢ Q) :=
        fun _ hv => ⟨hv, hp.2⟩
      have h := (hf.differentiableOn (by simp) p hp).hasFDerivWithinAt.comp p.1 hin hm
      exact h.fderivWithin (hU p.1 hp.1)
    have hDer (z : Terminal) (hz : z ∈ Q) : HasFDerivWithinAt
        (fun z => ∫ y in B, f z y) (∫ y in B, g z y) Q z := by
      rw [← hInt g z]
      exact (hasFDerivWithinAt_compact_integral_internal (μ := μ) hQ (hCont hf.continuousOn)
        (hCont hg.continuousOn) (fun z hz y => hd z hz y
          ⟨ha.trans_le y.2.1.1, y.2.1.2⟩) (hx := hz)).congr (fun z _ => (hInt f z).symm)
          (hInt f z).symm
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hU]
    exact ⟨fun z hz => (hDer z hz).differentiableWithinAt, by simp,
      (ih hg).congr fun z hz => (hDer z hz).fderivWithin (hU z hz)⟩

/-- Internal (#100; C3). The lag cutoff extends the integrand smoothly across the diagonal. -/
private theorem liftSmooth_dyadicDuhamel_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : ℝ → (Torus2 → E) → Torus2 → E} {K : Kernel E} {T : ℝ}
    (hK : IsFundamentalSolOn A T K) {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {N a : ℝ} (hN : 0 < N) (ha : 0 < a) {F : ℝ → Torus2 → E}
    (hF : LiftSmooth T F) (hF₀ : ∀ s ≤ a, ∀ y, F s y = 0) :
    LiftSmooth T (dyadicDuhamel K χ N F) := by
  let w := dyadicCutoffN χ N
  let δ := (1 / 32 : ℝ) / N ^ 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hw : ContDiff ℝ (⊤ : ℕ∞) w := hχ.1.comp (contDiff_const.mul contDiff_id)
  have hw₀ (u : ℝ) (hu : u ∈ Icc 0 δ) : w u = 0 := by
    by_contra hne
    have hl : (1 / 16 : ℝ) ≤ N ^ 2 * u := (hχ.2.2.1 hne).1
    have hh := (le_div_iff₀ (pow_pos hN 2)).mp hu.2
    rw [mul_comm] at hh
    linarith
  let G (z : Terminal) (y : Source) :=
    zeroExtendedLagKernel K w z.1 (torusProj z.2) y.1 y.2 (F y.1 y.2)
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Terminal × Terminal =>
      G p.1 (p.2.1, torusProj p.2.2)) (slab T ×ˢ slab T) := by
    have hmap : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : Terminal × Terminal => ((p.2.1, p.1), p.2.2)) := by fun_prop
    have hm : MapsTo (fun p : Terminal × Terminal => ((p.2.1, p.1), p.2.2))
        (slab T ×ˢ slab T) ((Ioi 0 ×ˢ (Iic T ×ˢ (univ : Set Cover))) ×ˢ univ) :=
      fun _ hp => ⟨⟨hp.2.1.1, hp.1.1.2, hp.1.2⟩, mem_univ _⟩
    exact ((contDiffOn_zeroExtendedLagKernel hK hw hδ hw₀).comp hmap.contDiffOn hm).clm_apply
        (hF.comp contDiff_snd.contDiffOn fun _ hp => hp.2)
  let B : Set Source := Icc a T ×ˢ univ
  refine (contDiffOn_infty.mpr fun k => contDiffOn_fixed_source_integral_internal ha k hG).congr ?_
  intro z hz
  let D : Set Source := Ioo 0 z.1 ×ˢ univ
  have hD : MeasurableSet D := measurableSet_Ioo.prod MeasurableSet.univ
  have hB : MeasurableSet B := measurableSet_Icc.prod MeasurableSet.univ
  change (∫ y in D, dyadicKernel K χ N z.1 (torusProj z.2) y.1 y.2 (F y.1 y.2)) =
    ∫ y in B, G z y
  calc
    _ = ∫ y in D, G z y := setIntegral_congr_fun hD fun y hy => by
      simp [G, zeroExtendedLagKernel, hy.1.2, w, dyadicKernel]
    _ = ∫ y in D ∩ B, G z y := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD inter_subset_left
      intro y hy
      have hya : y.1 ≤ a := le_of_not_ge fun h =>
        hy.2 ⟨hy.1, ⟨⟨h, hy.1.1.2.le.trans hz.1.2⟩, mem_univ _⟩⟩
      simp [G, hF₀ _ hya]
    _ = _ := by
      symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hB inter_subset_right
      intro y hy
      have hyz : ¬ y.1 < z.1 := fun h =>
        hy.2 ⟨⟨⟨ha.trans_le hy.1.1.1, h⟩, mem_univ _⟩, hy.1⟩
      simp [G, zeroExtendedLagKernel, hyz]


section QuadraticSmoothness

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Y" => NoiseSpace 𝔤 V

/-- Internal (#100; C3). The three cutoff quadratics are smooth wherever their linear
sum is smooth and the kernels satisfy their preparation conditions. -/
theorem liftSmooth_ordinaryQuadraticBlocks_internal (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → Conn} {T U : ℝ} {χ ρ : ℝ → ℝ}
    {q : Kernel Conn} {p : Kernel V} {w : ℝ → TestDual Y} (m j : ℕ)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (hB : LiftSmooth U B) (hL : LiftSmooth U (cutoffLinearSum T χ ρ q p w m))
    (hq : IsCovHeatKernelCurv S S.bracket U B q)
    (hp : IsCovHeatKernel (higgsAct S) U B p) :
    LiftSmooth U (cutoffQuadraticConn S B T χ ρ q p w m j) ∧
    LiftSmooth U (cutoffQuadraticHiggsCurrent S B T χ ρ q p w m j) ∧
    LiftSmooth U (cutoffQuadraticMixed S B T χ ρ q p w m j) := by
  let L := cutoffLinearSum T χ ρ q p w m
  let d (i : Fin 2) (s : ℝ) := covD (yAct S) (B s) i (L s)
  let Q := slab U
  let P := (WithLp.prodContinuousLinearEquiv 2 ℝ Conn V).toContinuousLinearMap
  let C := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)
  let act : 𝔤 →L[ℝ] Y →L[ℝ] Y := (yAct S).toContinuousBilinearMap
  have hd (i : Fin 2) : LiftSmooth U (d i) := by
    have hBi := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp_contDiffOn hB
    have hpart := contDiffOn_torusPartial_Ioc (f := L) (m := (⊤ : ℕ∞))
      (hL.of_le (by simp)) i
    have hact := (act.contDiff.comp_contDiffOn hBi).clm_apply hL
    exact hpart.add hact
  have hconn {f : ℝ → Torus2 → Y} (hf : LiftSmooth U f) (i : Fin 2) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Terminal => (f z.1 (torusProj z.2)).fst i) Q :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp_contDiffOn
      (((ContinuousLinearMap.fst ℝ Conn V).comp P).contDiff.comp_contDiffOn hf)
  have hhiggs {f : ℝ → Torus2 → Y} (hf : LiftSmooth U f) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Terminal => (f z.1 (torusProj z.2)).snd) Q :=
    ((ContinuousLinearMap.snd ℝ Conn V).comp P).contDiff.comp_contDiffOn hf
  have hL₀ (s : ℝ) (hs : s ≤ (((2 : ℝ) ^ m)⁻¹) ^ 2) (y : Torus2) :
      cutoffLinearSum T χ ρ q p w m s y = 0 := by
    unfold cutoffLinearSum linSum
    exact Finset.sum_eq_zero fun k _ => by
      simp only [cutoffLinearConn, cutoffLinearHiggs,
        cutoffLinearBlock_eq_zero_of_early _ _ hρ m k hs y, map_zero, add_zero]
  have hN : 0 < (2 : ℝ) ^ j := by positivity
  have ha : 0 < (((2 : ℝ) ^ m)⁻¹) ^ 2 := by positivity
  unfold cutoffQuadraticConn cutoffQuadraticHiggsCurrent cutoffQuadraticMixed
  refine ⟨liftSmooth_dyadicDuhamel_internal hq hχ hN ha ?_ ?_,
    liftSmooth_dyadicDuhamel_internal hq hχ hN ha ?_ ?_,
    liftSmooth_dyadicDuhamel_internal hp hχ hN ha ?_ ?_⟩
  · apply C.symm.contDiff.comp_contDiffOn
    apply contDiffOn_pi.mpr
    intro a
    apply ContDiffOn.sum
    intro i _
    have hbr (k l : Fin 2) :=
      (S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn (hconn hL i)).clm_apply
        (hconn (hd k) l)
    exact ((hbr i a).const_smul (2 : ℝ)).sub (hbr a i)
  · intro s hs y
    simp [hL₀ s hs y, Pi.zero_def]
  · apply C.symm.contDiff.comp_contDiffOn
    apply contDiffOn_pi.mpr
    intro a
    let J := (TensorProduct.curry (bil S)).toContinuousBilinearMap
    exact (J.contDiff.comp_contDiffOn (hhiggs hL)).clm_apply (hhiggs (hd a))
  · intro s hs y
    simp [hL₀ s hs y, Pi.zero_def]
  · apply ContDiffOn.const_smul
    apply ContDiffOn.sum
    intro i _
    exact (S.ρStar.toContinuousLinearMap.contDiff.comp_contDiffOn (hconn hL i)).clm_apply
      (hhiggs (hd i))
  · intro s hs y
    simp [hL₀ s hs y]

end QuadraticSmoothness

end YangMillsGlobal.Proofs.CutoffEnhancement

end
