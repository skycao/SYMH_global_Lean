/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryPreparation
public import YangMillsGlobal.Global.OrdinaryRestart
public import YangMillsGlobal.Frozen.Noise.IsCylindricalWiener
public import YangMillsGlobal.Frozen.Heat.IsFundamentalSolOn

import Mathlib.Topology.Bases
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Global.OrdinaryCertificateClosure
import YangMillsGlobal.Global.OrdinaryRestartCausalKernel
import YangMillsGlobal.Global.OrdinaryRestartResponse
import YangMillsGlobal.Noise.StoppedWiener
import YangMillsGlobal.Stochastic.CutoffEnhancedDataEventTwo
import YangMillsGlobal.Stochastic.CutoffLinearLimit
import YangMillsGlobal.Stochastic.CutoffPathwiseRegularityFour
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.Stochastic.LinearObjectNegHolderSummation

/-! # Measurability tools for ordinary restart certificates -/

public section

open Filter MeasureTheory Set
open scoped ContDiff NNReal ENNReal Topology

namespace YangMillsGlobal

section HeatNorm

variable {X E : Type*} [mX : MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]

/-- Internal (#100; H13 concrete). Heat evaluation uses only the tested Fourier coefficients. -/
theorem measurable_certificateHeatFlow_internal (u : X → TestDual E)
    (hcos : ∀ k, Measurable[mX, borel E] (fun b => u b (trigCos k)))
    (hsin : ∀ k, Measurable[mX, borel E] (fun b => u b (trigSin k)))
    (t : ℝ) (x : Torus2) :
    Measurable[mX, borel E] (fun b => heatFlow t (u b) x) := by
  borelize E
  unfold heatFlow
  apply Measurable.const_smul
  apply Measurable.tsum
  intro k
  exact (((hcos k).const_smul _).add ((hsin k).const_smul _)).const_smul _

omit [SecondCountableTopology E] in
/-- Internal (#100; H13 concrete). The heat series is jointly continuous at positive heat times
for a distribution. -/
private theorem continuousOn_certificateHeatFlow_internal {u : TestDual E} (hu : IsDistribution u) :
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

/-- Internal (#100; H13 concrete). The negative Hölder norm of distribution-valued data
is a measurable countable supremum of tested heat evaluations. -/
theorem measurable_certificateNegHolderNorm_internal {α : ℝ} (hα : α < 0)
    (u : X → TestDual E) (hu : ∀ b, IsDistribution (u b))
    (hcos : ∀ k, Measurable[mX, borel E] (fun b => u b (trigCos k)))
    (hsin : ∀ k, Measurable[mX, borel E] (fun b => u b (trigSin k))) :
    Measurable[mX, borel ℝ≥0∞] (fun b => negHolderNorm α (u b)) := by
  borelize E
  let I := Ioc (0 : ℝ) 1 × Torus2
  let f (p : I) (b : X) :=
    ENNReal.ofReal ((p.1 : ℝ) ^ (-α / 2)) * ‖heatFlow p.1 (u b) p.2‖ₑ
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense I
  let : Countable D := hDc.to_subtype
  have hfm (p : I) : Measurable[mX, borel ℝ≥0∞] (f p) :=
    measurable_const.mul (measurable_certificateHeatFlow_internal u hcos hsin _ _).enorm
  have heq (b : X) : negHolderNorm α (u b) = ⨆ p : D, f p b := by
    have hcont : Continuous fun p : I => f p b := by
      have ht : Continuous fun p : I => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
      have hpow := ht.rpow_const (p := -α / 2) (fun p => Or.inl p.1.2.1.ne')
      have hheat := (continuousOn_certificateHeatFlow_internal (hu b)).comp_continuous
        (ht.prodMk continuous_snd) (fun p => ⟨p.1.2.1, mem_univ _⟩)
      exact (ENNReal.continuous_ofReal.comp hpow).ennreal_mul hheat.enorm
        (fun _ => Or.inr enorm_ne_top) (fun _ => Or.inr ENNReal.ofReal_ne_top)
    rw [negHolderNorm, ite_eq_left ⟨hα, hu b⟩, ← iSup_subtype'' (Ioc (0 : ℝ) 1), iSup_prod']
    change (⨆ p : I, f p b) = ⨆ p : D, f p b
    apply le_antisymm _ (iSup_le fun p : D => le_iSup (fun z : I => f z b) (p : I))
    have hclosed : IsClosed {p : I | f p b ≤ ⨆ z : D, f z b} :=
      isClosed_le hcont continuous_const
    have hsub : D ⊆ {p : I | f p b ≤ ⨆ z : D, f z b} :=
      fun z hz => le_iSup (fun p : D => f p b) ⟨z, hz⟩
    have hall := closure_minimal hsub hclosed
    rw [hDd.closure_eq] at hall
    exact iSup_le fun z => hall (mem_univ z)
  simp_rw [heq]
  exact Measurable.iSup fun p : D => hfm p

end HeatNorm

section Bands

variable {X E : Type*} [mX : MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Kernel" F => (ℝ → Torus2 → ℝ → Torus2 → F →L[ℝ] F)
local notation "Path" => TestedWienerPath E
local notation "Input" => (X × ℝ≥0 × Torus2) × Path

/-- Internal (#100; H13 concrete). Individual regulated bands have jointly measurable,
causal realizations agreeing with the frozen fields simultaneously at all positive
terminal times and points, almost surely at each state. -/
theorem exists_measurable_certificateBand_internal
    (cap : X → ℝ≥0) (K : X → Kernel E)
    (hcap : Measurable[mX, NNReal.measurableSpace] cap) (hT : ∀ b, 0 < cap b)
    (hKm : Measurable[_, borel (E →L[ℝ] E)]
      (fun z : X × ℝ × Torus2 × ℝ × Torus2 =>
        K z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2))
    {L : X → ℝ → (Torus2 → E) → Torus2 → E}
    (hK : ∀ b, IsFundamentalSolOn (L b) (cap b) (K b))
    (hComp : ∀ b {s r t : ℝ}, 0 < s → s < r → r < t → t ≤ cap b → ∀ y x,
      K b s y t x = ∫ z, (K b r z t x).comp (K b s y r z))
    (hBound : ∀ b, ∀ t₀ ∈ Ioc (0 : ℝ) (cap b : ℝ), ∀ δ > 0, ∃ M : ℝ,
      ∀ {s t : ℝ}, 0 < s → t ∈ Icc t₀ (cap b : ℝ) → δ ≤ t - s →
        ∀ x y : Torus2, ‖K b s y t x‖ ≤ M)
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass) :
    ∃ F : ℕ → ℕ → Input → E,
      (∀ m j, Measurable[_, borel E] (F m j)) ∧
      (∀ m j b (t : ℝ≥0) y (x x' : Path),
        (∀ i : ℝ≥0 × testFunctions × E, i.1 ≤ t → x i = x' i) →
          F m j ((b, t, y), x) = F m j ((b, t, y), x')) ∧
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}, IsCylindricalWiener 𝓕 P W →
        ∀ b, ∀ᵐ sample ∂P, ∀ m j (t : ℝ≥0), 0 < t → t ≤ cap b → ∀ y,
          F m j ((b, t, y), testedWienerPath W sample) =
            cutoffLinearBlock (K b) χ ρ (W sample) m j t y := by
  let a (m j : ℕ) (u : ℝ) := rhoEps ρ ((2 : ℝ) ^ m)⁻¹ u * dyadicCutoffN χ ((2 : ℝ) ^ j) u
  let δ (m : ℕ) := (((2 : ℝ) ^ m)⁻¹) ^ 2
  have hδ (m : ℕ) : 0 < δ m := by dsimp [δ]; positivity
  have ha (m j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (a m j) :=
    (hρ.1.comp (contDiff_const.mul contDiff_id)).mul
      (hχ.1.comp (contDiff_const.mul contDiff_id))
  have ha₀ (m j : ℕ) : ∀ u ∈ Icc 0 (δ m), a m j u = 0 := by
    intro u hu
    dsimp only [a]
    rw [rhoEps_eq_zero_of_mem_Icc_lag hρ (by positivity) hu, zero_mul]
  refine ⟨fun m j => restartWeightedResponse K cap ρ (a m j), ?_, ?_, ?_⟩
  · intro m j
    exact measurable_restartWeightedResponse hcap hKm hK hρ (ha m j) (hδ m) (ha₀ m j)
  · intro m j b t y x x' h
    exact restartWeightedResponse_congr K cap ρ (a m j) (b, t, y) h
  · intro Ω mΩ P hP 𝓕 W hW b
    have hlim (m j : ℕ) := Proofs.ae_exists_smooth_limit_weightedNoisePathIntegral
      hW (NNReal.coe_pos.mpr (hT b)) (hK b) (hComp b) (hBound b) (a m j)
      (ha m j) (hδ m) (ha₀ m j)
    filter_upwards [ae_all_iff.mpr fun m => ae_all_iff.mpr (hlim m)] with sample hSample
    intro m j t ht htc y
    obtain ⟨U, _, hU⟩ := hSample m j
    obtain ⟨ξ, rfl⟩ := torusProj_surjective y
    have ht' : (t : ℝ) ∈ Ioc 0 (cap b : ℝ) := ⟨NNReal.coe_pos.mpr ht, NNReal.coe_le_coe.mpr htc⟩
    have hpt : ((t : ℝ), ξ) ∈ Icc (t : ℝ) (cap b : ℝ) ×ˢ univ :=
      ⟨⟨le_rfl, ht'.2⟩, mem_univ _⟩
    have h := (hU t ht' 0).tendsto_at hpt
    have hCur := (continuousMultilinearCurryFin0 ℝ (ℝ × (Fin 2 → ℝ)) E).continuous
    have hEval := hCur.continuousAt.tendsto.comp h
    simp only [Function.comp_def, iteratedFDerivWithin_zero_eq_comp,
      LinearIsometryEquiv.apply_symm_apply] at hEval
    have hDist (s : ℝ≥0) : IsDistribution (W sample s) := by
      obtain ⟨k, C, hC⟩ := hW.isDistribution sample s
      exact ⟨k, C, hC s le_rfl⟩
    have hresp := restartWeightedResponse_eq_of_tendsto K cap hρ
      (ha₀ m j 0 ⟨le_rfl, (hδ m).le⟩) (b, t, torusProj ξ) ht htc W sample hDist
      (hW.continuous sample) hEval
    rw [hresp, cutoffLinearBlock, pathwiseResponse, ite_eq_left ht'.1]
    simpa only [a, dyadicKernel, smul_smul] using hEval.limUnder_eq.symm

end Bands

section Filtration

variable {X Y Ω : Type*} [mX : MeasurableSpace X] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {P : @Measure Ω mΩ} {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Y}

/-- Internal (#100; H13 concrete). A measurable predicate invariant under changes
after the horizon pulls back to an event in the filtration at that horizon. -/
theorem measurableSet_testedWienerPath_preimage_of_prefix_internal
    (hW : @IsCylindricalWiener Ω Y mΩ _ _ _ 𝓕 P W)
    (b : X) (T : ℝ≥0) {G : Set (X × TestedWienerPath Y)}
    (hG : MeasurableSet[MeasurableSpace.prod mX MeasurableSpace.pi] G)
    (hPrefix : ∀ x x' : TestedWienerPath Y,
      (∀ i : ℝ≥0 × testFunctions × Y, i.1 ≤ T → x i = x' i) →
      ((b, x) ∈ G ↔ (b, x') ∈ G)) :
    MeasurableSet[𝓕 T] {sample | (b, testedWienerPath W sample) ∈ G} := by
  let stoppedPath (sample : Ω) : TestedWienerPath Y :=
    fun i => testedWienerPath W sample (min i.1 T, i.2.1, i.2.2)
  have hp : Measurable[𝓕 T, MeasurableSpace.pi] stoppedPath := by
    have hAdapt := hW.adapted
    let : MeasurableSpace Ω := 𝓕 T
    let : MeasurableSpace Y := borel Y
    let : BorelSpace Y := ⟨rfl⟩
    apply Measurable.of_eval
    intro i
    exact (continuous_id.inner (continuous_const : Continuous fun _ : Y => i.2.2)).measurable.comp
      ((hAdapt (min i.1 T) i.2.1).mono (𝓕.mono (min_le_right ..)) le_rfl)
  have heq : {sample | (b, testedWienerPath W sample) ∈ G} =
      (fun sample => (b, stoppedPath sample)) ⁻¹' G :=
    Set.ext fun _ => hPrefix _ _ fun i hi => by simp only [stoppedPath, min_eq_left hi]
  rw [heq]
  let : MeasurableSpace Ω := 𝓕 T
  exact hG.preimage (measurable_const.prodMk hp)

/-- Internal (#100; H13 concrete). Agreement with an adapted event up to a null set
gives exact adaptedness under the project's completeness convention. -/
theorem measurableSet_certificate_of_ae_eq_internal {T : ℝ≥0} {E F : Set Ω}
    (hComplete : ∀ s : Set Ω, P s = 0 → MeasurableSet[𝓕 0] s)
    (hE : MeasurableSet[𝓕 T] E) (hEF : E =ᵐ[P] F) :
    MeasurableSet[𝓕 T] F := by
  obtain ⟨h₁, h₂⟩ := ae_eq_set.mp hEF
  have h₁m := 𝓕.mono (show 0 ≤ T from zero_le) _ (hComplete _ h₁)
  have h₂m := 𝓕.mono (show 0 ≤ T from zero_le) _ (hComplete _ h₂)
  have he : F = (E \ (E \ F)) ∪ (F \ E) := by
    classical
    ext sample
    by_cases h : sample ∈ E <;> simp [h]
  rw [he]
  exact (hE.diff h₁m).union h₂m

end Filtration

section OrdinaryLifetime

universe u

variable {n : ℕ} {𝔤 V X Ω : Type*} [mX : MeasurableSpace X] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Path" => TestedWienerPath Noise

/-- Internal (#100; H13 concrete). The cutoff enhancement theorem supplies the
full-measure cap event used by the H4 endpoint argument. -/
theorem ae_ordinaryCertificate_capEvent_internal (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128),
        ∀ {Ω' : Type u} [mΩ' : MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
          {𝓕 : Filtration ℝ≥0 mΩ'} {W : Ω' → ℝ → TestDual Noise},
          IsCylindricalWiener 𝓕 P W →
          ∀ {cap : ℝ≥0} {ρ : ℝ → ℝ} {z : Split 𝔤 V} {d : Prepared S},
            0 < cap → (cap : ℝ) ≤ T₀ → ρ ∈ mollifierClass → IsPrepared S ϰ cap z d →
            lossFactor S C₀ ϰ cap d.B ≤ ENNReal.ofReal ((cap : ℝ) ^ (-deltaLossOf ϰ)) →
            ∀ᵐ sample ∂P, sizeAt S ϰ cap χ ρ d (W sample) < ⊤ ∧
              ∃ U Z, IsLinearLimit ϰ cap χ ρ d.q d.p (W sample) U Z ∧
                Tendsto (distanceAt S ϰ cap χ ρ d (W sample)) atTop (𝓝 0) := by
  filter_upwards [Proofs.CutoffEnhancement.exists_cutoffEnhancedData_event S hχ] with C₀ hC₀
  filter_upwards [hC₀] with ϰ hϰ
  obtain ⟨T₀, hT₀, _, _, hEnhance⟩ := hϰ
  refine ⟨T₀, hT₀, ?_⟩
  intro Ω' mΩ' P hP 𝓕 W hW cap ρ z d hcap hcap₀ hρ hPrep hLoss
  obtain ⟨hκ, hκ', _⟩ := hPrep.exponents_internal
  obtain ⟨_, _, _, _, _, _, _, _, hFlow, _, _, _, _, _, _, hq, hp', hp⟩ := hPrep
  let I : Proofs.CutoffEnhancement.Inputs S χ Ω' :=
    ⟨P, 𝓕, W, cap, d.A₀, d.B, d.q, d.p', d.p, ρ⟩
  obtain ⟨E₀, _, hE₀, hP₀, _, _, _, hOn, _⟩ :=
    hEnhance I ⟨hP, hW, ⟨NNReal.coe_pos.mpr hcap, hcap₀⟩, hρ, hFlow, hLoss, hq, hp', hp⟩
  have hGood := (mem_ae_iff_prob_eq_one hE₀).2 hP₀
  have hLin := Proofs.ae_cutoffLinearSum_closed_negHolderLimit S hW hκ (hκ'.trans (by norm_num))
    (NNReal.coe_pos.mpr hcap) (hcap₀.trans hT₀.2) hFlow hq hp hχ hρ
  filter_upwards [hGood, hLin] with sample hMem hLinear
  obtain ⟨hSize, _, _, hDistance⟩ := hOn sample hMem
  obtain ⟨A, H, U, Z, hApprox, hRep, hUc, hU0, hZc, hZ0, hA, hH⟩ := hLinear
  exact ⟨hSize, U, Z, ⟨hUc, hU0, hZc, hZ0, A, H,
    fun m => ⟨(hApprox m).2.1, (hApprox m).2.2.2, (hApprox m).1, (hApprox m).2.2.1, hRep m⟩,
    hA, hH⟩, hDistance⟩

/-- Internal (#100; H13 concrete). On the cap convergence event, each shorter
certificate is exactly a size test and two outgoing tests of the cap limit. -/
theorem certifiedAt_iff_thresholds_of_capLimit_internal
    (S : YMHSetting n 𝔤 V) {ϰ : ℝ} {cap T : ℝ≥0} {χ ρ : ℝ → ℝ}
    {z : Split 𝔤 V} {d : Prepared S} (Bext : ℝ → Torus2 → Conn)
    {w : ℝ → TestDual Noise} {U : ℝ → TestDual Conn} {Z : ℝ → TestDual V}
    (hT : 0 < T) (hTC : T ≤ cap) (hShort : (cap : ℝ) ≤ 1 / 128)
    (hχ : χ ∈ dyadicCutoffClass) (hPrep : IsPrepared S ϰ cap z d)
    (hLimit : IsLinearLimit ϰ cap χ ρ d.q d.p w U Z)
    (hDistance : Tendsto (distanceAt S ϰ cap χ ρ d w) atTop (𝓝 0)) :
    certifiedAt S ϰ cap T χ ρ d Bext w ↔
      sizeAt S ϰ T χ ρ d w ≤ ENNReal.ofReal ((T : ℝ) ^ (-lambda1Of ϰ)) ∧
      max (linearConnTest S ϰ cap T Bext U) (linearHiggsTest S ϰ cap T Bext Z) ≤
        ENNReal.ofReal (((T : ℝ) ^ (-lambda1Of ϰ)) / 2) := by
  obtain ⟨hκ, hκ', hθ⟩ := hPrep.exponents_internal
  have hκ₂ : kappaOf ϰ ≤ 2 := hκ'.le.trans (by norm_num)
  have hTp := NNReal.coe_pos.mpr hT
  have hTle := NNReal.coe_le_coe.mpr hTC
  have hLimitT := isLinearLimit_restrict_internal S hTp hTle hShort hχ d.q d.p hLimit
  have hDistanceT := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hDistance
    (fun _ => zero_le)
    (enhancedData_size_distance_restrict_internal_thm S d w hκ hθ hTp hTle hShort hχ).2
  constructor
  · rintro ⟨⟨hSize, _, _⟩, U', Z', hLimit', hTests⟩
    obtain ⟨_, _, _, _, A, H, hRep, hA, hH⟩ := hLimitT
    obtain ⟨_, _, _, _, A', H', hRep', hA', hH'⟩ := hLimit'
    have hEq (m : ℕ) (t : ℝ) (ht : t ∈ Ioc 0 (T : ℝ)) :
        A m t = A' m t ∧ H m t = H' m t := by
      obtain ⟨ha, hh⟩ := (hRep m).2.2.2.2 t ht
      obtain ⟨ha', hh'⟩ := (hRep' m).2.2.2.2 t ht
      exact ⟨ha.testDual_eq ha', hh.testDual_eq hh'⟩
    have hu : EqOn U U' (Ioc 0 (T : ℝ)) := by
      intro t ht
      apply LinearMap.ext
      intro φ
      have ht' := Ioc_subset_Icc_self ht
      exact tendsto_nhds_unique (tendsto_apply_of_negHolderUniformLimit hκ hκ₂ ht' hA φ)
        ((tendsto_apply_of_negHolderUniformLimit hκ hκ₂ ht' hA' φ).congr
          fun m => congrArg (fun a : TestDual Conn => a φ) (hEq m t ht).1.symm)
    have hz : EqOn Z Z' (Ioc 0 (T : ℝ)) := by
      intro t ht
      apply LinearMap.ext
      intro φ
      have ht' := Ioc_subset_Icc_self ht
      exact tendsto_nhds_unique (tendsto_apply_of_negHolderUniformLimit hκ hκ₂ ht' hH φ)
        ((tendsto_apply_of_negHolderUniformLimit hκ hκ₂ ht' hH' φ).congr
          fun m => congrArg (fun a : TestDual V => a φ) (hEq m t ht).2.symm)
    refine ⟨hSize, ?_⟩
    have hConn : linearConnTest S ϰ cap T Bext U = linearConnTest S ϰ cap T Bext U' :=
      iSup_congr fun t => iSup_congr fun ht => by rw [hu ht]
    have hHiggs : linearHiggsTest S ϰ cap T Bext Z = linearHiggsTest S ϰ cap T Bext Z' :=
      iSup_congr fun t => iSup_congr fun ht => by rw [hz ht]
    rwa [hConn, hHiggs]
  · rintro ⟨hSize, hTests⟩
    exact ⟨⟨hSize, hDistanceT, U, Z, hLimitT⟩, U, Z, hLimitT, hTests⟩

/-- Internal (#100; H13 concrete). If the rational sections represent the certificate,
the abstract H13 criterion gives a jointly measurable version of the ordinary lifetime. -/
theorem exists_measurable_causal_ordinaryLifetime_of_sections_internal
    (S : YMHSetting n 𝔤 V) (ϰ : ℝ) {χ ρ : ℝ → ℝ}
    (cap : X → ℝ≥0) (z : X → Split 𝔤 V) (d : X → Prepared S)
    (Bext : X → ℝ → Torus2 → Conn)
    (hcap : Measurable[mX, NNReal.measurableSpace] cap)
    (hShort : ∀ b, (cap b : ℝ) ≤ 1 / 128) (hχ : χ ∈ dyadicCutoffClass)
    (hPrep : ∀ b, IsPrepared S ϰ (cap b) (z b) (d b))
    (G : ℚ → Set (X × Path))
    (hG : ∀ q, MeasurableSet[MeasurableSpace.prod mX MeasurableSpace.pi] (G q))
    (hCausal : ∀ b (x x' : Path) (t : ℝ≥0),
      (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ t → x i = x' i) →
      ∀ q : ℚ, 0 < q → (q : ℝ) ≤ t → ((b, x) ∈ G q ↔ (b, x') ∈ G q))
    (hGrep : ∀ {Ω' : Type u} [mΩ' : MeasurableSpace Ω'] {P : Measure Ω'}
      [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ'} {W : Ω' → ℝ → TestDual Noise},
      IsCylindricalWiener 𝓕 P W → ∀ b, ∀ᵐ sample ∂P,
        ∀ q : ℚ, 0 < q → (q : ℝ) ≤ cap b →
          ((b, testedWienerPath W sample) ∈ G q ↔
            certifiedAt S ϰ (cap b) (Real.toNNReal q) χ ρ (d b) (Bext b) (W sample))) :
    ∃ D : X × Path → ℝ≥0,
      Measurable[MeasurableSpace.prod mX MeasurableSpace.pi, NNReal.measurableSpace] D ∧
      (∀ b (x x' : Path) (t : ℝ≥0),
        (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ t → x i = x' i) →
        D (b, x) < t → D (b, x') < t) ∧
      ∀ {Ω' : Type u} [mΩ' : MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
        {𝓕 : Filtration ℝ≥0 mΩ'} {W : Ω' → ℝ → TestDual Noise},
        IsCylindricalWiener 𝓕 P W → ∀ b,
          (fun sample => D (b, testedWienerPath W sample)) =ᵐ[P]
            (fun sample => ordinaryLifetime S ϰ (cap b) χ ρ (d b) (Bext b) (W sample)) := by
  obtain ⟨D, _, _, hD, _, hDCausal, _, _, _, hDeq⟩ :=
    measurable_causal_closedStep_internal_thm S ϰ χ ρ cap d Bext G hG hCausal
      (fun _ _ _ => 0) (fun _ _ _ => 0)
      (fun _ _ => ⟨measurable_const, measurable_const⟩)
      (fun _ _ _ _ _ _ => ⟨rfl, rfl⟩) hcap
  refine ⟨D, hD, hDCausal, ?_⟩
  intro Ω' mΩ' P hP 𝓕 W hW b
  obtain ⟨hκ, _, hθ⟩ := (hPrep b).exponents_internal
  filter_upwards [hGrep (P := P) (W := W) hW b] with sample heq
  exact hDeq b (W sample) (testedWienerPath W sample) heq (fun _ _ hT hTT hTC =>
    certifiedAt_downward_of_data_restrict_internal S
      (enhancedData_size_distance_restrict_internal_thm S) (d b) (Bext b) (W sample)
      hκ hθ hT hTT hTC (hShort b) hχ)

/-- Internal (#100; H13 concrete). A causal lifetime with the H4 endpoint property
gives adapted certificate versions and a stopping time. Completeness makes the
original certificate sections and lifetime adapted. -/
theorem ordinaryCertificate_adapted_of_causalLifetime_internal
    {P : @Measure Ω mΩ} {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous]
    {W : Ω → ℝ → TestDual Noise} (hW : @IsCylindricalWiener Ω Noise mΩ _ _ _ 𝓕 P W)
    (S : YMHSetting n 𝔤 V) {ϰ : ℝ} {cap : ℝ≥0} {χ ρ : ℝ → ℝ}
    {z : Split 𝔤 V} (d : Prepared S) (Bext : ℝ → Torus2 → Conn)
    (hcap : (cap : ℝ) ≤ 1 / 128) (hχ : χ ∈ dyadicCutoffClass)
    (hPrep : IsPrepared S ϰ cap z d)
    (hBext : IsInitialClassFlow S (kappaOf ϰ) (2 * (cap : ℝ)) d.A₀ Bext)
    (b : X) (D : X × Path → ℝ≥0)
    (hD : Measurable[MeasurableSpace.prod mX MeasurableSpace.pi, NNReal.measurableSpace] D)
    (hCausal : ∀ (x x' : Path) (t : ℝ≥0),
      (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ t → x i = x' i) →
      D (b, x) < t → D (b, x') < t)
    (hEq : (fun sample => D (b, testedWienerPath W sample)) =ᵐ[P]
      (fun sample => ordinaryLifetime S ϰ cap χ ρ d Bext (W sample)))
    (hEvent : ∀ᵐ sample ∂P, sizeAt S ϰ cap χ ρ d (W sample) < ⊤ ∧
      ∃ U Z, IsLinearLimit ϰ cap χ ρ d.q d.p (W sample) U Z ∧
        Tendsto (distanceAt S ϰ cap χ ρ d (W sample)) atTop (𝓝 0)) :
    IsStoppingTime 𝓕 (fun sample => (D (b, testedWienerPath W sample) : WithTop ℝ≥0)) ∧
    (∀ T : ℝ≥0, 0 < T → T ≤ cap →
      ∃ E : Set Ω, MeasurableSet[𝓕 T] E ∧
        E =ᵐ[P] {sample | certifiedAt S ϰ cap T χ ρ d Bext (W sample)}) ∧
    ((∀ s : Set Ω, P s = 0 → MeasurableSet[𝓕 0] s) →
      (∀ T : ℝ≥0, 0 < T → T ≤ cap →
        MeasurableSet[𝓕 T] {sample | certifiedAt S ϰ cap T χ ρ d Bext (W sample)}) ∧
      IsStoppingTime 𝓕
        (fun sample => (ordinaryLifetime S ϰ cap χ ρ d Bext (W sample) : WithTop ℝ≥0))) := by
  have hlt (T : ℝ≥0) : MeasurableSet[𝓕 T] {sample | D (b, testedWienerPath W sample) < T} := by
    apply measurableSet_testedWienerPath_preimage_of_prefix_internal hW b T
      (G := {y | D y < T})
    · exact measurableSet_lt hD measurable_const
    · intro x x' he
      exact ⟨hCausal x x' T he, hCausal x' x T (fun i hi => (he i hi).symm)⟩
  have hVersion (T : ℝ≥0) (hT : 0 < T) (hTC : T ≤ cap) :
      ({sample | D (b, testedWienerPath W sample) < T} : Set Ω)ᶜ =ᵐ[P]
        {sample | certifiedAt S ϰ cap T χ ρ d Bext (W sample)} := by
    filter_upwards [hEq, hEvent] with sample he hSample
    obtain ⟨hDown, hAttain⟩ := certifiedAt_mono_and_closed_of_finite_cap_internal S hcap hχ
      hPrep hBext (Or.inr hSample)
    let τ := ordinaryLifetime S ϰ cap χ ρ d Bext (W sample)
    apply propext
    change ¬ D (b, testedWienerPath W sample) < T ↔
      certifiedAt S ϰ cap T χ ρ d Bext (W sample)
    change D (b, testedWienerPath W sample) = τ at he
    rw [he, not_lt]
    constructor
    · intro h
      exact hDown τ T hT h certifiedLifetime_le_cap (hAttain (hT.trans_le h))
    · intro h
      exact le_certifiedLifetime
        (good := fun t => {w' | certifiedAt S ϰ cap t χ ρ d Bext w'}) hT hTC h
  refine ⟨isStoppingTime_of_measurableSet_lt_of_isRightContinuous (fun T => ?_),
    fun T hT hTC => ⟨_, (hlt T).compl, hVersion T hT hTC⟩, ?_⟩
  · simpa only [WithTop.coe_lt_coe] using hlt T
  · intro hComplete
    have hAdapted (T : ℝ≥0) (hT : 0 < T) (hTC : T ≤ cap) :
        MeasurableSet[𝓕 T] {sample | certifiedAt S ϰ cap T χ ρ d Bext (W sample)} :=
      measurableSet_certificate_of_ae_eq_internal hComplete (hlt T).compl (hVersion T hT hTC)
    obtain ⟨hκ, _, hθ⟩ := hPrep.exponents_internal
    exact ⟨hAdapted, ordinaryLifetime_isStoppingTime_of_data_restrict_internal
      S d Bext W hκ hθ hcap hχ hAdapted⟩

end OrdinaryLifetime

end YangMillsGlobal

end
