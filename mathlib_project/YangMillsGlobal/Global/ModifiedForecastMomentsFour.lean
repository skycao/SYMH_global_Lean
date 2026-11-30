/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.ModifiedForecastMomentsThree

import YangMillsGlobal.Global.ModifiedCompletedBands
import YangMillsGlobal.Global.ModifiedCompletedKernels
import YangMillsGlobal.Global.ModifiedFirstMean
import YangMillsGlobal.Global.ModifiedFirstMeanTwo
import YangMillsGlobal.Global.OrdinaryCertificateSize
import YangMillsGlobal.Global.OrdinaryForecastMajorantFour
import YangMillsGlobal.Global.OrdinaryRoughJumpThree
import YangMillsGlobal.Global.RestartEndpoints
import YangMillsGlobal.Global.RoughRestartMoments
import YangMillsGlobal.Heat.CurvaturePropagationKernelPairing
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.ScalarClosedSourceKernel
import YangMillsGlobal.Noise.PartialHistory
import YangMillsGlobal.Stochastic.CylindricalLollipopPairingContinuity
import YangMillsGlobal.Stochastic.JumpKernel
import YangMillsGlobal.Stochastic.JumpFluctuationMoments
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.TorusCalculus
import YangMillsGlobal.YMFlow.CovariantIntegral
import YangMillsGlobal.YMFlow.Gauge.ChartSmoothBootstrap
import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel

/-! # The first forecast under the fresh component law -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal.Modified

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ} {Ω : Type uLaw} [mΩ : MeasurableSpace Ω]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)
local notation "Paths" => TestedWienerPath Conn × TestedWienerPath V

section RunKernels

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  {D : ModifiedData S ϰ a ε δ γ₀}
  {k : Coefficients} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}

omit [IsProbabilityMeasure P] in
private theorem forecast_run_kernels {W : Ω → ℝ → TestDual Noise}
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hγ : 4 < k.γ₁) (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N)
    (hPartial : PartialData D k P 𝓕 W R) (m : ℕ)
    (u : Ω × Paths → TestedWienerPath Conn) (z : Ω × Paths → TestedWienerPath V)
    (hu : Measurable[(R.H D k W (m + 1)).prod inferInstance] u)
    (hz : Measurable[(R.H D k W (m + 1)).prod inferInstance] z) :
    ∃ Y M : Ω × Paths → ℝ,
      Measurable[(R.H D k W (m + 1)).prod inferInstance] Y ∧
      Measurable[(R.H D k W (m + 1)).prod inferInstance] M ∧
      ∀ᵐ x ∂P, ∀ w (Hp Z : TestDual V) (U : TestDual Conn) (v : TransferRows 𝔤 V),
        let t := R.T₂ D k W (m + 1) x
        let B := R.forecastFlow (m + 1) x
        let H := R.plannedHiggs D (m + 1) x
        IsRepresentedBy Hp H → IsTransfer S (kappaOf ϰ) t B Hp U Z v →
        (∀ φ e, u (x, w) (0, φ, e) = inner ℝ (U φ) e) →
        (∀ φ e, z (x, w) (0, φ, e) = inner ℝ (Z φ) e) →
        Y (x, w) = iterationTerms S k.γ₁ k.Kmid t B H v ∧
          M (x, w) = forecastMajorant S k.γ₁ k.Kmid t B H v := by
  let B := R.forecastFlow (m + 1)
  let H := R.plannedHiggs D (m + 1)
  let t := R.T₂ D k W (m + 1)
  let G : Set Ω := {x | 0 < t x ∧ Continuous (H x) ∧
    IsSmoothYMFlowFrom S (R.plannedPlus D W (m + 1) x) (B x)}
  obtain ⟨hPrev, _, _, hHm, _, hTm, _, hBm, hSmooth, _⟩ := hPartial m
  have hGood : ∀ᵐ x ∂P, x ∈ G := hSmooth.mono fun _ hx =>
    ⟨NNReal.coe_pos.mpr hx.1, continuous_of_continuous_comp_torusProj hx.2.2.1.continuous, hx.2.2.2⟩
  have hLift : (𝓕 0 : MeasurableSpace Ω) ≤ (R.G m : MeasurableSpace Ω) :=
    (R.stop m).le_measurableSpace_of_const_le (fun _ => zero_le)
  have hG : MeasurableSet[R.H D k W (m + 1)] G :=
    MeasurableSet.of_compl ((hLift.trans hPrev) _ (hNull _ (ae_iff.1 hGood)))
  let : MeasurableSpace Ω := R.H D k W (m + 1)
  let ι (p : G × Paths) : Ω × Paths := (p.1, p.2)
  have hι : MeasurableEmbedding ι :=
    (MeasurableEmbedding.subtype_coe hG).prodMap MeasurableEmbedding.id
  have hProj : Measurable (fun p : G × Paths => (p.1 : Ω)) :=
    measurable_subtype_coe.comp measurable_fst
  let t' (p : G × Paths) := t p.1
  let B' (p : G × Paths) := B p.1
  let H' (p : G × Paths) := H p.1
  have hB' (p : G × Paths) : IsYMFlowOn S (Icc 0 (t' p)) (B' p) :=
    p.1.property.2.2.1.mono Icc_subset_Ici_self
  have hB'm : Measurable[_, borel Conn] (fun p : (G × Paths) × ℝ × Torus2 =>
      B' p.1 p.2.1 p.2.2) :=
    hBm.comp ((hProj.comp measurable_fst).prodMk measurable_snd)
  borelize V
  have hH'm : Measurable (Function.uncurry H') :=
    (measurable_uncurry_of_continuous_of_measurable
      (u := fun y (p : G × Paths) => H' p y) (fun p => p.1.property.2.1)
      (fun y => (hHm y).2.comp hProj)).comp measurable_swap
  obtain ⟨Y, M, hY, hM, hId⟩ := firstForecast_measurable_of_endpointTests_internal S
    hκ hκ₁ hγ t' (hTm.coe_nnreal_real.comp hProj) (fun p => p.1.property.1)
    B' hB' hB'm H' hH'm (u ∘ ι) (z ∘ ι) (hu.comp hι.measurable) (hz.comp hι.measurable)
  obtain ⟨Y', hY', hEqY⟩ := hι.exists_measurable_extend hY (fun _ => ⟨0⟩)
  obtain ⟨M', hM', hEqM⟩ := hι.exists_measurable_extend hM (fun _ => ⟨0⟩)
  let : MeasurableSpace Ω := mΩ
  refine ⟨Y', M', hY', hM', ?_⟩
  filter_upwards [hGood] with x hx
  intro w Hp Z U v t B H hRep hv hU hZ
  let p : G × Paths := (⟨x, hx⟩, w)
  exact ⟨(congrFun hEqY p).trans (hId p Hp Z U v hRep hv hU hZ).1,
    (congrFun hEqM p).trans (hId p Hp Z U v hRep hv hU hZ).2⟩

private theorem forecast_fixed_paths {W : Ω → ℝ → TestDual Noise}
    (hW : IsCylindricalWiener 𝓕 P W) (s : ℝ≥0) :
    let w := shiftNoise W (fun _ => (s : WithTop ℝ≥0))
    let N (y : Ω) : Paths := (testedConnectionPath w y, testedHiggsPath W y)
    Measurable N ∧ P.map N =
      (P.map (testedConnectionPath W)).prod (P.map (testedHiggsPath W)) := by
  intro w N
  let σ (_ : Ω) : WithTop ℝ≥0 := 0
  have hσ : IsStoppingTime 𝓕 σ := isStoppingTime_const 𝓕 _
  have hbase : shiftNoise W σ = W := by
    funext y r
    rw [shiftNoise_apply_of_eq_coe (show σ y = (↑(0 : ℝ≥0) : WithTop ℝ≥0) from rfl),
      NNReal.coe_zero, zero_add, hW.zero y, sub_zero]
  have htime : (fun y : Ω => σ y + (s : WithTop ℝ≥0)) = fun _ => (s : WithTop ℝ≥0) :=
    funext fun _ => zero_add _
  have hLaw := hW.map_restrict_testedComponentPaths_partialHistory hσ
    (Eventually.of_forall fun _ => WithTop.zero_ne_top) (d := fun _ => s) measurable_const
    (MeasurableSet.univ)
  rw [Measure.restrict_univ, measure_univ, one_smul, hbase, htime] at hLaw
  borelize Conn V Noise
  have hs : IsStoppingTime 𝓕 (fun _ : Ω => (s : WithTop ℝ≥0)) := isStoppingTime_const 𝓕 _
  have hA : Measurable (testedConnectionPath w) := by
    apply Measurable.of_eval
    intro j
    exact ((WithLp.continuous_fst 2 Conn V).inner (𝕜 := ℝ) continuous_const).measurable.comp
      (hW.measurable_shiftNoise hs j.1 j.2.1)
  have hH : Measurable (testedHiggsPath W) := by
    rw [← hbase]
    apply Measurable.of_eval
    intro j
    exact ((WithLp.continuous_snd 2 Conn V).inner (𝕜 := ℝ) continuous_const).measurable.comp
      (hW.measurable_shiftNoise hσ j.1 j.2.1)
  exact ⟨hA.prodMk hH, hLaw⟩

omit [IsProbabilityMeasure P] in
private theorem forecast_window_limits {W : Ω → ℝ → TestDual Noise}
    (hW : IsCylindricalWiener 𝓕 P W)
    {T : ℝ} {s : ℝ≥0} {χ ρ : ℝ → ℝ} {d : Prepared S} {y : Ω}
    {U U' : ℝ → TestDual Conn} {Z : ℝ → TestDual V} {v : C(Torus2, Conn)}
    (h : ModWindowData S ϰ T s χ ρ d (W y) U Z U' v) :
    ∃ F Z', IsLinearLimit ϰ (T - s) χ ρ (modWindowQ d s) (modWindowP d s)
      (shiftNoise W (fun _ => (s : WithTop ℝ≥0)) y) F Z' := by
  have hShift : shiftNoise W (fun _ => (s : WithTop ℝ≥0)) y = modWindowNoise (W y) s :=
    funext (shiftNoise_apply_of_eq_coe rfl)
  rw [hShift]
  by_cases hs : s = 0
  · subst s
    have hq : modWindowQ d 0 = d.q := by funext r x a z; simp only [modWindowQ, zero_add]
    have hp : modWindowP d 0 = d.p := by funext r x a z; simp only [modWindowP, zero_add]
    have hw : modWindowNoise (W y) 0 = W y := by
      funext r
      simp only [modWindowNoise, zero_add, hW.zero y, sub_zero]
    rw [NNReal.coe_zero, sub_zero, hq, hp, hw]
    exact ⟨U, Z, h.1⟩
  · obtain ⟨Z', hZ'⟩ := (h.2.2 (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs))).1
    exact ⟨U', Z', hZ'⟩

omit [IsProbabilityMeasure P] in
private theorem forecast_exists_rows {W : Ω → ℝ → TestDual Noise}
    {T t : ℝ} {s : ℝ≥0} {χ ρ : ℝ → ℝ} {d : Prepared S}
    {A : Torus2 → Conn} {B : ℝ → Torus2 → Conn} {H : Torus2 → V}
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1 / 2) (ht : t ∈ Ioc 0 1)
    (hT : 0 < T) (hs : (s : ℝ) < T) (hB : IsSmoothYMFlowFrom S A B) (hH : Continuous H)
    (hLin : ∀ᵐ y ∂P, ∃ (F U : ℝ → TestDual Conn) (Q Z : ℝ → TestDual V),
      IsLinearLimit ϰ (T - s) χ ρ (modWindowQ d s) (modWindowP d s)
        (shiftNoise W (fun _ => (s : WithTop ℝ≥0)) y) F Q ∧
      IsLinearLimit ϰ T χ ρ d.q d.p (W y) U Z) :
    ∃ (F U : Ω → ℝ → TestDual Conn) (Q Z : Ω → ℝ → TestDual V)
      (v : Ω → TransferRows 𝔤 V) (Hp : TestDual V),
      IsRepresentedBy Hp H ∧ ∀ᵐ y ∂P,
        IsLinearLimit ϰ (T - s) χ ρ (modWindowQ d s) (modWindowP d s)
          (shiftNoise W (fun _ => (s : WithTop ℝ≥0)) y) (F y) (Q y) ∧
        IsLinearLimit ϰ T χ ρ d.q d.p (W y) (U y) (Z y) ∧
        IsTransfer S (kappaOf ϰ) t B Hp (F y (T - s)) (Z y T) (v y) := by
  classical
  let Hc : C(Torus2, V) := ⟨H, hH⟩
  let Hp := torusContinuousTestDual Hc
  have hRep : IsRepresentedBy Hp H := isRepresentedBy_torusContinuousTestDual Hc
  have hSlab : IsYMFlowOn S (Icc 0 t) B := hB.1.mono Icc_subset_Ici_self
  obtain ⟨vplus, hvplus⟩ :=
    (completed_smooth_scalar_propagation_internal S hκ hκ₁ ht hSlab
      (IsRepresentedBy.mem_negHolderSpace (neg_lt_zero.mpr hκ) Hc hRep)).1
  let Good (y : Ω) (F U : ℝ → TestDual Conn) (Q Z : ℝ → TestDual V)
      (v : TransferRows 𝔤 V) :=
    IsLinearLimit ϰ (T - s) χ ρ (modWindowQ d s) (modWindowP d s)
        (shiftNoise W (fun _ => (s : WithTop ℝ≥0)) y) F Q ∧
      IsLinearLimit ϰ T χ ρ d.q d.p (W y) U Z ∧
      IsTransfer S (kappaOf ϰ) t B Hp (F (T - s)) (Z T) v
  let G (y : Ω) := ∃ F U Q Z v, Good y F U Q Z v
  have hev : ∀ᵐ y ∂P, G y := by
    filter_upwards [hLin] with y ⟨F, U, Q, Z, hF, hZ⟩
    obtain ⟨⟨vA, hvA⟩, _⟩ := existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc
      S hκ hκ₁ ht.1 ht.2 hSlab (hF.1.1 _ ⟨(sub_pos.mpr hs).le, le_rfl⟩)
    obtain ⟨vminus, hvminus⟩ := (completed_smooth_scalar_propagation_internal S hκ hκ₁ ht hSlab
      (hZ.2.2.1.1 _ ⟨hT.le, le_rfl⟩)).1
    exact ⟨F, U, Q, Z, ⟨vA, vplus, vminus⟩, hF, hZ, hvA, hvplus, hvminus⟩
  let _ : Inhabited (TransferRows 𝔤 V) := ⟨⟨0, 0, 0⟩⟩
  choose! F U Q Z v hv using (show ∀ y, G y → ∃ F U Q Z v, Good y F U Q Z v from fun _ h => h)
  exact ⟨F, U, Q, Z, v, Hp, hRep, hev.mono hv⟩

end RunKernels

private theorem forecast_measurable_version
    {X E Ω : Type*} [MetricSpace X] [SecondCountableTopology X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] {P : Measure Ω}
    {f : X → Ω → E} (hc : ∀ᵐ sample ∂P, Continuous fun x => f x sample)
    (hm : ∀ x, AEStronglyMeasurable (f x) P) :
    ∃ F : X × Ω → E, Measurable F ∧ (∀ sample, Continuous fun x => F (x, sample)) ∧
      ∀ᵐ sample ∂P, ∀ x, F (x, sample) = f x sample := by
  classical
  let d : ℕ → X := TopologicalSpace.denseSeq X
  let g (k : ℕ) : Ω → E := (hm (d k)).mk (f (d k))
  have hg (k : ℕ) : f (d k) =ᵐ[P] g k := (hm (d k)).ae_eq_mk
  have hAE := hc.and (ae_all_iff.2 hg)
  obtain ⟨N, hSub, hN, hNull⟩ := exists_measurable_superset_of_null (ae_iff.1 hAE)
  have hGood (sample : Ω) (hsample : sample ∉ N) :
      (Continuous fun x => f x sample) ∧ ∀ k, f (d k) sample = g k sample := by
    by_contra h
    exact hsample (hSub h)
  let F (x : X) (sample : Ω) := if sample ∈ N then 0 else f x sample
  have hFc (sample : Ω) : Continuous fun x => F x sample := by
    by_cases hsample : sample ∈ N
    · simpa only [F, ite_eq_left hsample] using (continuous_const (y := (0 : E)))
    · simpa only [F, ite_eq_right hsample] using (hGood sample hsample).1
  have hFd (k : ℕ) : Measurable (F (d k)) := by
    have he : F (d k) = fun sample => if sample ∈ N then 0 else g k sample := by
      funext sample
      by_cases hsample : sample ∈ N
      · simp only [F, ite_eq_left hsample]
      · simpa only [F, ite_eq_right hsample] using (hGood sample hsample).2 k
    rw [he]
    exact Measurable.ite hN measurable_const (hm (d k)).measurable_mk
  have hFm (x : X) : Measurable (F x) := by
    obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.1
      (TopologicalSpace.denseRange_denseSeq X x)
    choose j hj using hs
    apply measurable_of_tendsto_metrizable (f := fun k => F (s k))
    · intro k
      rw [← hj k]
      exact hFd (j k)
    · exact tendsto_pi_nhds.2 fun sample => ((hFc sample).tendsto x).comp hlim
  refine ⟨Function.uncurry F, measurable_uncurry_of_continuous_of_measurable hFc hFm, hFc, ?_⟩
  have hNae : ∀ᵐ sample ∂P, sample ∉ N := by simpa only [ae_iff, not_not, ofPred_mem_eq] using hNull
  exact hNae.mono fun sample hsample x => by
    simp only [Function.uncurry_apply_pair, F, ite_eq_right hsample]

private theorem forecast_higgs_slice (S : YMHSetting n 𝔤 V) :
    ∃ C₂ > (0 : ℝ), ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
      {W : Ω → ℝ → TestDual Noise}, ∀ hW : IsCylindricalWiener 𝓕 P W,
      ∀ {κ T H : ℝ}, 0 < κ → κ < 1 → T ∈ Ioc 0 1 → H ∈ Ioc 0 1 →
      ∀ {Bext B : ℝ → Torus2 → Conn} {pₑ k : Kernel V},
      IsYMFlowOn S (Ioc 0 T) Bext → IsCovHeatKernel (higgsAct S) T Bext pₑ →
      IsYMFlowOn S (Icc 0 H) B → IsCovHeatKernel (higgsAct S) H B k →
      ∀ (w : Ω → TestDual V) (g : Ω → ℝ → Torus2 → V),
      (∀ᵐ sample ∂P, IsCovHeatPropagation (higgsAct S) κ H B (w sample) (g sample)) →
      (∀ (φ : testFunctions) (v : V), ∃ J : cylindricalIntervalClosure V,
        (J : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          covariantSpatialTestedRow pₑ T ⇑(testComponentEmbedding v φ) ∧
        (fun sample => inner ℝ v (w sample φ)) =ᵐ[P]
          (hW.noiseHiggs.cylindricalIntegration J : Ω → ℝ)) →
      ∀ b ∈ Ioc 0 H, ∀ x,
        AEStronglyMeasurable (fun sample => g sample b x) P ∧
        ∀ p ≥ (2 : ℝ), eLpNorm (fun sample => g sample b x) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (Real.sqrt p * (Real.sqrt (2 * (Module.finrank ℝ V : ℝ)) *
            Real.sqrt (C₂ * min (Real.log ((T + b) / b)) (T / b)))) := by
  obtain ⟨C₂, hC₂, hHiggs⟩ := exists_completedHiggs_pointMoment_of_uncutTests_internal S
  refine ⟨C₂, hC₂, ?_⟩
  intro Ω mΩ P hP 𝓕 W hW κ T H hκ hκ' hT hH Bext B pₑ' k hPosₑ hpₑ' hB hk
    w g hg hZRows b hb x
  borelize V
  have hPos := hB.mono Ioc_subset_Icc_self
  obtain ⟨L, hL, hLq, hLB⟩ := exists_covHeatKernel_closed_source_joint (higgsAct S)
    S.inner_rhoStar_left (half_pos hb.1) (half_lt_self hb.1) hb.2
    (hB.1.mono (prod_mono_left (Icc_subset_Icc_right hb.2))) hk
  have hL₀ : ContDiff ℝ (⊤ : ℕ∞) (fun y : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      L 0 (torusProj y.1) (torusProj y.2)) := by
    exact contDiffOn_univ.mp (hL.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨⟨le_rfl, (half_pos hb.1).le⟩, mem_univ _⟩))
  have hLx : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      L z.1 (torusProj z.2) x) (Icc 0 (b / 2) ×ˢ univ) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    exact hL.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      (fun _ hz => ⟨hz.1, mem_univ _⟩)
  have hEq : (fun sample => g sample b x) =ᵐ[P] fun sample =>
      pairKernel (w sample) (fun y => L 0 y x) :=
    hg.mono fun sample he => completed_scalar_pair_internal S hκ hκ' (half_pos hb.1)
      (half_lt_self hb.1) hb.2 hPos hk he x (J := fun t y => L t y x)
      hLx (fun a ha y => hLq a ha y x)
  have hTb : T + b ≤ 2 := (add_le_add hT.2 (hb.2.trans hH.2)).trans (by norm_num)
  have hPt := hHiggs (T := T) (b := b) hT.1 hb.1 hTb hPosₑ hpₑ' hL₀
    (fun y x => by simpa only [sub_zero] using hLB 0 ⟨le_rfl, (half_pos hb.1).le⟩ y x)
    hW w (hZRows) x
  obtain ⟨ξ, hξ⟩ := torusProj_surjective x
  have hs : ContDiff ℝ (⊤ : ℕ∞) ((fun y => L 0 y x) ∘ torusProj) :=
    hξ ▸ hL₀.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨F, _, he⟩ := hW.noiseHiggs.exists_pairKernel_eq_cylindricalVectorIntegral_of_uncutTests
    le_rfl (show IsFundamentalSolOn _ _ _ from hpₑ') hs (hZRows)
  exact ⟨(hW.noiseHiggs.stronglyMeasurable_cylindricalVectorIntegral F).aestronglyMeasurable.congr
    (hEq.trans he).symm, fun p hp => (eLpNorm_congr_ae hEq).le.trans (hPt p hp)⟩

private theorem forecast_conn_moments (S : YMHSetting n 𝔤 V) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
      {W : Ω → ℝ → TestDual Noise}, IsCylindricalWiener 𝓕 P W →
      ∀ {ϰ T t s α : ℝ}, 0 < kappaOf ϰ → kappaOf ϰ < 1 →
      T ∈ Ioc 0 (1 / 128) → t ∈ Ioc 0 (1 / 128) → 0 ≤ s → s < T → α ≤ 1 / 8 →
      ∀ {z : Split 𝔤 V} {d : Prepared S}, IsPrepared S ϰ T.toNNReal z d →
      ∀ {A : Torus2 → Conn} {B : ℝ → Torus2 → Conn}, IsSmoothYMFlowFrom S A B →
      ∀ {χ ρ : ℝ → ℝ}, χ ∈ dyadicCutoffClass → ρ ∈ mollifierClass →
      (∀ r ∈ Icc 0 T, Real.exp (4 * ‖S.bracket.toContinuousBilinearMap‖ *
          ((∫ w in r..T, ⨆ y : Torus2, ‖curvature S (d.B w) y 0 1‖) +
            ∫ w in 0..t, ⨆ y : Torus2, ‖curvature S (B w) y 0 1‖)) *
          (1 + weightedCurvatureGradient01L1 S S.bracket B (t / 2) t) ≤
        max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖) * T ^ (-α) * t ^ (-α)) →
      ∀ (U : Ω → TestDual Conn) (u : Ω → ℝ → Torus2 → Conn),
      (∀ᵐ sample ∂P, ∃ (F : ℝ → TestDual Conn) (Z : ℝ → TestDual V),
        IsLinearLimit ϰ (T - s) χ ρ (modWindowQ d s) (modWindowP d s)
          (modWindowNoise (W sample) s) F Z ∧ U sample = F (T - s) ∧
        IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) t B (U sample) (u sample)) →
      (∀ x, AEStronglyMeasurable (fun sample => u sample t x) P ∧
        ∀ p ≥ (2 : ℝ), eLpNorm (fun sample => u sample t x) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (C * Real.sqrt p * t ^ (-1 / 4 : ℝ))) ∧
      ∃ J : Torus2 × Ω → 𝔤, StronglyMeasurable J ∧
        (∀ᵐ sample ∂P, ∀ᵐ x ∂(volume : Measure Torus2),
          J (x, sample) = covariantCurl S (B t) (u sample t) x) ∧
        ∀ x p, 2 ≤ p → eLpNorm (fun sample => J (x, sample)) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (C * Real.sqrt p * t ^ (-3 / 4 : ℝ)) := by
  obtain ⟨V₀, hV₀, hValue⟩ := exists_forecastGaussian_scaled_value_moments_internal.{uLaw}
    (E := Conn)
  obtain ⟨D₀, hD₀, hDerivative⟩ := exists_firstForecast_gradientMoments_of_growth_internal.{uLaw} S
  let M := max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  let C := (V₀ + 2 * D₀) * M
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro Ω mΩ P _ 𝓕 W hW ϰ T t s α hκ hκ₁ hT ht hs hsT hα z d hd A B hB χ ρ hχ hρ
    hGrowth U u hu
  let Bp (r : ℝ) := B (-T + r)
  have hBp : IsYMFlowOn S (Icc T (s + 2)) Bp :=
    (hB.1.comp_const_add (-T)).mono fun r hr => by
      change 0 ≤ -T + r
      linarith [hr.1]
  have hShift : (fun r => Bp (T + r)) = B := by
    funext r
    simp only [Bp, ← add_assoc, neg_add_cancel, zero_add]
  have hEnd : T + t ∈ Ioc T (s + 2) :=
    ⟨lt_add_of_pos_right T ht.1, by linarith [hT.2, ht.2]⟩
  obtain ⟨qp, hqp, Kp, hKp⟩ := exists_jumpKernel_data S (hEnd.1.trans_le hEnd.2) hBp
  let Q (r : ℝ) (y : Torus2) (b : ℝ) (x : Torus2) := ∫ w, (Kp b x w).comp (d.q r y T w)
  have hLim := roughJump_glued_value_window_internal S hW hκ hκ₁ hT ht hs hsT hd
    hBp hqp hKp hχ hρ U u (hShift.symm ▸ hu)
  have hd' := hd
  unfold IsPrepared at hd'
  rw [Real.coe_toNNReal _ hT.1.le] at hd'
  obtain ⟨_, _, _, _, _, _, _, _, hInit, _, _, _, _, _, _, hqd, _⟩ := hd'
  have hPre : IsYMFlowOn S (Ioc s T) d.B :=
    hInit.1.2.1.mono fun _ hr => ⟨hs.trans_lt hr.1, hr.2⟩
  have hq := IsCovHeatKernelCurv.comp_const_add S S.bracket hs hqd
  let q : Kernel Conn := fun r y b x => d.q (s + r) y (s + b) x
  have hQ (r : ℝ) (_ : r ∈ Ioo s T) (y : Torus2) (b : ℝ) (_ : b ∈ Ioc T (s + 2))
      (x : Torus2) : Q r y b x = ∫ w, (Kp b x w).comp (q (r - s) y (T - s) w) := by
    simp only [Q, q, add_sub_cancel]
  obtain ⟨_, hInt, _⟩ := hInit.exists_integral_curvatureSup_le hκ₁
  have hInt' : IntervalIntegrable (fun r => ⨆ y : Torus2, ‖curvature S (d.B r) y 0 1‖)
      volume s T := by
    apply hInt.mono_set
    rw [uIcc_of_le hsT.le, uIcc_of_le hT.1.le]
    exact Icc_subset_Icc_left hs
  let F (D : ℝ → Torus2 → Conn) (r : ℝ) := ⨆ y : Torus2, ‖curvature S (D r) y 0 1‖
  have hTranslate : (∫ w in T..(T + t), F Bp w) = ∫ w in 0..t, F B w := by
    calc
      _ = ∫ w in 0..t, F Bp (T + w) := by
        simpa only [add_zero] using
          (intervalIntegral.integral_comp_add_left (F Bp) T (a := (0 : ℝ)) (b := t)).symm
      _ = _ := intervalIntegral.integral_congr fun w _ => congrArg
        (fun A => ⨆ y : Torus2, ‖curvature S A y 0 1‖) (congrFun hShift w)
  have hWeighted :
      weightedCurvatureGradient01L1 S S.bracket Bp (T + t / 2) (T + t) =
        weightedCurvatureGradient01L1 S S.bracket B (t / 2) t := by
    unfold weightedCurvatureGradient01L1
    rw [add_comm T (t / 2), add_comm T t, ← intervalIntegral.integral_comp_add_right]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only
    rw [show Bp (r + T) = B r by simpa only [add_comm r T] using congrFun hShift r,
      add_sub_add_right_eq_sub]
  have hG (r : ℝ) (hr : r ∈ Ioo s T) : Real.exp (4 * ‖S.bracket.toContinuousBilinearMap‖ *
      ((∫ w in r..T, F d.B w) + ∫ w in T..(T + t), F Bp w)) *
      (1 + weightedCurvatureGradient01L1 S S.bracket Bp (T + t / 2) (T + t)) ≤
        M * (T ^ (-α) * t ^ (-α)) := by
    rw [hWeighted, hTranslate, ← mul_assoc]
    exact hGrowth r ⟨hs.trans hr.1.le, hr.2.le⟩
  have hV (r : ℝ) (hr : r ∈ Ioo s T) :
      Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
        ((∫ w in r..T, F d.B w) + ∫ w in T..(T + t), F Bp w)) ≤
        M * T ^ (-α) * t ^ (-α) := by
    have hNonneg (D : ℝ → Torus2 → Conn) (r : ℝ) : 0 ≤ F D r :=
      Real.iSup_nonneg fun _ => norm_nonneg _
    have hi : 0 ≤ (∫ w in r..T, F d.B w) + ∫ w in T..(T + t), F Bp w :=
      add_nonneg (intervalIntegral.integral_nonneg_of_forall hr.2.le (hNonneg d.B))
        (intervalIntegral.integral_nonneg_of_forall hEnd.1.le (hNonneg Bp))
    have hw : 0 ≤ weightedCurvatureGradient01L1 S S.bracket B (t / 2) t :=
      intervalIntegral.integral_nonneg_of_forall (half_le_self ht.1.le) fun _ =>
        mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity)
          (Real.iSup_nonneg fun _ => norm_nonneg _))
    have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (show 2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ 4 * ‖S.bracket.toContinuousBilinearMap‖
        by linarith [norm_nonneg S.bracket.toContinuousBilinearMap]) hi)
    have hOne : 1 ≤ 1 + weightedCurvatureGradient01L1 S S.bracket Bp (T + t / 2) (T + t) := by
      rw [hWeighted]
      linarith
    rw [← mul_assoc] at hG
    exact hExp.trans ((le_mul_of_one_le_right (Real.exp_nonneg _) hOne).trans (hG r hr))
  obtain ⟨V, hVmeas, hVL⟩ := hW.noiseConn.exists_stronglyMeasurable_jumpField S
    hs hsT hPre hInt' hBp hq hqp hKp hQ hEnd.1 hEnd.2
  have hVAE (x : Torus2) : (fun sample => V (x, sample)) =ᵐ[P] fun sample => u sample t x :=
    tendstoInMeasure_ae_unique
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hVL x))
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hLim x))
  have hSmooth : ∀ᵐ sample ∂P, ContDiff ℝ 2 (u sample t ∘ torusProj) :=
    hu.mono fun _ ⟨_, _, _, _, hProp⟩ =>
      (contDiff_torusLift_slice hProp.1.1 ⟨ht.1, le_rfl⟩).of_le (by simp)
  choose G hGm hGL hGI using fun i : Fin 2 =>
    roughJump_glued_gradient_window_internal S hW.noiseConn hs hsT hT.2 ht hPre hBp
      hInt' hq hqp hKp hQ i hSmooth hLim
  borelize 𝔤 Conn
  let pr (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  let J (y : Torus2 × Ω) := G 0 y 1 - G 1 y 0
  have hJm : StronglyMeasurable J :=
    ((pr 1).continuous.comp_stronglyMeasurable (hGm 0)).sub
      ((pr 0).continuous.comp_stronglyMeasurable (hGm 1))
  refine ⟨?_, J, hJm, ?_, ?_⟩
  · intro x
    have hMeas : StronglyMeasurable (fun sample => V (x, sample)) :=
      hVmeas.comp_measurable (measurable_const.prodMk measurable_id)
    refine ⟨hMeas.aestronglyMeasurable.congr (hVAE x), ?_⟩
    intro p hp
    have hBound (r : ℝ) (hr : r ∈ Ioo s T) (y : Torus2) :
        ‖Q r y (T + t) x‖ ≤ (M * T ^ (-α) * t ^ (-α)) *
          torusHeatKernel (T + t - r) (x - y) :=
      (norm_jumpKernel_le_of_Ioc S hPre hBp hq hqp hKp hQ hr hEnd y x).trans
        (mul_le_mul_of_nonneg_right (hV r hr) (torusHeatKernel_pos (by linarith [hr.2, ht.1]) _).le)
    refine (hValue hW.noiseConn hs hsT (hT.2.trans (by norm_num))
      ⟨ht.1, ht.2.trans (by norm_num)⟩ hM.le hα hα x _
      (contDiffOn_jumpKernel_source S hBp hq hqp hKp hQ hEnd x) hBound _ (hLim x) p hp).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hc : V₀ * M ≤ C := by dsimp only [C]; nlinarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))
      (Real.rpow_nonneg ht.1.le _)
  · filter_upwards [hGI 0, hGI 1, hSmooth] with sample h₀ h₁ hSm
    filter_upwards [h₀, h₁] with x h₀x h₁x
    have hComp (k i : Fin 2) :
        (torusPartial k (u sample t) x + oneFormKernelConnection S.bracket
          (Bp (T + t)) k x (u sample t x)) i =
          covD S.bracket (B t) k (fun y => u sample t y i) x := by
      have hp := torusPartial_clm_comp (pr i) (hSm.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)) k x
      change torusPartial k (fun y => u sample t y i) x = (torusPartial k (u sample t) x) i at hp
      change (torusPartial k (u sample t) x) i +
        (∑ l : Fin 2, S.bracket (if l = i then Bp (T + t) x k else 0) (u sample t x l)) = _
      rw [congrFun hShift t, covD, hp, Finset.sum_eq_single i]
      · simp
      · intro l _ hl
        simp [hl]
      · simp
    simp only [J, h₀x, h₁x, hComp, covariantCurl]
  · intro x p hp
    have hMom (i : Fin 2) := hDerivative hW.noiseConn hs hsT hT.2 ht hα hα hM.le
      hPre hBp hq hqp hKp hQ hG x i (fun sample => G i (x, sample)) (hGL i x) p hp
    let e := ENNReal.ofReal p
    have he : 1 ≤ e := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hPr (i j : Fin 2) :
        eLpNorm (fun sample => G i (x, sample) j) e P ≤
          eLpNorm (fun sample => G i (x, sample)) e P :=
      eLpNorm_mono
        (((pr j).continuous.comp_stronglyMeasurable
          ((hGm i).comp_measurable (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
        (fun _ => PiLp.norm_apply_le _ _)
    refine (eLpNorm_sub_le (f := fun sample => G 0 (x, sample) 1)
      (g := fun sample => G 1 (x, sample) 0) he).trans ?_
    refine (add_le_add ((hPr 0 1).trans (hMom 0)) ((hPr 1 0).trans (hMom 1))).trans ?_
    have hCoef : 0 ≤ D₀ * M * Real.sqrt p * t ^ (-3 / 4 : ℝ) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg ht.1.le _)
    rw [← ENNReal.ofReal_add hCoef hCoef]
    apply ENNReal.ofReal_le_ofReal
    have hc : D₀ * M + D₀ * M ≤ C := by dsimp only [C]; nlinarith
    calc
      _ = (D₀ * M + D₀ * M) * Real.sqrt p * t ^ (-3 / 4 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))
        (Real.rpow_nonneg ht.1.le _)

private theorem forecast_scale_eLpNorm {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {q : ℝ≥0∞} {f : Ω → E} (hf : AEStronglyMeasurable f μ)
    {t a L : ℝ} (ht : 0 < t)
    (h : eLpNorm f q μ ≤ ENNReal.ofReal (L * t ^ (-a))) :
    eLpNorm (fun sample => t ^ a * ‖f sample‖) q μ ≤ ENNReal.ofReal L := by
  change eLpNorm ((t ^ a) • fun sample => ‖f sample‖) q μ ≤ _
  rw [eLpNorm_const_smul, eLpNorm_norm _ hf, Real.enorm_eq_ofReal_abs,
    abs_of_nonneg (Real.rpow_nonneg ht.le _)]
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
  congr 1
  rw [mul_left_comm, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, mul_one]

private theorem forecast_measurable_curl (S : YMHSetting n 𝔤 V)
    {X : Type*} [MeasurableSpace X] {B : Torus2 → Conn} {A : X → Torus2 → Conn}
    (hB : Continuous B) (hA : Measurable[_, borel Conn] (Function.uncurry A))
    (hSm : ∀ x, ContDiff ℝ 1 (A x ∘ torusProj)) :
    Measurable[_, borel 𝔤] (fun p : X × Torus2 => covariantCurl S B (A p.1) p.2) := by
  borelize 𝔤 Conn
  let pr (j : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  let U := CertificateSize.Field.deterministic (Y := Unit) (fun x (_ : ℝ) => A x)
    (hA.comp (measurable_fst.prodMk measurable_snd.snd))
  let U' (j : Fin 2) := U.mapContinuous (pr j) (pr j).continuous
  let X₀ (x : X) : X × TestedWienerPath Unit := (x, fun _ => 0)
  let lift (p : X × Torus2) : (X × TestedWienerPath Unit) × ℝ × Torus2 :=
    (X₀ p.1, 0, p.2)
  have hLift : Measurable lift :=
    (measurable_fst.prodMk measurable_const).prodMk (measurable_const.prodMk measurable_snd)
  have hD (i j : Fin 2) : Measurable (fun p : X × Torus2 =>
      torusPartial i (fun y => A p.1 y j) p.2) := by
    have hM : Measurable (fun p : X × Torus2 => ((U' j).partial i).value (X₀ p.1) 0 p.2) :=
      ((U' j).partial i).measured.comp hLift
    convert hM using 1
    funext p
    exact ((U' j).partial_eq (p := X₀ p.1) (t := 0) rfl i p.2
      (CertificateSize.differentiableAt_torusLine ((pr j).contDiff.comp (hSm p.1)) i p.2)).symm
  have hPart (i j : Fin 2) : Measurable (fun p : X × Torus2 =>
      covD S.bracket B i (fun y => A p.1 y j) p.2) := by
    have h1 : Measurable (fun p : X × Torus2 => B p.2 i) :=
      ((pr i).continuous.comp hB).measurable.comp measurable_snd
    have h2 := (pr j).continuous.measurable.comp hA
    exact (hD i j).add
      (S.bracket.toContinuousBilinearMap.continuous₂.measurable.comp (h1.prodMk h2))
  exact (hPart 0 1).sub (hPart 1 0)

private theorem forecast_absMoment_of_slice_versions (S : YMHSetting n 𝔤 V)
    {p M L : ℝ} (hp : 1 ≤ p) (hM : 0 ≤ M) (hL : 0 ≤ L) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type uLaw} [MeasurableSpace Ω] {P : Measure Ω}
        [IsProbabilityMeasure P] {t γ K : ℝ},
      t ∈ Ioc 0 1 → 0 ≤ K →
      ∀ {B : ℝ → Torus2 → Conn} {H : Torus2 → V} {v : Ω → TransferRows 𝔤 V},
        ContDiff ℝ 1 (B t ∘ torusProj) →
        (∀ x, ‖curvature S (B t) x 0 1‖ ≤ M * t ^ (-5 / 4 : ℝ)) →
        (∀ᵐ sample ∂P, ∀ x, K * (eLpNorm H 4 volume).toReal ^ (γ - 4) *
          ‖(v sample).hplus t x‖ ^ 3 ≤ M * t ^ (-7 / 4 : ℝ)) →
        (∀ᵐ sample ∂P, ContDiff ℝ 1 ((v sample).a t ∘ torusProj) ∧
          Continuous ((v sample).hminus t)) →
        (∀ x, AEStronglyMeasurable (fun sample => (v sample).a t x) P ∧
          eLpNorm (fun sample => (v sample).a t x) (ENNReal.ofReal (4 * p)) P ≤
            ENNReal.ofReal (L * t ^ (-1 / 4 : ℝ)) ∧
          AEStronglyMeasurable (fun sample => (v sample).hminus t x) P ∧
          eLpNorm (fun sample => (v sample).hminus t x) (ENNReal.ofReal (4 * p)) P ≤
            ENNReal.ofReal (L * t ^ (-1 / 4 : ℝ))) →
        ∀ J : Torus2 × Ω → 𝔤, StronglyMeasurable J →
        (∀ᵐ sample ∂P, ∀ᵐ x ∂(volume : Measure Torus2),
          J (x, sample) = covariantCurl S (B t) ((v sample).a t) x) →
        (∀ x, eLpNorm (fun sample => J (x, sample)) (ENNReal.ofReal (4 * p)) P ≤
          ENNReal.ofReal (L * t ^ (-3 / 4 : ℝ))) →
        (∫⁻ sample, ENNReal.ofReal |iterationTerms S γ K t B H (v sample)| ^ (2 * p) ∂P) ≤
          ENNReal.ofReal (C * t ^ (-4 * p)) := by
  obtain ⟨C, hC, hBound⟩ := firstForecast_absMoment_of_ae_terminalMoments_internal S hp hM hL
  refine ⟨C, hC, ?_⟩
  intro Ω mΩ P _ t γ K ht hK B H v hB hF hH hSm hSlice J hJ hJAE hJB
  classical
  borelize 𝔤 Conn V
  obtain ⟨A, hA, _, hAAE⟩ := forecast_measurable_version
    (hSm.mono fun _ hx => continuous_of_continuous_comp_torusProj hx.1.continuous)
    (fun x => (hSlice x).1)
  obtain ⟨Z, hZ, _, hZAE⟩ := forecast_measurable_version
    (hSm.mono fun _ hx => hx.2) (fun x => (hSlice x).2.2.1)
  obtain ⟨G, hGAE, hG, hGsub⟩ := (hSm.and (hAAE.and hZAE)).exists_measurable_mem
  let v' (sample : Ω) : TransferRows 𝔤 V := if sample ∈ G then v sample else ⟨0, 0, 0⟩
  have hv : v' =ᵐ[P] v := (ae_iff.2 hGAE).mono fun _ hx => ite_eq_left hx
  have hA' : Measurable (fun p : Ω × Torus2 => (v' p.1).a t p.2) := by
    have hEq (p : Ω × Torus2) : (v' p.1).a t p.2 =
        (Prod.fst ⁻¹' G).indicator (A ∘ Prod.swap) p := by
      obtain ⟨y, x⟩ := p
      by_cases h : y ∈ G
      · rw [indicator_of_mem (show (y, x) ∈ Prod.fst ⁻¹' G from h)]
        change (v' y).a t x = A (x, y)
        rw [show v' y = v y from ite_eq_left h]
        exact ((hGsub y h).2.1 x).symm
      · rw [indicator_of_notMem (show (y, x) ∉ Prod.fst ⁻¹' G from h)]
        rw [show v' y = ⟨0, 0, 0⟩ from ite_eq_right h]
        rfl
    convert (hA.comp measurable_swap).indicator (hG.preimage measurable_fst) using 1
    exact funext hEq
  have hZ' : Measurable (fun p : Ω × Torus2 => (v' p.1).hminus t p.2) := by
    have hEq (p : Ω × Torus2) : (v' p.1).hminus t p.2 =
        (Prod.fst ⁻¹' G).indicator (Z ∘ Prod.swap) p := by
      obtain ⟨y, x⟩ := p
      by_cases h : y ∈ G
      · rw [indicator_of_mem (show (y, x) ∈ Prod.fst ⁻¹' G from h)]
        change (v' y).hminus t x = Z (x, y)
        rw [show v' y = v y from ite_eq_left h]
        exact ((hGsub y h).2.2 x).symm
      · rw [indicator_of_notMem (show (y, x) ∉ Prod.fst ⁻¹' G from h)]
        rw [show v' y = ⟨0, 0, 0⟩ from ite_eq_right h]
        rfl
    convert (hZ.comp measurable_swap).indicator (hG.preimage measurable_fst) using 1
    exact funext hEq
  have hA₁ (y : Ω) : ContDiff ℝ 1 ((v' y).a t ∘ torusProj) := by
    by_cases hy : y ∈ G
    · simpa only [v', ite_eq_left hy] using (hGsub y hy).1.1
    · rw [show v' y = ⟨0, 0, 0⟩ from ite_eq_right hy]
      exact contDiff_const
  let Bc := continuous_of_continuous_comp_torusProj hB.continuous
  have hJ' := forecast_measurable_curl S Bc hA' hA₁
  have hJAE' : ∀ᵐ x ∂(volume : Measure Torus2), ∀ᵐ sample ∂P,
      J (x, sample) = covariantCurl S (B t) ((v' sample).a t) x := by
    have hJM : MeasurableSet {q : Ω × Torus2 |
        J (q.2, q.1) = covariantCurl S (B t) ((v' q.1).a t) q.2} :=
      measurableSet_eq_fun (hJ.measurable.comp measurable_swap) hJ'
    apply (Measure.ae_ae_comm hJM).mp
    filter_upwards [hv, hJAE] with sample he hs
    simpa only [he] using hs
  have hH' : ∀ᵐ y ∂P, ∀ x, K * (eLpNorm H 4 volume).toReal ^ (γ - 4) *
      ‖(v' y).hplus t x‖ ^ 3 ≤ M * t ^ (-7 / 4 : ℝ) := by
    filter_upwards [hv, hH] with y he hy
    simpa only [he] using hy
  have hCont : ∀ᵐ sample ∂P,
      Continuous ((v' sample).a t) ∧ Continuous (covariantCurl S (B t) ((v' sample).a t)) ∧
        Continuous ((v' sample).hminus t) := by
    filter_upwards [hv, hSm] with sample he h
    let pr (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
    exact ⟨continuous_of_continuous_comp_torusProj (hA₁ sample).continuous,
      (continuous_covD_bracket S hB ((pr 1).contDiff.comp (hA₁ sample)) 0).sub
        (continuous_covD_bracket S hB ((pr 0).contDiff.comp (hA₁ sample)) 1),
      he.symm ▸ h.2⟩
  have hMw : ∀ᵐ x ∂(volume : Measure Torus2),
      eLpNorm (fun sample => t ^ (1 / 4 : ℝ) * ‖(v' sample).a t x‖) (ENNReal.ofReal (4 * p)) P ≤
        ENNReal.ofReal L ∧
      eLpNorm (fun sample => t ^ (3 / 4 : ℝ) * ‖covariantCurl S (B t) ((v' sample).a t) x‖)
          (ENNReal.ofReal (4 * p)) P ≤ ENNReal.ofReal L ∧
      eLpNorm (fun sample => t ^ (1 / 4 : ℝ) * ‖(v' sample).hminus t x‖)
        (ENNReal.ofReal (4 * p)) P ≤ ENNReal.ofReal L := by
    filter_upwards [hJAE'] with x hx
    obtain ⟨ham, ha, hzm, hz⟩ := hSlice x
    have hjm : AEStronglyMeasurable (fun sample => J (x, sample)) P :=
      (hJ.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    refine ⟨?_, ?_, ?_⟩
    · rw [eLpNorm_congr_ae (hv.mono fun y hy => by rw [hy])]
      exact forecast_scale_eLpNorm ham ht.1 (by simpa only [neg_div] using ha)
    · rw [eLpNorm_congr_ae (hx.mono fun y hy => by rw [← hy])]
      exact forecast_scale_eLpNorm hjm ht.1 (by simpa only [neg_div] using hJB x)
    · rw [eLpNorm_congr_ae (hv.mono fun y hy => by rw [hy])]
      exact forecast_scale_eLpNorm hzm ht.1 (by simpa only [neg_div] using hz)
  have hFinal := hBound ht hK hF hH' hA' hJ' hZ' hCont hMw
  exact (lintegral_congr_ae (hv.mono fun y hy => by rw [hy])).symm.trans_le hFinal

private theorem forecast_linearLimit_higgs_eq (S : YMHSetting n 𝔤 V) {ϰ T : ℝ}
    (hκ : 0 < kappaOf ϰ) (hκ₂ : kappaOf ϰ ≤ 2)
    {χ ρ : ℝ → ℝ} {d : Prepared S} {w : ℝ → TestDual Noise}
    {U U' : ℝ → TestDual Conn} {Z Z' : ℝ → TestDual V}
    (h : IsLinearLimit ϰ T χ ρ d.q d.p w U Z)
    (h' : IsLinearLimit ϰ T χ ρ d.q d.p w U' Z') (hT : 0 < T) :
    Z T = Z' T := by
  obtain ⟨_, _, _, _, _, _, hRep, _, hZ⟩ := h
  obtain ⟨_, _, _, _, _, _, hRep', _, hZ'⟩ := h'
  apply LinearMap.ext
  intro φ
  have ht : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  refine tendsto_nhds_unique (tendsto_apply_of_negHolderUniformLimit hκ hκ₂ ht hZ φ)
    ((tendsto_apply_of_negHolderUniformLimit hκ hκ₂ ht hZ' φ).congr fun m => ?_)
  exact congrArg (fun a => a φ)
    ((hRep' m).2.2.2.2 T ⟨hT, le_rfl⟩ |>.2.testDual_eq ((hRep m).2.2.2.2 T ⟨hT, le_rfl⟩).2)

private theorem forecast_higgs_moments (S : YMHSetting n 𝔤 V) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
      {W : Ω → ℝ → TestDual Noise}, IsCylindricalWiener 𝓕 P W →
      ∀ {C₀ ϰ : ℝ} {T : ℝ≥0} {t : ℝ}, 0 < kappaOf ϰ → kappaOf ϰ < 1 →
      (T : ℝ) ∈ Ioc 0 (1 / 128) → t ∈ Ioc 0 1 →
      ∀ {z : Split 𝔤 V} {d : Prepared S} {Bext : ℝ → Torus2 → Conn},
      IsCapPreparation S C₀ ϰ T z d Bext →
      ∀ {B : ℝ → Torus2 → Conn}, IsYMFlowOn S (Icc 0 t) B →
      ∀ {χ ρ : ℝ → ℝ}, χ ∈ dyadicCutoffClass → ρ ∈ mollifierClass →
      ∀ (Z : Ω → ℝ → TestDual V) (g : Ω → ℝ → Torus2 → V),
      (∀ᵐ sample ∂P, (∃ U, IsLinearLimit ϰ T χ ρ d.q d.p (W sample) U (Z sample)) ∧
        IsCovHeatPropagation (higgsAct S) (kappaOf ϰ) t B (Z sample T) (g sample)) →
      ∀ x, AEStronglyMeasurable (fun sample => g sample t x) P ∧
        ∀ p ≥ (2 : ℝ), eLpNorm (fun sample => g sample t x) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (C * Real.sqrt p * t ^ (-1 / 4 : ℝ)) := by
  obtain ⟨L, hL, hSlice⟩ := forecast_higgs_slice.{uLaw} S
  let D := Real.sqrt (2 * (Module.finrank ℝ V : ℝ)) * Real.sqrt L
  let C := 1 + D * (Real.sqrt (1 / 8 : ℝ))⁻¹
  have hC : 0 < C := by dsimp only [C, D]; positivity
  refine ⟨C, hC, ?_⟩
  intro Ω mΩ P _ 𝓕 W hW C₀ ϰ T t hκ hκ₁ hT ht z d Bext hd B hB χ ρ hχ hρ Z g hg x
  obtain ⟨_, pₑ, U, Z', _, hpₑ, hWhole, _, hZRows⟩ :=
    hd.1.exists_ae_rough_restart_tested_limits_internal hW hT.2 hd.2.1 hd.2.2.1 hχ hρ
  have hPosₑ : IsYMFlowOn S (Ioc 0 (T : ℝ)) Bext := hd.2.2.1.1.2.1.mono
    (Ioc_subset_Ioc_right (by linarith [T.coe_nonneg]))
  have hpₑ' : IsCovHeatKernel (higgsAct S) (T : ℝ) Bext pₑ :=
    IsFundamentalSolOn.mono_horizon (by linarith [T.coe_nonneg]) hpₑ
  have hIdent : ∀ᵐ sample ∂P, Z sample T = Z' sample T := by
    filter_upwards [hg, hWhole] with sample ⟨⟨F, hF⟩, _⟩ hy
    exact forecast_linearLimit_higgs_eq S hκ (by linarith) hF hy hT.1
  have hg' : ∀ᵐ sample ∂P,
      IsCovHeatPropagation (higgsAct S) (kappaOf ϰ) t B (Z' sample T) (g sample) := by
    filter_upwards [hg, hIdent] with sample hy he
    exact he ▸ hy.2
  have hPos := hB.mono Ioc_subset_Icc_self
  obtain ⟨k, hk⟩ := (exists_isCovHeatKernel_and_unique_on_of_smooth_skewAction
    (higgsAct S) S.inner_rhoStar_left hPos.1).1
  have hT₁ : (T : ℝ) ∈ Ioc 0 1 := ⟨hT.1, hT.2.trans (by norm_num)⟩
  obtain ⟨hMeas, hMom⟩ := hSlice hW hκ hκ₁ hT₁ ht hPosₑ hpₑ' hB hk
    (fun sample => Z' sample T) g hg' (hZRows T ⟨T.coe_nonneg, le_rfl⟩) t ⟨ht.1, le_rfl⟩ x
  refine ⟨hMeas, fun p hp => (hMom p hp).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hLog := completedLollipop_scaledLog_le_internal (H := 1) (s := t) (θ := 1 / 8)
    (α := 0) (β := 0) (ν := 1 / 4) hT₁ ⟨zero_lt_one, le_rfl⟩ ht
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hId : ((T : ℝ) + t) / t = 1 + T / t := by
    rw [add_div, div_self ht.1.ne', add_comm]
  simp only [neg_zero, Real.rpow_zero, Real.one_rpow, one_mul, mul_one] at hLog
  have hS : Real.sqrt (Real.log (1 + T / t)) ≤
      (Real.sqrt (1 / 8 : ℝ))⁻¹ * t ^ (-1 / 4 : ℝ) := by
    rw [show (-1 / 4 : ℝ) = -(1 / 4) by norm_num, Real.rpow_neg ht.1.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos ht.1 _)).2 (by simpa only [mul_comm] using hLog)
  rw [hId, Real.sqrt_mul hL.le]
  calc
    _ ≤ Real.sqrt p * D * ((Real.sqrt (1 / 8 : ℝ))⁻¹ * t ^ (-1 / 4 : ℝ)) := by
      dsimp only [D]
      rw [← mul_assoc (Real.sqrt (2 * (Module.finrank ℝ V : ℝ))), ← mul_assoc]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_left _ _) |>.trans hS) ?_
      positivity
    _ ≤ _ := by
      have hD : D * (Real.sqrt (1 / 8 : ℝ))⁻¹ ≤ C := le_add_of_nonneg_left zero_le_one
      rw [show Real.sqrt p * D * ((Real.sqrt (1 / 8 : ℝ))⁻¹ * t ^ (-1 / 4 : ℝ)) =
        (D * (Real.sqrt (1 / 8 : ℝ))⁻¹) * Real.sqrt p * t ^ (-1 / 4 : ℝ) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (Real.sqrt_nonneg _))
        (Real.rpow_nonneg ht.1.le _)

private theorem firstForecastFresh_internal (S : YMHSetting n 𝔤 V) :
    ForModifiedRuns.{uLaw} S (ℝ → ℝ → ℝ)
      fun _ _ _ C _ _ {_ _ _ δ _ _} [_] _ D k R P W => ForecastFirstFreshAt D k R P W (C δ) := by
  intro χ hχ
  filter_upwards [eventually_firstForecast_curvatureGrowth_internal S] with C₀ hGrowth
  filter_upwards [eventually_forecastMoment_parameters_internal,
    self_mem_nhdsWithin (s := Ioi (2 : ℝ))] with γ₀ hReg hγ₀
  filter_upwards [Ioo_mem_nhdsGT (show (4 : ℝ) < 9 / 2 by norm_num)] with γ₁ hγ₁
  refine Eventually.of_forall fun a => ?_
  filter_upwards [hReg, hGrowth, exists_forecastTransfer_kernel_internal.{uLaw} S χ hχ,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ϰ hReg hGrowth hWin hϰ
  obtain ⟨eG, heG, hα, hαsmall, hGrowth⟩ := hGrowth
  obtain ⟨eW, heW, hWin⟩ := hWin
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκ₂ : kappaOf ϰ < 1 / 2 := (pow_le_of_le_one hϰ.1.le
    (hϰ.2.le.trans (by norm_num)) (by decide : (64 : ℕ) ≠ 0)).trans_lt hϰ.2
  have hκ₁ : kappaOf ϰ < 1 := hκ₂.trans (by norm_num)
  have hγ₀' : (2 : ℝ) < γ₀ := hγ₀
  have hr : 4 ≤ rOf ϰ := by
    have h : ϰ ^ (128 : ℕ) ≤ 1 / 4 := calc
      _ ≤ ϰ ^ (2 : ℕ) := pow_le_pow_of_le_one hϰ.1.le
        (hϰ.2.le.trans (by norm_num)) (by decide)
      _ ≤ (1 / 2 : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ hϰ.1.le hϰ.2.le _
      _ = _ := by norm_num
    rw [rOf, zpow_neg]
    rw [← one_div]
    exact (le_div_iff₀ (pow_pos hϰ.1 _)).2 (by nlinarith)
  have hSum : γ₀⁻¹ + (rOf ϰ)⁻¹ ≤ 1 / 2 := by linarith [hReg.1, hα]
  obtain ⟨C₁, hC₁, hConn⟩ := forecast_conn_moments.{uLaw} S
  obtain ⟨C₂, hC₂, hHiggs⟩ := forecast_higgs_moments.{uLaw} S
  let e := min (10 ^ (-10 : ℤ) : ℝ) (min eG eW)
  have he : e ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)) :=
    ⟨lt_min (by positivity) (lt_min heG heW.1), min_le_left _ _⟩
  refine ⟨1, 1, zero_lt_one, zero_lt_one, fun c₄ _ cᵣ _ Krough _ =>
    ⟨1, zero_lt_one, fun Kmid hKmid => ⟨e, he, ?_⟩⟩⟩
  intro ε hε
  have hKmid₀ : 0 ≤ Kmid := zero_le_one.trans hKmid
  obtain ⟨M₀, hM₀, hHiggsCoefficient⟩ := firstForecast_higgsCoefficient_le_internal S hKmid₀
    ⟨hγ₁.1.le, hγ₁.2.le⟩
  let M := max 1 M₀
  let L (p : ℝ) := max C₁ C₂ * Real.sqrt (4 * p)
  have hL (p : ℝ) : 0 ≤ L p := mul_nonneg (hC₁.le.trans (le_max_left _ _)) (Real.sqrt_nonneg _)
  let hMoment (p : ℝ) (hp : 1 ≤ p) :=
    forecast_absMoment_of_slice_versions.{uLaw} S hp
      (zero_le_one.trans (le_max_left 1 M₀)) (hL p)
  let Cp (p : ℝ) := if hp : 1 ≤ p then (hMoment p hp).choose else 1
  have hεG : ε ∈ Ioc 0 eG :=
    ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hεW : ε ∈ Ioc 0 eW :=
    ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hεsmall : ε ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)) := ⟨hε.1, hε.2.trans he.2⟩
  have hεtiny : ε ≤ 1 / 128 := hεsmall.2.trans (by norm_num)
  refine ⟨1, zero_lt_one, fun Cchange _ => ?_⟩
  let k : Coefficients := ⟨γ₁, c₄, cᵣ, Kmid, Cchange⟩
  refine ⟨1, zero_lt_one, fun _ => Cp, ?_⟩
  intro ρ hρ δ hδ D E hOrd Ω mΩ P hP 𝓕 hRC W hW hNull L₀ hL₀ z₀ hz₀ hA₀ hH₀ R hRun
  obtain ⟨_, _, hWindows⟩ := hWin ρ hρ hεW hOrd
  obtain ⟨hWindows, _⟩ := hWindows hW
  intro p hp m
  obtain ⟨u, z, hu, hz, hActual, hFixed⟩ :=
    firstForecast_endpointTests_internal hOrd hκ hκ₁ hεsmall hχ hρ hW hRun.1 hRun.2.1 m
  obtain ⟨Y, _, hY, _, hId⟩ := forecast_run_kernels hκ hκ₁ hγ₁.1 hNull hRun.2.1 m u z hu hz
  refine ⟨Y, hY, ?_, ?_⟩
  · obtain ⟨_, hFore, _⟩ := hRun.2.2.2.2 m
    filter_upwards [hId, hFore, hActual] with x hx hFore hAct
    obtain ⟨Hp, hHp, hTransfer⟩ := hFore
    exact (hx _ Hp _ _ _ hHp hTransfer hAct.2.2.1 hAct.2.2.2).1.symm
  have hSmooth := (hRun.2.1 m).2.2.2.2.2.2.2.2.1
  filter_upwards [hId, hSmooth] with x hId hSmooth
  let b := R.state m x
  let d := D.base.plan b
  let T := R.T (m + 1) x
  let t := R.T₂ D k W (m + 1) x
  let s := plannedHalf D k b
  let A := R.plannedPlus D W (m + 1) x
  let H := R.plannedHiggs D (m + 1) x
  let B := R.forecastFlow (m + 1) x
  obtain ⟨hPrep, hSlab, _, _, hInit⟩ := hOrd.2.2.2.1 b
  have hTcap : T ≤ (capOf S ε δ (rOf ϰ) γ₀ b.val.1.Aplus b.val.1.Hplus b.val.2 : ℝ) := le_rfl
  have htcap : t ≤ (capOf S ε δ (rOf ϰ) γ₀ A H (R.forecastLevel D k W (m + 1) x) : ℝ) := le_rfl
  have hT₀ : 0 < T := hInit.1.1
  have ht₀ : 0 < t := NNReal.coe_pos.mpr hSmooth.1
  have hTt : T ≤ 1 / 128 := hTcap.trans
    ((forecast_cap_le_min_internal S hε.1.le hδ.1.le _ _ _).trans
      ((min_le_left _ _).trans hεtiny))
  have htt : t ≤ 1 / 128 := htcap.trans
    ((forecast_cap_le_min_internal S hε.1.le hδ.1.le _ _ _).trans
      ((min_le_left _ _).trans hεtiny))
  have hTsmall : T ∈ Ioc 0 (1 / 128) := ⟨hT₀, hTt⟩
  have htsmall : t ∈ Ioc 0 (1 / 128) := ⟨ht₀, htt⟩
  have hT₁ : T ∈ Ioc 0 1 := ⟨hT₀, hTt.trans (by norm_num)⟩
  have ht₁ : t ∈ Ioc 0 1 := ⟨ht₀, htt.trans (by norm_num)⟩
  have hs : (s : ℝ) ≤ T / 2 := by
    dsimp only [s, T, ModifiedRun.T, ModifiedRun.TNN, plannedHalf, halfDelay]
    split
    · rw [NNReal.coe_div, NNReal.coe_ofNat]
      exact le_rfl
    · exact div_nonneg (NNReal.coe_nonneg _) (by norm_num)
  have hsT := hs.trans_lt (half_lt_self hT₀)
  have hsEq : min s (stateCap S ϰ a ε δ γ₀ b / 2) = s := min_eq_left
    (NNReal.coe_le_coe.mp (by rw [NNReal.coe_div, NNReal.coe_ofNat]; exact hs))
  have hLin : ∀ᵐ y ∂P, ∃ (F U : ℝ → TestDual Conn) (Q Z : ℝ → TestDual V),
      IsLinearLimit ϰ (T - s) χ ρ (modWindowQ d s) (modWindowP d s)
        (shiftNoise W (fun _ => (s : WithTop ℝ≥0)) y) F Q ∧
      IsLinearLimit ϰ T χ ρ d.q d.p (W y) U Z := (hWindows b s).mono fun y ⟨U, Z, U', hw⟩ => by
    rw [hsEq] at hw
    obtain ⟨F, Q, hF⟩ := forecast_window_limits hW hw
    exact ⟨F, U, Q, Z, hF, hw.1⟩
  have hH : Continuous H := continuous_of_continuous_comp_torusProj hSmooth.2.2.1.continuous
  have hB : IsSmoothYMFlowFrom S A B := hSmooth.2.2.2
  obtain ⟨F, U, Q, Z, v, Hp, hHp, hv⟩ := forecast_exists_rows hκ hκ₂ ht₁ hT₀ hsT hB hH hLin
  have hWin : ∀ᵐ y ∂P, ∃ (f : ℝ → TestDual Conn) (g : ℝ → TestDual V),
      IsLinearLimit ϰ (T - s) χ ρ (modWindowQ d s) (modWindowP d s)
        (modWindowNoise (W y) s) f g ∧ F y (T - s) = f (T - s) ∧
      IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) t B (F y (T - s)) (v y).a := by
    filter_upwards [hv] with y hy
    have he : shiftNoise W (fun _ => (s : WithTop ℝ≥0)) y = modWindowNoise (W y) s :=
      funext (shiftNoise_apply_of_eq_coe rfl)
    exact ⟨F y, Q y, he ▸ hy.1, rfl, hy.2.2.1⟩
  have hPr : IsCapPreparation S C₀ ϰ T.toNNReal b.val.1 d (D.base.continuation b) := by
    simpa only [T, ModifiedRun.T, ModifiedRun.TNN, Real.toNNReal_coe, Function.comp_apply, b, d]
      using hPrep
  have hSlab' : PreparedSlabBounds S C₀ ϰ a γ₀ T b.val.1 d := hSlab
  obtain ⟨hCurv, hKernel⟩ := hGrowth (γ₁ := γ₁) hεG hT₁ ht₁
    (show t ≤ (forecastCap S ϰ ε δ γ₀ γ₁ A H : ℝ) from htcap) hSlab' hB
  obtain ⟨hA, J, hJ, hJEq, hJB⟩ := hConn hW hκ hκ₁ hTsmall htsmall s.coe_nonneg hsT hαsmall
    hPr.1 hB hχ hρ hKernel (fun y => F y (T - s)) (fun y => (v y).a) hWin
  have hClosed : IsYMFlowOn S (Icc 0 t) B := hB.1.mono Icc_subset_Ici_self
  have hZ := hHiggs hW hκ hκ₁ hTsmall ht₁ hPrep hClosed hχ hρ Z (fun y => (v y).hminus)
    (hv.mono fun y hy => ⟨⟨U y, hy.2.1⟩, hy.2.2.2.2⟩)
  have hTscale := htcap.trans (forecast_cap_timeScale1_internal S A H
    (R.forecastLevel D k W (m + 1) x))
  have hHC : ∀ᵐ y ∂P, ∀ w, Kmid * (eLpNorm H 4 volume).toReal ^ (γ₁ - 4) *
      ‖(v y).hplus t w‖ ^ 3 ≤ M * t ^ (-7 / 4 : ℝ) := by
    filter_upwards [hv] with y hy w
    exact (hHiggsCoefficient hr (by linarith) hSum hκ hκ₂ ht₁ hTscale hB hH hHp hy.2.2.2.1 w).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht₀.le _))
  have hSmoothRows : ∀ᵐ y ∂P, ContDiff ℝ 1 ((v y).a t ∘ torusProj) ∧
      Continuous ((v y).hminus t) := by
    filter_upwards [hv] with y hy
    have ht' : t ∈ Ioc 0 t := ⟨ht₀, le_rfl⟩
    exact ⟨(contDiff_torusLift_slice hy.2.2.1.1.1 ht').of_le (by simp),
      continuous_of_continuous_comp_torusProj
        (contDiff_torusLift_slice hy.2.2.2.2.1.1 ht').continuous⟩
  have hCurv' (w : Torus2) : ‖curvature S (B t) w 0 1‖ ≤ M * t ^ (-5 / 4 : ℝ) :=
    (hCurv w).trans (le_mul_of_one_le_left (Real.rpow_nonneg ht₀.le _) (le_max_left _ _))
  have hB' : ContDiff ℝ 1 (B t ∘ torusProj) :=
    (contDiff_torusLift_slice hClosed.1 ⟨ht₀.le, le_rfl⟩).of_le (by simp)
  have hq : (2 : ℝ) ≤ 4 * p := by linarith
  have hScale (C θ : ℝ) (hC : C ≤ max C₁ C₂) :
      C * Real.sqrt (4 * p) * t ^ θ ≤ L p * t ^ θ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))
      (Real.rpow_nonneg ht₀.le _)
  have hBound := (hMoment p hp).choose_spec.2 ht₁ hKmid₀ hB' hCurv' hHC hSmoothRows (fun w =>
    ⟨(hA w).1, ((hA w).2 _ hq).trans (ENNReal.ofReal_le_ofReal (hScale _ _ (le_max_left _ _))),
      (hZ w).1, ((hZ w).2 _ hq).trans (ENNReal.ofReal_le_ofReal (hScale _ _ (le_max_right _ _)))⟩)
    J hJ hJEq (fun w => (hJB w _ hq).trans
      (ENNReal.ofReal_le_ofReal (hScale _ _ (le_max_left _ _))))
  obtain ⟨hN, hLaw⟩ := forecast_fixed_paths hW s
  let N (y : Ω) : Paths :=
    (testedConnectionPath (shiftNoise W (fun _ => (s : WithTop ℝ≥0))) y, testedHiggsPath W y)
  have hEq : ∀ᵐ y ∂P, Y (x, N y) = iterationTerms S k.γ₁ k.Kmid t B H (v y) := by
    filter_upwards [hFixed x, hv] with y hTests hy
    obtain ⟨hu, hz⟩ := hTests (F y) (U y) (Q y) (Z y) hy.1 hy.2.1
    exact (hId (N y) Hp (Z y T) (F y (T - s)) (v y) hHp hy.2.2 hu hz).1
  let g (w : Paths) := ENNReal.ofReal |Y (x, w)| ^ (2 * p)
  have hg : Measurable g := ENNReal.continuous_rpow_const.measurable.comp
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      (hY.comp measurable_prodMk_left)))
  change (∫⁻ w, g w ∂_) ≤ ENNReal.ofReal (Cp p * t ^ (-4 * p))
  rw [← hLaw, lintegral_map hg hN]
  refine (lintegral_congr_ae (hEq.mono fun _ he => congrArg
    (fun v : ℝ => ENNReal.ofReal |v| ^ (2 * p)) he)).trans_le ?_
  simpa only [Cp, dite_eq_left hp, k] using hBound

/-- Internal (#98; J11/E). The unrestricted forecast bounds at the incoming
and partial histories. -/
theorem unrestrictedForecastGoal_internal_thm (S : YMHSetting n 𝔤 V) :
    unrestrictedForecastGoal.{uLaw, _, _} S :=
  unrestrictedForecastGoal_of_first_fresh_moments_internal S (firstForecastFresh_internal S)

end YangMillsGlobal.Modified

end
