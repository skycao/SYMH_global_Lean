/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.ModifiedNearYMExpectationTwo
public import YangMillsGlobal.Global.ModifiedLinearWindows
public import YangMillsGlobal.Global.OneStepEstimates
public import YangMillsGlobal.Heat.RoughStartScalarLp

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.Distributions.Gaussian.Real
import YangMillsGlobal.Deterministic.IterationBackground
import YangMillsGlobal.Deterministic.IterationSystemBounds
import YangMillsGlobal.Frozen.Section5.DeterministicSystemUniqueness
import YangMillsGlobal.Global.AdmissibleRestartHiggs
import YangMillsGlobal.Global.AdmissibleRestartSmallness
import YangMillsGlobal.Global.ModifiedForecastMomentsFour
import YangMillsGlobal.Global.OrdinaryCertificate
import YangMillsGlobal.Global.OrdinaryCertificateSize
import YangMillsGlobal.Global.OrdinaryCloseAndSelect
import YangMillsGlobal.Global.OrdinaryCloseAndSelectTwo
import YangMillsGlobal.Global.OrdinaryForecastMajorant
import YangMillsGlobal.Global.OrdinaryRoughJumpThree
import YangMillsGlobal.Heat.CovariantLpContraction
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Heat.CurvaturePotentialWordLeibniz
import YangMillsGlobal.Heat.KernelRowBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.InvNorm.RelativeGaugeReferenceDefect
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.Stochastic.CylindricalLollipopCurvatureUniform
import YangMillsGlobal.Stochastic.CylindricalIntegration
import YangMillsGlobal.Stochastic.JumpCurlDiv
import YangMillsGlobal.Stochastic.JumpKernel
import YangMillsGlobal.Stochastic.RefinedFluctuations
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.Stochastic.SlabFieldChaos
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.CovariantIntegral
import YangMillsGlobal.YMFlow.FlatHeat.TorusTranslation
import YangMillsGlobal.YMFlow.RoughBackgroundAdjointCovariance
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Fixed-window stochastic means for the near-Yang–Mills estimate -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Interval NNReal Topology Matrix.Norms.Elementwise

namespace YangMillsGlobal.Modified

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Kern" => (ℝ → Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn)

/-- Internal (#98; TeX L14857–14868). The uncentered curl-square mean of the
selected first-half transfer equals the deterministic trace on the unsplit slab. -/
theorem nearYM_midpointCurlMean_eq_trace_internal (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ → TestDual Noise}
    (hW : IsCylindricalWiener 𝓕 P W) {ϰ T : ℝ}
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hT : T ∈ Ioc (0 : ℝ) (1 / 128))
    {z : Split 𝔤 V} {d : Prepared S}
    (hd : IsPrepared S ϰ T.toNNReal z d)
    (hHalf : IsPrepared S ϰ (T / 2).toNNReal z d)
    {Bp : ℝ → Torus2 → Conn} (hBp : IsSmoothYMFlowFrom S (d.B (T / 2)) Bp)
    (hAgree : EqOn Bp (fun r => d.B (T / 2 + r)) (Icc 0 (T / 2)))
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    {v : Ω → C(Torus2, Conn)}
    (hWin : ∀ᵐ x ∂P, ∃ U Z Uhalf,
      ModWindowData S ϰ T (T / 2) χ ρ d (W x) U Z Uhalf (v x)) :
    let f := fun sample => ∫ x, ‖covariantCurl S (d.B T) (v sample) x‖ ^ 2
    Integrable f P ∧ (∫ sample, f sample ∂P) =
      ∫ x : Torus2, ∫ ζ in Prod.fst ⁻¹' Ioo (0 : ℝ) (T / 2), ∑ i,
        ‖covariantCurl S (d.B T)
          (fun y => d.q ζ.1 ζ.2 T y (stdOrthonormalBasis ℝ Conn i)) x‖ ^ 2 := by
  classical
  intro f
  let m := T / 2
  have hm : 0 < m := half_pos hT.1
  have hmT : m < T := half_lt_self hT.1
  have hmt : m ∈ Ioc (0 : ℝ) (1 / 128) := ⟨hm, hmT.le.trans hT.2⟩
  have hmm : m + m = T := by dsimp only [m]; ring
  have hLag : T - m = m := by linarith only [hmm]
  have hEnd : Bp m = d.B T :=
    (show Bp m = d.B (m + m) from hAgree ⟨hm.le, le_rfl⟩).trans (congrArg d.B hmm)
  let Bext (r : ℝ) := Bp (-m + r)
  have hBext : IsYMFlowOn S (Icc m (0 + 2)) Bext :=
    (hBp.1.comp_const_add (-m)).mono fun r (hr : r ∈ Icc m (0 + 2)) => by
      change 0 ≤ -m + r
      linarith only [hr.1]
  have hext : (fun r => Bext (m + r)) = Bp := by
    funext r
    simp only [Bext, ← add_assoc, neg_add_cancel, zero_add]
  obtain ⟨qp, hqp, Kp, hKp⟩ := exists_jumpKernel_data S
    (show m < 0 + 2 by linarith only [hmt.2]) hBext
  have hT₂ : T ≤ 0 + 2 := by linarith only [hT.2]
  have hm₂ : T - m ≤ 0 + 2 - m := sub_le_sub_right hT₂ m
  have hqd : IsCovHeatKernelCurv S S.bracket T d.B d.q := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _, _⟩ := hd
    simpa only [Real.coe_toNNReal _ hT.1.le] using h
  have hInit : IsInitialClassFlow S (kappaOf ϰ) T d.A₀ d.B := by
    obtain ⟨_, _, _, _, _, _, _, _, h, _⟩ := hd
    simpa only [Real.coe_toNNReal _ hT.1.le] using h
  have hFlow := hInit.1.2.1
  have hqp' : IsCovHeatKernelCurv S S.bracket (T - m) Bp qp := by
    rw [← hext]
    exact IsCovHeatKernelCurv.mono_horizon S S.bracket hm₂ hqp
  have hQEq := nearYM_noJump_kernel_internal S hm hmT hFlow
    (by simpa only [hLag] using hAgree) hqd hqp' (hKp T ⟨hmT, hT₂⟩)
  have hCarrier (U₀ : TestDual Conn) (u : ℝ → Torus2 → Conn)
      (hu : IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) m
        (fun r => d.B (m + r)) U₀ u) :
      IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) m Bp U₀ u := by
    refine ⟨⟨hu.1.1, fun r hr x => ?_⟩, hu.2⟩
    have hri := interior_subset hr
    change HasDerivAt (fun s => u s x) (covLapCurv S S.bracket (Bp r) (u r) x) r
    rw [hAgree ⟨hri.1.le, hri.2⟩]
    exact hu.1.2 r hr x
  let good (sample : Ω) (p : TestDual Conn × (ℝ → Torus2 → Conn)) :=
    (∃ U Z, IsLinearLimit ϰ m χ ρ d.q d.p (W sample) U Z ∧ p.1 = U m) ∧
    IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) m Bp p.1 p.2 ∧ p.2 m = ⇑(v sample)
  have hGood : ∀ᵐ sample ∂P, ∃ p, good sample p := by
    filter_upwards [hWin] with sample ⟨U, Z, Uhalf, hw⟩
    obtain ⟨_, u, hu, huEnd⟩ := hw.2.2 hm
    rw [hLag] at hu huEnd
    exact ⟨(U m, u), ⟨U, Z, isLinearLimit_restrict_internal S hm hmT.le hT.2 hχ d.q d.p hw.1,
      rfl⟩, hCarrier _ _ hu, huEnd⟩
  let p (sample : Ω) := if h : ∃ p, good sample p then h.choose else (0, 0)
  have hp : ∀ᵐ sample ∂P, good sample (p sample) := by
    filter_upwards [hGood] with sample hsample
    simpa only [p, dite_eq_left hsample] using hsample.choose_spec
  let U (sample : Ω) := (p sample).1
  let u (sample : Ω) := (p sample).2
  have hU : ∀ᵐ sample ∂P, ∃ F H,
      IsLinearLimit ϰ (m - 0) χ ρ (fun r y s x => d.q (0 + r) y (0 + s) x)
        (fun r y s x => d.p (0 + r) y (0 + s) x) (fun r => W sample (0 + r) - W sample 0) F H ∧
      U sample = F (m - 0) ∧ IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) m
        (fun r => Bext (m + r)) (U sample) (u sample) := by
    filter_upwards [hp] with sample ⟨⟨F, H, hF, hEq⟩, hProp, _⟩
    exact ⟨F, H, by simpa only [sub_zero, zero_add, hW.zero sample] using hF,
      by simpa only [sub_zero] using hEq, by simpa only [hext] using hProp⟩
  have hVal := roughJump_glued_value_window_internal S hW hκ hκ₁ hmt hmt
    (by norm_num : (0 : ℝ) ≤ 0) hm hHalf hBext hqp hKp hχ hρ U u hU
  have hSmooth : ∀ᵐ sample ∂P, ContDiff ℝ 2 (u sample m ∘ torusProj) := by
    filter_upwards [hp] with sample hsample
    exact (contDiff_torusLift_slice hsample.2.1.1.1 ⟨hm, le_rfl⟩).of_le (by simp)
  obtain ⟨_, hInt, _⟩ := hInit.exists_integral_curvatureSup_le hκ₁
  have hInt' : IntervalIntegrable (fun r => ⨆ y : Torus2, ‖curvature S (d.B r) y 0 1‖)
      volume 0 m := by
    apply hInt.mono_set
    rw [uIcc_of_le hm.le, uIcc_of_le hT.1.le]
    exact Icc_subset_Icc_right hmT.le
  have hq : IsCovHeatKernelCurv S S.bracket (m - 0) (fun r => d.B (0 + r)) d.q := by
    simpa only [sub_zero, zero_add] using IsCovHeatKernelCurv.mono_horizon S S.bracket hmT.le hqd
  let Q s y t x := ∫ w, (Kp t x w).comp (d.q s y m w)
  have hQ (r : ℝ) (_ : r ∈ Ioo 0 m) (y : Torus2) (t : ℝ) (_ : t ∈ Ioc m (0 + 2))
      (x : Torus2) : Q r y t x = ∫ w, (Kp t x w).comp (d.q (r - 0) y (m - 0) w) := by
    simp only [Q, sub_zero]
  obtain ⟨K, G, hK, hG, hLim, hId⟩ := roughJump_glued_curlDiv_window_internal S hW.noiseConn
    (by norm_num : (0 : ℝ) ≤ 0) hm hmt.2 hmt (hFlow.mono (Ioc_subset_Ioc_right hmT.le))
    hBext hInt' hq hqp hKp hQ hSmooth hVal
  obtain ⟨hIntegrable, _, hMoment⟩ := hW.noiseConn.integral_integral_sq_norm_curlDiv_jumpField_eq
    S (by norm_num : (0 : ℝ) ≤ 0) hm (hFlow.mono (Ioc_subset_Ioc_right hmT.le))
    hInt' hBext hq hqp hKp hQ (by linarith only [hm] : m < m + m)
    (hmm.symm ▸ hT₂) hK hG.aestronglyMeasurable hLim (stdOrthonormalBasis ℝ Conn)
  have hBend : Bext (m + m) = d.B T := (congrFun hext m).trans hEnd
  have hf : (fun sample => ∫ x, ‖G (x, sample) 0‖ ^ 2) =ᵐ[P] f := by
    filter_upwards [hId, hp] with sample hsample hsample'
    apply integral_congr_ae
    filter_upwards [hsample] with x hx
    rw [hx.1, hBend, show u sample m = ⇑(v sample) from hsample'.2.2]
  refine ⟨(hIntegrable 0).congr hf, ?_⟩
  rw [← integral_congr_ae hf, hMoment, hBend, hmm]
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  apply setIntegral_congr_fun (measurableSet_Ioo.preimage measurable_fst)
  intro ζ hζ
  have heq : d.q ζ.1 ζ.2 T = Q ζ.1 ζ.2 T := funext (hQEq ζ.1 hζ ζ.2)
  simp only [heq]


private theorem integral_positivePart {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {f : Ω → ℝ} (hf : Integrable f P) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂P) = ENNReal.ofReal (∫ x, max (f x) 0 ∂P) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf.pos_part (ae_of_all _ fun _ => le_max_right _ _)]
  congr 1
  funext x
  simp

private theorem nearYM_signedParts_integral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {f : Ω → ℝ} (hf : Integrable f P) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂P) < ⊤ ∧ (∫⁻ x, ENNReal.ofReal (-f x) ∂P) < ⊤ ∧
    (∫⁻ x, ENNReal.ofReal (f x) ∂P).toReal - (∫⁻ x, ENNReal.ofReal (-f x) ∂P).toReal =
      ∫ x, f x ∂P := by
  have hn := integral_positivePart P hf.neg
  simp only [Pi.neg_apply] at hn
  rw [integral_positivePart P hf, hn]
  refine ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top, ?_⟩
  have hp₀ : 0 ≤ ∫ x, max (f x) 0 ∂P := integral_nonneg fun _ => le_max_right _ _
  have hn₀ : 0 ≤ ∫ x, max (-f x) 0 ∂P := integral_nonneg fun _ => le_max_right _ _
  rw [ENNReal.toReal_ofReal hp₀, ENNReal.toReal_ofReal hn₀]
  have hDiff : (∫ x, max (f x) 0 - max (-f x) 0 ∂P) =
      (∫ x, max (f x) 0 ∂P) - ∫ x, max (-f x) 0 ∂P := integral_sub hf.pos_part hf.neg_part
  rw [← hDiff]
  apply integral_congr_ae
  exact ae_of_all _ fun x => max_zero_sub_max_neg_zero_eq_self (f x)

private theorem nearYM_condExp_eq_positiveParts {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : MeasurableSpace Ω} {f : Ω → ℝ} (hf : Integrable f P) :
    condExp G P f =ᵐ[P] fun x =>
      (condLExp G P (fun y => ENNReal.ofReal (f y)) x).toReal -
        (condLExp G P (fun y => ENNReal.ofReal (-f y)) x).toReal := by
  let pos x := max (f x) 0
  let neg x := max (-f x) 0
  have hpInt : Integrable pos P := hf.pos_part
  have hnInt : Integrable neg P := hf.neg_part
  have hf₀ : pos - neg = f := funext fun x => max_zero_sub_max_neg_zero_eq_self (f x)
  have hPos := condLExp_ofReal G hpInt (ae_of_all P fun x => le_max_right (f x) 0)
  have hNeg := condLExp_ofReal G hnInt (ae_of_all P fun x => le_max_right (-f x) 0)
  have hPos₀ : 0 ≤ᵐ[P] condExp G P pos := condExp_nonneg (ae_of_all P fun _ => le_max_right _ _)
  have hNeg₀ : 0 ≤ᵐ[P] condExp G P neg := condExp_nonneg (ae_of_all P fun _ => le_max_right _ _)
  have hSplit := condExp_sub hpInt hnInt G
  rw [hf₀] at hSplit
  have hp : (fun y => ENNReal.ofReal (f y)) = fun y => ENNReal.ofReal (pos y) := by
    funext y
    simp [pos]
  have hn : (fun y => ENNReal.ofReal (-f y)) = fun y => ENNReal.ofReal (neg y) := by
    funext y
    simp [neg]
  rw [hp, hn]
  filter_upwards [hSplit, hPos, hNeg, hPos₀, hNeg₀] with x hs hp hn hp₀ hn₀
  rw [hs, hp, hn, Pi.sub_apply, ENNReal.toReal_ofReal hp₀, ENNReal.toReal_ofReal hn₀]

/-- Internal (#98; TeX L14775–14819). Integrable signed means on the fixed
incoming sections give the signed conditional bound along the actual run. -/
theorem nearYM_partialHistory_signedMean_internal {S : YMHSetting n 𝔤 V}
    {ϰ a ε δ γ₀ : ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}
    {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {χ ρ : ℝ → ℝ}
    {b₀ : RestartState S ϰ a ε δ γ₀} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}
    (hW : IsCylindricalWiener 𝓕 P W) (hRun : RunData D k χ ρ P 𝓕 W b₀ R)
    (m : ℕ) {X : Type*} [MeasurableSpace X] {θ : Ω → X}
    (hθ : Measurable[R.G m] θ) {K : X × TestedWienerPath Noise → ℝ} (hK : Measurable K)
    {Y B : Ω → ℝ}
    (hY : Y =ᵐ[P] fun x => K (θ x, testedWienerPath (shiftNoise W (R.t m)) x))
    (hSections : ∀ᵐ x ∂P, let f := fun y => K (θ x, testedWienerPath W y)
      Integrable f P ∧ (∫ y, f y ∂P) ≤ B x) :
    SignedConditionalBound P (R.G m) Y B := by
  have hm : R.G m ≤ mΩ := R.G.le m
  let : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  have hpos := forecast_condLExp_eq_incoming_integral_internal hW hRun m hθ
    (ENNReal.measurable_ofReal.comp hK)
  have hneg := forecast_condLExp_eq_incoming_integral_internal hW hRun m hθ
    (ENNReal.measurable_ofReal.comp hK.neg)
  have hpos' := (condLExp_congr_ae (mΩ := R.G m) (hY.fun_comp ENNReal.ofReal)).trans hpos
  have hneg' := (condLExp_congr_ae (mΩ := R.G m)
    (hY.fun_comp fun r => ENNReal.ofReal (-r))).trans hneg
  have hBound : ∀ᵐ x ∂P, condLExp (R.G m) P (fun y => ENNReal.ofReal (Y y)) x < ⊤ ∧
      condLExp (R.G m) P (fun y => ENNReal.ofReal (-Y y)) x < ⊤ ∧
      (condLExp (R.G m) P (fun y => ENNReal.ofReal (Y y)) x).toReal -
        (condLExp (R.G m) P (fun y => ENNReal.ofReal (-Y y)) x).toReal ≤ B x := by
    filter_upwards [hSections, hpos', hneg'] with x hx hp hn
    let g y := K (θ x, y)
    have hg : Measurable g := hK.comp (measurable_const.prodMk measurable_id)
    change condLExp (R.G m) P (fun y => ENNReal.ofReal (Y y)) x =
      ∫⁻ y, ENNReal.ofReal (g y) ∂(P.map (testedWienerPath W)) at hp
    change condLExp (R.G m) P (fun y => ENNReal.ofReal (-Y y)) x =
      ∫⁻ y, ENNReal.ofReal (-g y) ∂(P.map (testedWienerPath W)) at hn
    have hpMap := lintegral_map (μ := P) (ENNReal.measurable_ofReal.comp hg)
      hW.measurable_testedWienerPath
    have hnMap := lintegral_map (μ := P) (ENNReal.measurable_ofReal.comp hg.neg)
      hW.measurable_testedWienerPath
    simp only [Function.comp_apply, Pi.neg_apply] at hpMap hnMap
    rw [hp, hn, hpMap, hnMap]
    obtain ⟨hPos, hNeg, hMean⟩ := nearYM_signedParts_integral P hx.1
    exact ⟨hPos, hNeg, hMean.le.trans hx.2⟩
  refine ⟨⟨hm, inferInstance⟩, hBound, fun hInt => ?_⟩
  filter_upwards [hBound, nearYM_condExp_eq_positiveParts (G := R.G m) hInt] with x hx he
  exact he.le.trans hx.2.2

private theorem nearYM_norm_bracket_components (S : YMHSetting n 𝔤 V) (u w : Conn) :
    ‖S.bracket (u 0) (w 1)‖ ≤ ‖S.bracket.toContinuousBilinearMap‖ * (‖u‖ * ‖w‖) := by
  refine (S.bracket.toContinuousBilinearMap.le_opNorm₂ _ _).trans ?_
  rw [mul_assoc]
  gcongr <;> exact PiLp.norm_apply_le _ _

private theorem nearYM_integrable_bracketPair (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Torus2 → 𝔤} (hF : Continuous F) {u : Torus2 × Ω → Conn}
    (hu : MemLp u 2 ((volume : Measure Torus2).prod P)) :
    Integrable (fun z : Torus2 × Ω => inner ℝ (F z.1) (S.bracket (u z 0) (u z 1)))
      ((volume : Measure Torus2).prod P) := by
  borelize 𝔤 Conn
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  let μ := (volume : Measure Torus2).prod P
  have hU (i : Fin 2) : AEStronglyMeasurable (fun p => u p i) μ :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).continuous.comp_aestronglyMeasurable
      hu.aestronglyMeasurable
  have hb : AEStronglyMeasurable (fun p => S.bracket (u p 0) (u p 1)) μ :=
    S.bracket.toContinuousBilinearMap.continuous₂.comp_aestronglyMeasurable ((hU 0).prodMk (hU 1))
  have hFm : AEStronglyMeasurable (fun p : Torus2 × Ω => F p.1) μ :=
    (hF.measurable.comp measurable_fst).aestronglyMeasurable
  apply (hu.norm.integrable_sq.const_mul (M * ‖S.bracket.toContinuousBilinearMap‖)).mono'
    (hFm.inner hb)
  filter_upwards with p
  calc
    _ ≤ ‖F p.1‖ * ‖S.bracket (u p 0) (u p 1)‖ := norm_inner_le_norm _ _
    _ ≤ M * (‖S.bracket.toContinuousBilinearMap‖ * (‖u p‖ * ‖u p‖)) :=
      mul_le_mul (hM _ (mem_univ _)) (nearYM_norm_bracket_components S (u p) (u p))
        (norm_nonneg _) ((norm_nonneg (F p.1)).trans (hM _ (mem_univ _)))
    _ = _ := by ring

/-- Internal (#98; TeX L14800–14831). The same-noise comparison and terminal
curvature replacement preserve the smooth signed bracket mean up to an inverse-step error. -/
theorem nearYM_signedBracket_of_coupledScales_internal (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U Z : Torus2 × Ω → Conn}
    {F G : Torus2 → 𝔤} (hF : Continuous F) (hG : Continuous G)
    (hU : MemLp U 2 ((volume : Measure Torus2).prod P))
    (hZ : MemLp Z 2 ((volume : Measure Torus2).prod P))
    {T α e M E N D : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1)
    (hM : 0 ≤ M) (hE : 0 ≤ E) (hN : 0 ≤ N) (hD : 0 ≤ D)
    (h₁ : 2 * α ≤ 1 / 8) (h₂ : e + 2 * α ≤ 1)
    (hSup : ∀ x, ‖G x‖ ≤ M * T ^ (-1 - α))
    (hCurv : ∀ x, ‖F x - G x‖ ≤ E * T ^ (-e))
    (hUm : (∫ p, ‖U p‖ ^ 2 ∂((volume : Measure Torus2).prod P)) ≤ N * T ^ (-2 * α))
    (hZm : (∫ p, ‖Z p‖ ^ 2 ∂((volume : Measure Torus2).prod P)) ≤ N * T ^ (-2 * α))
    (hDiff : (∫ p, ‖U p - Z p‖ ^ 2 ∂((volume : Measure Torus2).prod P)) ≤ D * T ^ (1 / 4 : ℝ)) :
    let cost (F : Torus2 → 𝔤) (U : Torus2 × Ω → Conn) (sample : Ω) :=
      ∫ x, inner ℝ (F x) (S.bracket (U (x, sample) 0) (U (x, sample) 1))
    Integrable (cost F U) P ∧ (∫ x, cost F U x ∂P) ≤ (∫ x, cost G Z x ∂P) +
      ‖S.bracket.toContinuousBilinearMap‖ *
        (E * N + 2 * M * (Real.sqrt D * Real.sqrt N)) * T⁻¹ := by
  intro cost
  let μ := (volume : Measure Torus2).prod P
  let β := ‖S.bracket.toContinuousBilinearMap‖
  let Q (F : Torus2 → 𝔤) (U : Torus2 × Ω → Conn) (p : Torus2 × Ω) :=
    inner ℝ (F p.1) (S.bracket (U p 0) (U p 1))
  let L := β * (E * T ^ (-e))
  let K := β * (M * T ^ (-1 - α))
  have hT₀ := hT.1.le
  have hL : 0 ≤ L := by dsimp [L, β]; positivity
  have hK : 0 ≤ K := by dsimp [K, β]; positivity
  have hQ : Integrable (Q F U) μ := nearYM_integrable_bracketPair S hF hU
  have hR : Integrable (Q G Z) μ := nearYM_integrable_bracketPair S hG hZ
  have hV := (hU.sub hZ).norm
  have hVU : Integrable (fun p => ‖U p - Z p‖ * ‖U p‖) μ := hV.integrable_mul hU.norm
  have hVZ : Integrable (fun p => ‖U p - Z p‖ * ‖Z p‖) μ := hV.integrable_mul hZ.norm
  have hU₂ := hU.norm.integrable_sq
  have hBound (B : 𝔤) (u w : Conn) {a : ℝ} (ha : ‖B‖ ≤ a) :
      inner ℝ B (S.bracket (u 0) (w 1)) ≤ β * a * (‖u‖ * ‖w‖) := by
    calc
      _ ≤ ‖B‖ * ‖S.bracket (u 0) (w 1)‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ ≤ a * (β * (‖u‖ * ‖w‖)) :=
        mul_le_mul ha (nearYM_norm_bracket_components S u w) (norm_nonneg _)
          ((norm_nonneg B).trans ha)
      _ = _ := by ring
  have hDom (p : Torus2 × Ω) : Q F U p ≤ Q G Z p + L * ‖U p‖ ^ 2 +
      K * (‖U p - Z p‖ * ‖U p‖) + K * (‖U p - Z p‖ * ‖Z p‖) := by
    have he : Q F U p - Q G Z p =
        inner ℝ (F p.1 - G p.1) (S.bracket (U p 0) (U p 1)) +
        inner ℝ (G p.1) (S.bracket ((U p - Z p) 0) (U p 1)) +
        inner ℝ (G p.1) (S.bracket (Z p 0) ((U p - Z p) 1)) := by
      simp only [Q, PiLp.sub_apply, inner_sub_left, inner_sub_right, map_sub, LinearMap.sub_apply]
      ring
    have hp := hBound (F p.1 - G p.1) (U p) (U p) (hCurv p.1)
    have hu := hBound (G p.1) (U p - Z p) (U p) (hSup p.1)
    have hz := hBound (G p.1) (Z p) (U p - Z p) (hSup p.1)
    rw [mul_comm ‖Z p‖] at hz
    dsimp only [L, K]
    rw [pow_two]
    linarith only [he, hp, hu, hz]
  have hFirst : Integrable (fun p => Q G Z p + L * ‖U p‖ ^ 2) μ := hR.add (hU₂.const_mul L)
  have hNext : Integrable (fun p => Q G Z p + L * ‖U p‖ ^ 2 + K * (‖U p - Z p‖ * ‖U p‖)) μ :=
    hFirst.add (hVU.const_mul K)
  have hDomInt := hNext.add (hVZ.const_mul K)
  have hInt : (∫ p, Q F U p ∂μ) ≤ ∫ p, Q G Z p + L * ‖U p‖ ^ 2 +
      K * (‖U p - Z p‖ * ‖U p‖) + K * (‖U p - Z p‖ * ‖Z p‖) ∂μ :=
    integral_mono hQ hDomInt hDom
  rw [integral_add hNext (hVZ.const_mul K),
    integral_add hFirst (hVU.const_mul K), integral_add hR (hU₂.const_mul L),
    integral_const_mul, integral_const_mul, integral_const_mul] at hInt
  have hCross {Y : Torus2 × Ω → Conn} (hY : MemLp Y 2 μ)
        (hYm : (∫ p, ‖Y p‖ ^ 2 ∂μ) ≤ N * T ^ (-2 * α)) :
        (∫ p, ‖U p - Z p‖ * ‖Y p‖ ∂μ) ≤ (Real.sqrt D * Real.sqrt N) * T ^ (1 / 8 - α) := by
      have hc := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (ae_of_all μ fun p => norm_nonneg (U p - Z p)) (ae_of_all μ fun p => norm_nonneg (Y p))
        (by simpa using hV) (by simpa using hY.norm)
      simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hc
      refine hc.trans ((mul_le_mul (Real.sqrt_le_sqrt hDiff) (Real.sqrt_le_sqrt hYm)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
      rw [Real.sqrt_mul hD, Real.sqrt_mul hN, Real.sqrt_eq_rpow (T ^ _),
        Real.sqrt_eq_rpow (T ^ _), ← Real.rpow_mul hT.1.le, ← Real.rpow_mul hT.1.le,
        show (1 / 4 : ℝ) * (1 / 2) = 1 / 8 by norm_num,
        show -2 * α * (1 / 2) = -α by ring, sub_eq_add_neg, Real.rpow_add hT.1]
      ring
  have hCurv' : L * (∫ p, ‖U p‖ ^ 2 ∂μ) ≤ β * (E * N) * T⁻¹ := by
      refine (mul_le_mul_of_nonneg_left hUm hL).trans ?_
      rw [show L * (N * T ^ (-2 * α)) = β * (E * N) * (T ^ (-e) * T ^ (-2 * α)) by dsimp [L]; ring,
        ← Real.rpow_add hT.1, ← Real.rpow_neg_one]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hT.1 hT.2 (by linarith))
        (by dsimp [β]; positivity)
  have hMixed {Y : Torus2 × Ω → Conn} (hY : MemLp Y 2 μ)
        (hYm : (∫ p, ‖Y p‖ ^ 2 ∂μ) ≤ N * T ^ (-2 * α)) :
        K * (∫ p, ‖U p - Z p‖ * ‖Y p‖ ∂μ) ≤ β * (M * (Real.sqrt D * Real.sqrt N)) * T⁻¹ := by
      refine (mul_le_mul_of_nonneg_left (hCross hY hYm) hK).trans ?_
      rw [show K * ((Real.sqrt D * Real.sqrt N) * T ^ (1 / 8 - α)) =
        β * (M * (Real.sqrt D * Real.sqrt N)) * (T ^ (-1 - α) * T ^ (1 / 8 - α)) by dsimp [K]; ring,
        ← Real.rpow_add hT.1, ← Real.rpow_neg_one]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hT.1 hT.2 (by linarith))
        (by dsimp [β]; positivity)
  refine ⟨hQ.integral_prod_right, ?_⟩
  change (∫ x, ∫ y, Q F U (y, x) ∂volume ∂P) ≤ (∫ x, ∫ y, Q G Z (y, x) ∂volume ∂P) + _
  rw [← integral_prod_symm _ hQ, ← integral_prod_symm _ hR]
  change _ ≤ _ + β * (E * N + 2 * M * (Real.sqrt D * Real.sqrt N)) * T⁻¹
  linarith only [hInt, hCurv', hMixed hU hUm, hMixed hZ hZm]

private theorem nearYM_measurable_transferCost (S : YMHSetting n 𝔤 V)
    {X : Type*} [MeasurableSpace X] {A v : X → Torus2 → Conn}
    (hA : Measurable[_, borel Conn] (Function.uncurry A))
    (hv : Measurable[_, borel Conn] (Function.uncurry v)) :
    ∃ K : X → ℝ, Measurable K ∧ ∀ x,
      ContDiff ℝ 1 (A x ∘ torusProj) → ContDiff ℝ 1 (v x ∘ torusProj) →
      K x = transferAddedTerms S (A x) (v x) := by
  borelize 𝔤 Conn
  let : CompleteSpace 𝔤 := FiniteDimensional.complete ℝ 𝔤
  let A' := CertificateSize.Field.deterministic (Y := Unit) (fun x (_ : ℝ) => A x)
    (hA.comp (measurable_fst.prodMk measurable_snd.snd))
  let v' := CertificateSize.Field.deterministic (Y := Unit) (fun x (_ : ℝ) => v x)
    (hv.comp (measurable_fst.prodMk measurable_snd.snd))
  let pr (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  let cA i := A'.mapContinuous (pr i) (pr i).continuous
  let cv i := v'.mapContinuous (pr i) (pr i).continuous
  let ix (x : X) : X × TestedWienerPath Unit := (x, fun _ => 0)
  let atZero (p : X × Torus2) := (ix p.1, (0 : ℝ), p.2)
  have hAt : Measurable atZero :=
    (measurable_fst.prodMk measurable_const).prodMk (measurable_const.prodMk measurable_snd)
  let Db (i j : Fin 2) (p : X × Torus2) := ((cA j).partial i).value (ix p.1) 0 p.2
  let Dv (i j : Fin 2) (p : X × Torus2) :=
    (CertificateSize.Field.covariant S.bracket A' i (cv j)).value (ix p.1) 0 p.2
  have hDb (i j : Fin 2) : Measurable (Db i j) := ((cA j).partial i).measured.comp hAt
  have hDv (i j : Fin 2) : Measurable (Dv i j) :=
    (CertificateSize.Field.covariant S.bracket A' i (cv j)).measured.comp hAt
  let bracket (B : X → Torus2 → Conn) (p : X × Torus2) := S.bracket (B p.1 p.2 0) (B p.1 p.2 1)
  have hBr {B : X → Torus2 → Conn}
      (hB : Measurable (Function.uncurry B)) : Measurable (bracket B) :=
    ((S.bracket.toContinuousBilinearMap.continuous.comp (pr 0).continuous).clm_apply
      (pr 1).continuous).measurable.comp hB
  let F (p : X × Torus2) := Db 0 1 p - Db 1 0 p + bracket A p
  let J (p : X × Torus2) := Dv 0 1 p - Dv 1 0 p
  have hF : Measurable F := ((hDb 0 1).sub (hDb 1 0)).add (hBr hA)
  have hJ : Measurable J := (hDv 0 1).sub (hDv 1 0)
  let K (x : X) := 2 * (∫ y, inner ℝ (F (x, y)) (bracket v (x, y))) +
    2 * (∫ y, inner ℝ (F (x, y)) (J (x, y))) + (∫ y, ‖J (x, y)‖ ^ 2)
  have hI {f : X × Torus2 → ℝ} (hf : Measurable f) : Measurable (fun x => ∫ y, f (x, y)) :=
    (hf.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  refine ⟨K, (((hI (hF.inner (hBr hv))).const_mul 2).add
    ((hI (hF.inner hJ)).const_mul 2)).add (hI (hJ.norm.pow_const 2)), ?_⟩
  intro x hAs hvs
  have hd {f : Torus2 → Conn} (hf : ContDiff ℝ 1 (f ∘ torusProj)) (i j : Fin 2) (y : Torus2) :=
    CertificateSize.differentiableAt_torusLine (f := fun z => f z j) ((pr j).contDiff.comp hf) i y
  have hDbEq (i j : Fin 2) (y : Torus2) :
      Db i j (x, y) = torusPartial i (fun z => A x z j) y :=
    (cA j).partial_eq rfl i y (hd hAs i j y)
  have hDvEq (i j : Fin 2) (y : Torus2) :
      Dv i j (x, y) = covD S.bracket (A x) i (fun z => v x z j) y :=
    CertificateSize.Field.covariant_eq S.bracket A' (cv j) rfl rfl i y (hd hvs i j y)
  have hFEq (y : Torus2) : F (x, y) = curvature S (A x) y 0 1 := by
    simp only [F, hDbEq, curvature, bracket]
  have hJEq (y : Torus2) : J (x, y) = covariantCurl S (A x) (v x) y := by
    simp only [J, hDvEq, covariantCurl]
  simp only [K, hFEq, hJEq, bracket, transferAddedTerms]

/-- Internal (#98; TeX L14775–14854). The fixed-window second-group estimate
on active strict subcap transfers to the run's uncompleted second-group mean. -/
theorem nearYM_unmaskedMean_of_fixedWindow_internal {S : YMHSetting n 𝔤 V}
    {ϰ a ε δ γ₀ C₀ Krough : ℝ} {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}
    {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {χ ρ : ℝ → ℝ}
    {b₀ : RestartState S ϰ a ε δ γ₀} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}
    (hW : IsCylindricalWiener 𝓕 P W) (hRun : RunData D k χ ρ P 𝓕 W b₀ R)
    {E : Set (Input S ϰ a ε δ γ₀)} (hOrd : OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E)
    (hε : 0 < ε) {b η C : ℝ}
    (hFixed : ∀ (z : RestartState S ϰ a ε δ γ₀),
      let T : ℝ := stateCap S ϰ a ε δ γ₀ z
      let d := D.base.plan z
      plannedHalf D k z ≠ 0 → T < (z.val.2 : ℝ)⁻¹ →
      ∀ (v : Ω → C(Torus2, Conn)), Measurable[mΩ, borel C(Torus2, Conn)] v →
      (∀ᵐ x ∂P, ∃ U Z U₁, ModWindowData S ϰ T (T / 2) χ ρ d (W x) U Z U₁ (v x)) →
      let f x := transferAddedTerms S (d.B T + d.C T) (v x)
      Integrable f P ∧ (∫ x, f x ∂P) ≤ -b * |Real.log T| ^ (1 + η) / T + C)
    {v : (RestartState S ϰ a ε δ γ₀ × ℝ≥0) × TestedWienerPath Noise → C(Torus2, Conn)}
    (hv : Measurable[_, borel C(Torus2, Conn)] v)
    (hSections : ∀ (z : RestartState S ϰ a ε δ γ₀) (s : ℝ≥0),
      let T := stateCap S ϰ a ε δ γ₀ z
      ∀ᵐ x ∂P, ∃ U Z U₁, ModWindowData S ϰ T (min s (T / 2) : ℝ≥0) χ ρ (D.base.plan z)
        (W x) U Z U₁ (v ((z, s), testedWienerPath W x)))
    (hDiag : ∀ m : ℕ, (fun x => D.transfer (R.runInput W m x)) =ᵐ[P]
      fun x => v ((R.state m x, plannedHalf D k (R.state m x)),
        testedWienerPath (shiftNoise W (R.t m)) x)) :
    ∀ m : ℕ,
      let A := R.active D k (m + 1) ∩ {x | R.T (m + 1) x < (R.L m x)⁻¹}
      SignedConditionalBound P (R.G m) (A.indicator (R.second D k W (m + 1)))
        (A.indicator (fun x => -b * |Real.log (R.T (m + 1) x)| ^ (1 + η) / R.T (m + 1) x + C)) := by
  classical
  borelize Conn C(Torus2, Conn)
  let B := RestartState S ϰ a ε δ γ₀
  let T := stateCap S ϰ a ε δ γ₀
  let X := (B × ℝ≥0) × TestedWienerPath Noise
  let A (z : B) := (D.base.plan z).B (T z) + (D.base.plan z).C (T z)
  have hPrep (z : B) : IsPrepared S ϰ (T z) z.val.1 (D.base.plan z) := (hOrd.2.2.2.1 z).1.1
  have hT : Measurable T := ordinaryRestart_measurableCap_internal hOrd.1 hPrep
  have hPos (z : B) : 0 < (T z : ℝ) := (ordinaryRestart_preparedCap_range_internal
    (show ε ∈ Ioc 0 ε from ⟨hε, le_rfl⟩) z (hPrep z)).1
  have hAS (z : B) : ContDiff ℝ 1 (A z ∘ torusProj) := by
    obtain ⟨_, _, _, _, _, _, _, _, hFlow, _, _, _, hSol, _⟩ := hPrep z
    have ht : (T z : ℝ) ∈ Ioc 0 (T z : ℝ) := ⟨hPos z, le_rfl⟩
    exact ((contDiff_torusLift_slice hFlow.1.2.1.1 ht).add
      (contDiff_torusLift_slice hSol.2.1.1 ht)).of_le (by simp)
  let q (x : X × Torus2) := (x.1.1.1, (T x.1.1.1 : ℝ), x.2)
  have hq : Measurable q := measurable_fst.fst.fst.prodMk
    ((hT.coe_nnreal_real.comp measurable_fst.fst.fst).prodMk measurable_snd)
  have hAM : Measurable (Function.uncurry (fun x : X => A x.1.1)) :=
    ((hOrd.1.2.1 Prepared.B (Or.inr (Or.inl rfl))).comp hq).add
      ((hOrd.1.2.1 Prepared.C (Or.inr (Or.inr rfl))).comp hq)
  have hvM : Measurable (Function.uncurry (fun x : X => ⇑(v x))) :=
    continuous_eval.measurable.comp ((hv.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨K, hK, hKval⟩ := nearYM_measurable_transferCost S hAM hvM
  let : MeasurableSpace V := borel V
  let coords (z : B) := (z.val.2, z.val.1.Aplus, z.val.1.Hplus,
    (fun φ : testFunctions => z.val.1.Aminus φ), (fun φ : testFunctions => z.val.1.Hminus φ))
  have hLevel : Measurable (fun z : B => (z.val.2 : ℝ)) :=
    (measurable_of_countable (fun j : ℕ => (j : ℝ))).comp
      (measurable_fst.comp (show Measurable coords from Measurable.of_comap_le le_rfl))
  let useWindow (x : B × ℝ≥0) := x.2 ≠ 0 ∧ (T x.1 : ℝ) < (x.1.val.2 : ℝ)⁻¹
  have hUse : MeasurableSet {x | useWindow x} :=
    (measurableSet_eq_fun measurable_snd measurable_const).compl.inter
      (measurableSet_lt (hT.coe_nnreal_real.comp measurable_fst) (hLevel.inv.comp measurable_fst))
  let J (x : X) := if useWindow x.1 then K x else 0
  have hJ : Measurable J := Measurable.ite (hUse.preimage measurable_fst) hK measurable_const
  intro m U
  let θ (x : Ω) := (R.state m x, plannedHalf D k (R.state m x))
  have hθ : Measurable[R.G m] θ := ((hRun.2.2.2.1 m).1).prodMk (hRun.2.2.2.1 m).2.2.1
  have hUseEq (x : Ω) : useWindow (θ x) ↔ x ∈ U := Iff.rfl
  apply nearYM_partialHistory_signedMean_internal hW hRun m hθ hJ
  · filter_upwards [hDiag m, hRun.2.2.2.2 m] with x hd hx
    let z := R.state m x
    let s := plannedHalf D k z
    let i : X := (θ x, testedWienerPath (shiftNoise W (R.t m)) x)
    by_cases h : useWindow (θ x)
    · have hs : s ≠ 0 := h.1
      have hHalf : (s : ℝ) = (T z : ℝ) / 2 := (activeHalfDelay_spec_internal hs).1
      have hvs : ContDiff ℝ 1 (⇑(v i) ∘ torusProj) := by
        rw [← hd]
        apply forecast_transfer_smooth_internal hx.2.2.2.2.2.1
        · change 0 < (s : ℝ)
          rw [hHalf]
          exact half_pos (hPos z)
        · change (s : ℝ) < (T z : ℝ)
          rw [hHalf]
          exact half_lt_self (hPos z)
      rw [indicator_of_mem ((hUseEq x).mp h)]
      have hAct : x ∈ R.active D k (m + 1) := hs
      simp only [ModifiedRun.second, ite_eq_left hAct]
      change transferAddedTerms S (A z) (D.transfer (R.runInput W m x)) = J i
      rw [hd]
      exact (hKval i (hAS z) hvs).symm.trans (ite_eq_left h).symm
    · rw [indicator_of_notMem (fun hx' => h ((hUseEq x).mpr hx'))]
      exact (ite_eq_right h).symm
  · apply ae_of_all
    intro x
    let z := R.state m x
    let s := plannedHalf D k z
    by_cases h : useWindow (θ x)
    · have hs : s ≠ 0 := h.1
      have hHalf : (s : ℝ) = (T z : ℝ) / 2 := (activeHalfDelay_spec_internal hs).1
      have hClamp : ((min s (T z / 2) : ℝ≥0) : ℝ) = (T z : ℝ) / 2 := by
        rw [NNReal.coe_min, NNReal.coe_div, NNReal.coe_two, hHalf, min_self]
      let v₀ (y : Ω) := v ((z, s), testedWienerPath W y)
      have hv₀ : Measurable v₀ := hv.comp
        (measurable_const.prodMk hW.measurable_testedWienerPath)
      have hAt : ∀ᵐ y ∂P, ∃ U Z U₁,
          ModWindowData S ϰ (T z) ((T z : ℝ) / 2) χ ρ (D.base.plan z) (W y) U Z U₁ (v₀ y) := by
        have hSection := hSections z s
        change ∀ᵐ y ∂P, ∃ U Z U₁, ModWindowData S ϰ (T z) (min s (T z / 2) : ℝ≥0)
          χ ρ (D.base.plan z) (W y) U Z U₁ (v₀ y) at hSection
        rwa [hClamp] at hSection
      have hEq : (fun y => J (θ x, testedWienerPath W y)) =ᵐ[P] fun y =>
          transferAddedTerms S (A z) (v₀ y) := by
        filter_upwards [hAt] with y ⟨_, _, _, hWin⟩
        change (if useWindow (θ x) then K ((z, s), testedWienerPath W y) else 0) = _
        rw [ite_eq_left h]
        exact hKval _ (hAS z) (forecast_transfer_smooth_internal hWin (half_pos (hPos z))
          (half_lt_self (hPos z)))
      obtain ⟨hf, hb⟩ := hFixed z hs h.2 v₀ hv₀ hAt
      refine ⟨hf.congr hEq.symm, ?_⟩
      rw [integral_congr_ae hEq, indicator_of_mem ((hUseEq x).mp h)]
      exact hb
    · have h0 (y : Ω) : J (θ x, testedWienerPath W y) = 0 := ite_eq_right h
      simp only [h0, indicator_of_notMem (fun hx' => h ((hUseEq x).mpr hx')), integral_zero]
      exact ⟨integrable_zero Ω ℝ P, le_rfl⟩

private theorem nearYM_slabKernel (S : YMHSetting n 𝔤 V)
    {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → Conn} {q : Kern}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) :
    (∀ x, KernelSmoothOnTailsFrom (fun s y => q s y T x) 0 (T / 2).toNNReal) ∧
    (∀ s ∈ Ioc (0 : ℝ) (T / 2), ∀ y, Continuous fun x => q s y T x) := by
  refine ⟨fun x r hr => ?_, fun s hs y => ?_⟩
  · obtain ⟨ξ, hξ⟩ := torusProj_surjective x
    refine ⟨Ioo 0 T, isOpen_Ioo, ?_, ?_⟩
    · intro s hs
      rw [Real.coe_toNNReal _ (half_pos hT).le] at hs
      exact ⟨hr.1.trans_le hs.1, hs.2.trans_lt (half_lt_self hT)⟩
    let f (z : ℝ × (Fin 2 → ℝ)) := (z.1, z.2, T, ξ)
    have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
      contDiff_fst.prodMk (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_const))
    have hMaps : MapsTo f (Ioo 0 T ×ˢ (univ : Set (Fin 2 → ℝ)))
        {z | 0 < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 ≤ T} := fun _ hz => ⟨hz.1.1, hz.1.2, le_rfl⟩
    simpa only [f, hξ, Function.comp_def] using hq.1.comp hf.contDiffOn hMaps
  · exact (Proofs.continuous_fundamentalSol_spatial_pair_lp hq hs.1
      (hs.2.trans_lt (half_lt_self hT)) le_rfl).comp (continuous_const.prodMk continuous_id)

private theorem nearYM_convolution_of_fixedWindow (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ → TestDual Noise}
    (hW : IsCylindricalWiener 𝓕 P W) {ϰ T : ℝ}
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hT : T ∈ Ioc (0 : ℝ) (1 / 128))
    {d : Prepared S} (hI : IsInitialClassFlow S (kappaOf ϰ) T d.A₀ d.B)
    (hq : IsCovHeatKernelCurv S S.bracket T d.B d.q)
    (hp : IsCovHeatKernel (higgsAct S) T d.B d.p)
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    {v : Ω → C(Torus2, Conn)} (hv : Measurable[mΩ, borel C(Torus2, Conn)] v)
    (hWin : ∀ᵐ sample ∂P, ∃ U Z U₁, ModWindowData S ϰ T (T / 2) χ ρ d
      (W sample) U Z U₁ (v sample)) :
    let Y (p : Torus2 × Ω) := v p.2 p.1
    StronglyMeasurable Y ∧ MemLp Y 2 ((volume : Measure Torus2).prod P) ∧
    ∀ x, ∀ᵐ sample ∂P, Tendsto (fun r =>
      noisePathIntegral (noiseConn ∘ W sample) (fun s y => d.q s y T x) r (T / 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (Y (x, sample))) := by
  classical
  intro Y
  borelize Conn C(Torus2, Conn)
  let isWindow (sample : Ω) (U : ℝ → TestDual Conn) :=
    ∃ Z U₁, ModWindowData S ϰ T (T / 2) χ ρ d (W sample) U Z U₁ (v sample)
  let U (sample : Ω) := if h : ∃ U, isWindow sample U then h.choose else 0
  let J (sample : Ω) := U sample (T / 2)
  have hWin' : ∀ᵐ sample ∂P, isWindow sample (U sample) := by
    filter_upwards [hWin] with sample hs
    change (∃ U, isWindow sample U) at hs
    simpa only [U, dite_eq_left hs] using hs.choose_spec
  have hU : ∀ᵐ sample ∂P, ∃ F H, IsLinearLimit ϰ T χ ρ d.q d.p (W sample) F H ∧
      J sample = F (T / 2) := hWin'.mono fun sample ⟨Z, U₁, hw⟩ => ⟨U sample, Z, hw.1, rfl⟩
  obtain ⟨Z, hZ, hZ₂, hPath, hPair⟩ := nearYM_roughMidpoint_pairing_sameNoise_internal
    S hW hκ hκ₁ hT hI hq hp hχ hρ J hU
  have hY : StronglyMeasurable Y :=
    (continuous_eval.measurable.comp
      ((hv.comp measurable_snd).prodMk measurable_fst)).stronglyMeasurable
  have hMid : IsYMFlowOn S (Icc 0 (T / 2)) (fun s => d.B (T / 2 + s)) :=
    (hI.1.2.1.comp_const_add (T / 2)).mono fun s (hs : s ∈ Icc 0 (T / 2)) =>
      show T / 2 + s ∈ Ioc (0 : ℝ) T from ⟨by linarith [hT.1, hs.1], by linarith [hs.2]⟩
  have hAdd : T / 2 + T / 2 = T := by ring
  have hEq (x : Torus2) : ∀ᵐ sample ∂P, Y (x, sample) = Z (x, sample) := by
    filter_upwards [hWin', hPair x] with sample ⟨_, _, hw⟩ hx
    obtain ⟨_, f, hf, he⟩ := hw.2.2 (half_pos hT.1)
    rw [show T - T / 2 = T / 2 by ring] at hf he
    have h := lollipop_propagation_eq_pairKernel hMid hq (half_pos hT.1) hAdd.le hκ
      (hκ₁.le.trans (by norm_num)) hf ⟨half_pos hT.1, le_rfl⟩ x
    rw [hAdd, he] at h
    exact h.trans hx
  have hProd : Y =ᵐ[(volume : Measure Torus2).prod P] Z :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hY.measurable hZ.measurable)).2
      (ae_of_all _ hEq)
  refine ⟨hY, hZ₂.ae_eq hProd.symm, fun x => ?_⟩
  filter_upwards [hEq x, hPath x] with sample h hLim
  rw [h]
  exact hLim

/-- Internal (#98; TeX L14804–14812). A uniform coefficient for the integrated
first-half variance under flat heat-kernel domination. -/
@[expose] noncomputable def nearYM_secondMomentConstant (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : ℝ :=
  1 + (Module.finrank ℝ E : ℝ) * exists_torusHeatKernel_le_div_of_le_one.choose *
    (volume : Measure Torus2).real univ

private theorem nearYM_secondMomentConstant_pos (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : 0 < nearYM_secondMomentConstant E := by
  have hC := exists_torusHeatKernel_le_div_of_le_one.choose_spec.1
  have hC₀ := zero_le_one.trans hC
  unfold nearYM_secondMomentConstant
  positivity

private theorem nearYM_slabSecondMoment :
    ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Conn},
      IsCylindricalWiener 𝓕 P W → ∀ {T A : ℝ}, T ∈ Ioc (0 : ℝ) (1 / 2) → 0 ≤ A →
      let b := (T / 2).toNNReal
      ∀ {K : Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn},
        (∀ x, KernelSmoothOnTailsFrom (K x) 0 b) →
        (∀ s ∈ Ioc (0 : ℝ) (b : ℝ), ∀ y, Continuous fun x => K x s y) →
        (∀ x s, s ∈ Ioc (0 : ℝ) (b : ℝ) → ∀ y, ‖K x s y‖ ≤ A * torusHeatKernel (T - s) (x - y)) →
        ∀ {Y : Torus2 × Ω → Conn}, StronglyMeasurable Y →
          (∀ x, ∀ᵐ sample ∂P, Tendsto (fun r => noisePathIntegral (W sample) (K x) r b)
            (𝓝[>] (0 : ℝ)) (𝓝 (Y (x, sample)))) →
          MemLp Y 2 ((volume : Measure Torus2).prod P) ∧
          (∫ p, ‖Y p‖ ^ 2 ∂((volume : Measure Torus2).prod P)) ≤
            nearYM_secondMomentConstant Conn * A ^ 2 := by
  let C := exists_torusHeatKernel_le_div_of_le_one.choose
  obtain ⟨hC, hHeat⟩ := exists_torusHeatKernel_le_div_of_le_one.choose_spec
  let d : ℝ := Module.finrank ℝ Conn
  let V₀ := (volume : Measure Torus2).real univ
  intro Ω mΩ P hP 𝓕 W hW T A hT hA b K hS hCon hMajor Y hY hLim
  borelize Conn (Conn →L[ℝ] Conn)
  have hbEq : (b : ℝ) = T / 2 := Real.coe_toNNReal _ (half_pos hT.1).le
  have hb : (0 : ℝ) < b := hbEq.symm ▸ half_pos hT.1
  have hLag (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (b : ℝ)) : 0 < T - s ∧ T - s ≤ 1 := by
    rw [hbEq] at hs
    exact ⟨by linarith [hT.1, hs.2], by linarith [hT.2, hs.1]⟩
  have hFlat (x : Torus2) (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (b : ℝ)) :
      torusHeatKernel (T - s) x ≤ C / b :=
    (hHeat (hLag s hs).1 (hLag s hs).2 x).trans (div_le_div_of_nonneg_left
      (zero_le_one.trans hC) hb (by rw [hbEq] at hs ⊢; linarith [hs.2]))
  have hB (x : Torus2) (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (b : ℝ)) (y : Torus2) :
      ‖K x s y‖ ≤ A * (C / b) :=
    (hMajor x s hs y).trans (mul_le_mul_of_nonneg_left (hFlat (x - y) s hs) hA)
  have hMem := hW.memLp_slabField le_rfl hb hS hB hY.aestronglyMeasurable hLim
  refine ⟨hMem, ?_⟩
  have hTrace := (nearYM_slab_quadraticTrace_internal hW hb hS hB hY hLim
    (show Continuous (fun _ : Torus2 => ContinuousLinearMap.id ℝ Conn) from continuous_const)).2
  simp only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq] at hTrace
  rw [integral_prod_symm _ hMem.norm.integrable_sq]
  change (∫ sample, (∫ x : Torus2, ‖Y (x, sample)‖ ^ 2) ∂P) ≤ _
  rw [hTrace]
  let e := stdOrthonormalBasis ℝ Conn
  have hInt (x : Torus2) (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (b : ℝ)) :
      Integrable (fun y => ∑ j, ‖K x s y (e j)‖ ^ 2) := by
    obtain ⟨U, _, hU, hKs⟩ := hS x s hs
    have hCont : Continuous (K x s) := continuous_of_continuous_comp_torusProj
      ((contDiffOn_univ.mp (hKs.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun _ _ => ⟨hU ⟨le_rfl, hs.2⟩, mem_univ _⟩))).continuous)
    have hF : Continuous (fun y => ∑ j, ‖K x s y (e j)‖ ^ 2) :=
      continuous_finsetSum _ fun j _ => (hCont.clm_apply continuous_const).norm.pow 2
    exact hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hBound (x : Torus2) : (∫ z in Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ),
      ∑ j, ‖K x z.1 z.2 (e j)‖ ^ 2) ≤ d * C * A ^ 2 := by
    let f (z : ℝ × Torus2) := ∑ j, ‖K x z.1 z.2 (e j)‖ ^ 2
    let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ)
    have hFin := isFiniteMeasure_restrict_fst_preimage_Ioc (0 : ℝ) (b : ℝ)
    let : IsFiniteMeasure ((volume : Measure (ℝ × Torus2)).restrict D) := hFin
    have hD : MeasurableSet D := measurableSet_Ioc.preimage measurable_fst
    have hJ := measurable_indicator_slabFieldKernel hS hCon
    have hF : Measurable (D.indicator f) := by
      have hMeas : Measurable (fun z : ℝ × Torus2 => D.indicator
          (fun z => K x z.1 z.2) z) := hJ.comp measurable_prodMk_left
      let f' (z : ℝ × Torus2) := ∑ j, ‖D.indicator (fun z => K x z.1 z.2) z (e j)‖ ^ 2
      have heq : D.indicator f = f' := by
        funext z
        by_cases hz : z ∈ D <;> simp [hz, f, f']
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun j _ =>
        ((ContinuousLinearMap.apply ℝ Conn (e j)).continuous.measurable.comp hMeas).norm.pow_const 2
    have hfi : IntegrableOn f D := by
      apply (integrable_const (d * (A * (C / b)) ^ 2)).mono'
      · exact ((aestronglyMeasurable_indicator_iff hD).mp hF.aestronglyMeasurable)
      · filter_upwards [ae_restrict_mem hD] with z hz
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        have hPt (i : Fin (Module.finrank ℝ Conn)) : ‖K x z.1 z.2 (e i)‖ ≤ A * (C / b) := by
          refine ((K x z.1 z.2).le_opNorm (e i)).trans ?_
          rw [e.norm_eq_one i, mul_one]
          exact hB x z.1 hz z.2
        calc
          _ ≤ ∑ _ : Fin (Module.finrank ℝ Conn), (A * (C / b)) ^ 2 :=
            Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hPt i) 2
          _ = _ := by simp [d]
    have hProd : D = Ioc (0 : ℝ) (b : ℝ) ×ˢ (univ : Set Torus2) := by ext z; simp [D]
    have hp' (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (b : ℝ)) :
        (∫ y, f (s, y)) ≤ d * A ^ 2 * (C / b) := by
      let p y := torusHeatKernel (T - s) (x - y)
      have hp : Continuous p := (continuous_torusHeatKernel (hLag s hs).1).comp
        (continuous_const.sub continuous_id)
      calc
        _ ≤ ∫ y, (d * A ^ 2) * p y ^ 2 := by
          apply integral_mono (hInt x s hs)
            (((hp.pow 2).const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _))
          intro y
          calc
            f (s, y) ≤ (∑ _ : Fin (Module.finrank ℝ Conn), (A * p y) ^ 2) := by
              apply Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
              refine ((K x s y).le_opNorm (e i)).trans ?_
              rw [e.norm_eq_one i, mul_one]
              exact hMajor x s hs y
            _ = _ := by simp [d]; ring
        _ ≤ _ := by
          simp only [integral_const_mul, p, Proofs.integral_torusHeatKernel_sub_sq (hLag s hs).1]
          apply mul_le_mul_of_nonneg_left _ (by dsimp only [d]; positivity)
          have hLag₂ : 0 < 2 * (T - s) := by linarith [(hLag s hs).1]
          refine (hHeat hLag₂ (by linarith [hT.2, hs.1]) _).trans ?_
          apply div_le_div_of_nonneg_left (zero_le_one.trans hC) hb
          rw [hbEq] at hs ⊢
          linarith [hs.2, hT.1]
    change (∫ z in D, f z) ≤ _
    rw [Measure.volume_eq_prod ℝ Torus2,
      hProd, setIntegral_prod f (by simpa only [hProd, Measure.volume_eq_prod] using hfi)]
    simp only [Measure.restrict_univ]
    have hFint : IntegrableOn (fun s => ∫ y, f (s, y)) (Ioc (0 : ℝ) (b : ℝ)) := by
      rw [IntegrableOn, hProd, Measure.volume_eq_prod,
        ← Measure.prod_restrict, Measure.restrict_univ] at hfi
      exact hfi.integral_prod_left
    calc
      _ ≤ ∫ _s in Ioc (0 : ℝ) (b : ℝ), d * A ^ 2 * (C / b) :=
        setIntegral_mono_on hFint (integrableOn_const (by simp)) measurableSet_Ioc hp'
      _ = _ := by
        rw [setIntegral_const, measureReal_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hb.le, smul_eq_mul]
        field_simp
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => integral_nonneg fun _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _) (integrable_const _) (ae_of_all _ hBound)).trans ?_
  rw [integral_const, smul_eq_mul]
  dsimp only [nearYM_secondMomentConstant, V₀, d, C]
  ring_nf
  linarith only [sq_nonneg A]

/-- Internal (#98; TeX L14820–14831). The selected deterministic correction
and its curvature increment retain the positive Higgs-scale gain at the endpoint. -/
theorem nearYM_correctedCarrier_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
      ∀ {γ₀ γ₁ a Krough : ℝ}, Proofs.IterationParameterBounds γ₀ γ₁ a ϰ → 0 < Krough →
      ∃ e ∈ Ioc (0 : ℝ) (1 / 128), ∃ M > (0 : ℝ),
      ∀ {T : ℝ} {z : Split 𝔤 V} {d : Prepared S}, T ∈ Ioc 0 e →
      IsPrepared S ϰ T.toNNReal z d → PreparedSlabBounds S C₀ ϰ a γ₀ T z d →
      HasIterationWitness S C₀ ϰ a Krough T z d →
      let g := (γ₀ - 2) / 50 - 2 * a - 2 / rOf ϰ
      (∀ x, ‖d.C T x‖ ≤ M * T ^ (-1 / 2 + g)) ∧
      (∀ x, ‖curvature S (d.B T + d.C T) x 0 1 - curvature S (d.B T) x 0 1‖ ≤
        M * T ^ (-1 + g)) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    Proofs.exists_iterationSystemBounds_of_background_internal S] with C₀ hC₀ hSystem
  filter_upwards [hSystem, deterministicSystemSol_eqOn_of_continuityNorm_lt_top S]
    with ϰ hSystem hUnique
  intro γ₀ γ₁ a Krough hParams hR
  obtain ⟨KB, hKB, hBackground⟩ :=
    Proofs.exists_iterationBackgroundBounds_of_admissible_witness_internal S hC₀ hParams hR
  obtain ⟨e, he, K, hK, hSystem⟩ := hSystem hParams hKB
  let M := 2 * K + ‖S.bracket.toContinuousBilinearMap‖ * K ^ 2
  have hKM : K ≤ M := by
    have h := mul_nonneg (norm_nonneg S.bracket.toContinuousBilinearMap) (sq_nonneg K)
    dsimp only [M]
    linarith
  refine ⟨e, he, M, hK.trans_le hKM, ?_⟩
  intro T z d hT hPrep hSlab hWitness g
  have hSmall : T ∈ Ioc 0 (1 / 128) := ⟨hT.1, hT.2.trans he.2⟩
  have hT₁ := hSmall.2.trans (by norm_num : (1 / 128 : ℝ) ≤ 1)
  obtain ⟨U, L, hW, hHeat⟩ := hWitness
  obtain ⟨_, _, hSplit, _, hLoss, hJet, hReg, hRough, _⟩ := hSlab
  unfold IsPrepared at hPrep
  rw [Real.coe_toNNReal _ hT.1.le] at hPrep
  obtain ⟨_, _, _, _, hFlow, _, _, _, hInit, _, _, _, hSol, hCfin, hHfin, _⟩ := hPrep
  have hFlow₀ : IsSmoothYMFlowFrom S (d.Bplus 0) d.Bplus := ⟨hFlow.1, rfl⟩
  have hL : IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) T d.Bplus z.Aminus L := by
    obtain ⟨_, _, _, _, _, _, _, _, hL, _⟩ := hW
    exact hL
  have hDatum := IsPropagationFrom.mem_negHolderSpace_of_nonneg_horizon hL hT.1.le
  have hBg := hBackground hSmall hFlow₀ hDatum hLoss hJet ⟨hW, hHeat⟩
  obtain ⟨C, H, h, Rlin, Plin, hSol', _, _, hC', hH', _, _, _, _, _, hBounds⟩ :=
    hSystem hT hLoss hBg hSplit hReg hRough
  obtain ⟨A₀, hA₀⟩ := hBg.background
  have ht : T ∈ Ioc 0 T := ⟨hT.1, le_rfl⟩
  have hEq := (hUnique hT.1 hT₁ hA₀ hSol' hSol hC' hCfin hH' hHfin T ht).1
  have hB := contDiff_torusLift_slice hInit.1.2.1.1 ht
  have hC := contDiff_torusLift_slice hSol'.2.1.1 ht
  have hc (x : Torus2) : ‖C T x‖ ≤ K * T ^ (-1 / 2 + g) := by
    have h := (hBounds T ht).2.2.1 [] (by simp) x
    simp only [List.length_nil, Nat.cast_zero, zero_div, sub_zero, covariantDerivativeWord] at h
    convert h using 3
    dsimp [g]
    ring
  have hDer (i j : Fin 2) (x : Torus2) :
      ‖covD S.bracket (d.B T) i (fun y => C T y j) x‖ ≤ K * T ^ (-1 + g) := by
    have hj := Proofs.covariantDerivativeWord_oneFormAct_apply S.bracket
      (hB.of_le (by simp)) (hC.of_le (by simp)) [i] x j
    change covariantDerivativeWord _ (d.B T) (C T) [i] x j =
      covD S.bracket (d.B T) i (fun y => C T y j) x at hj
    rw [← hj]
    refine (PiLp.norm_apply_le _ _).trans ?_
    have hb := (hBounds T ht).2.2.1 [i] (by simp) x
    convert hb using 4
    dsimp [g]
    push_cast
    ring
  have hdiff {A : Torus2 → Conn} (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj)) (j : Fin 2) :
      Differentiable ℝ fun x => A (torusProj x) j :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp hA).differentiable (by simp)
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [← hEq]
    exact (hc x).trans (mul_le_mul_of_nonneg_right hKM (Real.rpow_nonneg hT.1.le _))
  · rw [← hEq, curvature_add_connection S (hdiff hB) (hdiff hC)]
    rw [show ∀ (A B C : 𝔤), A + B + C - A = B + C by intros; abel]
    have hbr : ‖S.bracket (C T x 0) (C T x 1)‖ ≤
        ‖S.bracket.toContinuousBilinearMap‖ * (K ^ 2 * T ^ (-1 + g)) := by
      refine (nearYM_norm_bracket_components S (C T x) (C T x)).trans ?_
      rw [← pow_two]
      refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) (hc x) 2).trans ?_)
        (norm_nonneg S.bracket.toContinuousBilinearMap)
      have hPow : (-1 / 2 + g) * (↑(2 : ℕ) : ℝ) = -1 + 2 * g := by push_cast; ring
      rw [mul_pow, ← Real.rpow_mul_natCast hT.1.le, hPow]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hT.1 hT₁
        (by dsimp only [g]; linarith [hParams.jet_gain_nonneg])) (sq_nonneg K)
    exact (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
      (add_le_add (hDer 0 1 x) (hDer 1 0 x))) hbr).trans_eq (by dsimp only [M]; ring))

private theorem nearYM_heatEnvelope (S : YMHSetting n 𝔤 V)
    {C₀ ϰ T : ℝ} (hT : 0 < T) (hC₀ : 2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : Kern} (hq : IsCovHeatKernelCurv S S.bracket T B q)
    (hInt : IntervalIntegrable (fun r => ⨆ y : Torus2, ‖curvature S (B r) y 0 1‖) volume 0 T)
    (hLoss : lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ))) :
    ∀ x s, s ∈ Ioc (0 : ℝ) (T / 2) → ∀ y,
      ‖q s y T x‖ ≤ T ^ (-deltaLossOf ϰ) * torusHeatKernel (T - s) (x - y) := by
  intro x s hs y
  let N r := ⨆ y : Torus2, ‖curvature S (B r) y 0 1‖
  let c := 2 * ‖S.bracket.toContinuousBilinearMap‖
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hsT := hs.2.trans_lt (half_lt_self hT)
  have hI : (∫ r in s..T, N r) ≤ ∫ r in (0 : ℝ)..T, N r :=
    intervalIntegral.integral_mono_interval hs.1.le hsT.le le_rfl
      (ae_of_all _ fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) hInt
  have hExp : Real.exp (c * ∫ r in (0 : ℝ)..T, N r) ≤ T ^ (-deltaLossOf ϰ) :=
    (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hT.le _)).mp <|
      (ofReal_exp_curvature01_le_gronwallFactor S B hc hT.le).trans <|
        (gronwallFactor_mono_const hC₀ _ _ _).trans <|
          (gronwallFactor_le_gronwallPertLoss S C₀ T B 10).trans <|
            (AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ T B).trans hLoss
  have hBase := Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel S hB hq
    hs.1 hsT le_rfl y x
  have hExp' := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hI hc)).trans hExp
  exact hBase.trans (mul_le_mul_of_nonneg_right hExp' (torusHeatKernel_pos (sub_pos.mpr hsT) _).le)

private theorem nearYM_fixedCrossMean (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ → TestDual Conn}
    (hW : IsCylindricalWiener 𝓕 P W) {b : ℝ≥0} (hb : (0 : ℝ) < b)
    {K : Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn}
    (hS : ∀ x, KernelSmoothOnTailsFrom (K x) 0 b)
    {L : ℝ} (hL : ∀ x s, s ∈ Ioc (0 : ℝ) (b : ℝ) → ∀ y, ‖K x s y‖ ≤ L)
    (hCon : ∀ s ∈ Ioc (0 : ℝ) (b : ℝ), ∀ y, Continuous fun x => K x s y)
    {v : Ω → Torus2 → Conn} (hv : ∀ᵐ x ∂P, ContDiff ℝ 1 (v x ∘ torusProj))
    (hvM : AEStronglyMeasurable (fun p : Torus2 × Ω => v p.2 p.1)
      ((volume : Measure Torus2).prod P))
    (hLim : ∀ x, ∀ᵐ sample ∂P, Tendsto (fun r => noisePathIntegral (W sample) (K x) r b)
      (𝓝[>] (0 : ℝ)) (𝓝 (v sample x)))
    {A : Torus2 → Conn} (hA : ContDiff ℝ 2 (A ∘ torusProj)) :
    let c sample := 2 * ∫ x, inner ℝ (curvature S A x 0 1) (covariantCurl S A (v sample) x)
    Integrable c P ∧ (∫ x, c x ∂P) = 0 := by
  intro c
  let F x := curvature S A x 0 1
  let G := covDivCurvature S A
  let X sample := ∫ x, inner ℝ (G x) (v sample x)
  have hF : ContDiff ℝ 1 (F ∘ torusProj) := contDiff_curvature S (m := 1) hA 0 1
  have hA₁ : ContDiff ℝ 1 (A ∘ torusProj) := hA.of_le (by simp)
  have hG : Continuous G := by
    have hProj : ∀ i, Continuous (fun x => G x i) := by
      intro i
      fin_cases i
      · change Continuous (fun x => covDivCurvature S A x 0)
        simp_rw [covDivCurvature_apply_zero]
        exact continuous_covD_bracket S hA₁ hF 1
      · change Continuous (fun x => covDivCurvature S A x 1)
        simp_rw [covDivCurvature_apply_one]
        exact (continuous_covD_bracket S hA₁ hF 0).neg
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => 𝔤)).comp (continuous_pi hProj)
  have hG₂ : MemLp G 2 (volume : Measure Torus2) := by
    apply (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).2
    exact (hG.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  obtain ⟨_, _, f, hf, _⟩ := hW.exists_cylindricalIntegration_ae_eq_integral_inner_slabField
    le_rfl hb hS hL hCon hvM hLim hG₂ (stdOrthonormalBasis ℝ Conn)
  have hEq : c =ᵐ[P] fun sample => 2 * X sample := by
    filter_upwards [hv] with sample hs
    have hCodiff (x : Torus2) :
        (WithLp.toLp 2 fun j : Fin 2 =>
          if j = 0 then covD S.bracket A 1 F x else -covD S.bracket A 0 F x : Conn) = G x := by
      ext j
      fin_cases j
      · simp [F, G, covDivCurvature_apply_zero]
      · simp [F, G, covDivCurvature_apply_one]
    have h := integral_inner_covariantCurl_eq_codiff S.bracket S.inner_bracket_left
      A (v sample) F hA₁ hs hF
    simp_rw [hCodiff] at h
    change (∫ x, inner ℝ (covariantCurl S A (v sample) x) (F x)) =
      ∫ x, inner ℝ (v sample x) (G x) at h
    change 2 * (∫ x, inner ℝ (F x) (covariantCurl S A (v sample) x)) = 2 * X sample
    congr 1
    calc
      _ = ∫ x, inner ℝ (covariantCurl S A (v sample) x) (F x) :=
        integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)
      _ = _ := h.trans (integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _))
  have hI : Integrable (hW.cylindricalIntegration f : Ω → ℝ) P :=
    (Lp.memLp (hW.cylindricalIntegration f)).integrable (by norm_num)
  have hMean : (∫ sample, hW.cylindricalIntegration f sample ∂P) = 0 :=
    (hW.hasLaw_cylindricalIntegration f).integral_eq.trans
      ProbabilityTheory.integral_id_gaussianReal
  have hEq' := hEq.trans (hf.fun_comp (fun r : ℝ => 2 * r))
  refine ⟨(hI.const_mul 2).congr hEq'.symm, ?_⟩
  rw [integral_congr_ae hEq', Function.comp_def, integral_const_mul, hMean, mul_zero]

private theorem nearYM_terminalCurvatureSup (S : YMHSetting n 𝔤 V)
    {C₀ ϰ T : ℝ} (hC₀ : 0 ≤ C₀) (hT : 0 < T)
    {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hLoss : lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ))) (x : Torus2) :
    ‖curvature S (B T) x 0 1‖ ≤ T ^ (-1 - deltaLossOf ϰ) := by
  let F r := curvature S (B r)
  have hN : curvNorm S B F 0 T 0 ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) := by
    have hMon := curvNorm_mono_k S B F 0 T (by decide : 0 ≤ 2)
    refine le_add_self.trans ((add_le_add_right hMon 1).trans ?_)
    have hPow : 1 + curvNorm S B F 0 T 2 ≤ (1 + curvNorm S B F 0 T 2) ^ 10 := by
      simpa only [pow_one] using pow_le_pow_right₀
        (show 1 ≤ 1 + curvNorm S B F 0 T 2 from le_self_add) (by decide : 1 ≤ 10)
    refine hPow.trans ?_
    exact (le_mul_of_one_le_left' (one_le_gronwallFactor hC₀ F 0 T)).trans <|
      (AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ T B).trans hLoss
  rw [← twoFormNorm_curvature_eq_norm]
  apply (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hT.le _)).mp
  calc
    _ ≤ ENNReal.ofReal T⁻¹ * curvNorm S B F 0 T 0 :=
      (le_iSup (fun x => ENNReal.ofReal (twoFormNorm (F T x))) x).trans
        (iSup_twoFormNorm_curvature_le_inv_mul_curvNorm S hB ⟨hT, le_rfl⟩)
    _ ≤ ENNReal.ofReal T⁻¹ * ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) := mul_le_mul' le_rfl hN
    _ = _ := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hT.le), ← Real.rpow_neg_one, ← Real.rpow_add hT]
      rfl

private theorem nearYM_fixedMean_of_scales (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ → TestDual Conn}
    (hW : IsCylindricalWiener 𝓕 P W) {T α g e N C₁ C₂ C₃ b η : ℝ}
    (hT : T ∈ Ioc (0 : ℝ) 1) (hN : 0 ≤ N) (_hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hα : 2 * α ≤ 1 / 8) (hg : α ≤ g) (he : e + 2 * α ≤ 1)
    {B C B₀ : Torus2 → Conn} (hB : ContDiff ℝ 2 (B ∘ torusProj))
    (hC : ContDiff ℝ 2 (C ∘ torusProj)) (hF₀ : Continuous (curvature S B₀))
    (hFsup : ∀ x, ‖curvature S B₀ x 0 1‖ ≤ T ^ (-1 - α))
    (hSize : ∀ y, ‖C y‖ ≤ C₁ * T ^ (-1 / 2 + g))
    {R : ℝ → Torus2 → S.G} (hGT : Continuous (fun x => S.matrixAdjointOperator (R T x)))
    (hCurv : ∀ x, ‖curvature S (B + C) x 0 1 - S.matrixAdjointOperator (R T x)
      (curvature S B₀ x 0 1)‖ ≤ C₂ * T ^ (-e))
    {v : Ω → Torus2 → Conn} (hv : ∀ᵐ x ∂P, ContDiff ℝ 1 (v x ∘ torusProj))
    (hvM : Measurable[_, borel Conn] (fun p : Torus2 × Ω => v p.2 p.1))
    {Y Z Yrot : Torus2 × Ω → Conn}
    (hY : Y = fun p => v p.2 p.1) (hYmeas : StronglyMeasurable Y)
    (hZ : MemLp Z 2 ((volume : Measure Torus2).prod P))
    (hY₂ : MemLp Y 2 ((volume : Measure Torus2).prod P))
    (hRot : MemLp Yrot 2 ((volume : Measure Torus2).prod P))
    (hYm : (∫ p, ‖Y p‖ ^ 2 ∂((volume : Measure Torus2).prod P)) ≤ N * T ^ (-2 * α))
    (hZm : (∫ p, ‖Z p‖ ^ 2 ∂((volume : Measure Torus2).prod P)) ≤ N * T ^ (-2 * α))
    (hRm : (∫ p, ‖Yrot p‖ ^ 2 ∂((volume : Measure Torus2).prod P)) ≤ N * T ^ (-2 * α))
    {D : ℝ} (hD : 0 ≤ D) (hDiff : (∫ p, ‖Yrot p - Z p‖ ^ 2 ∂((volume : Measure Torus2).prod P)) ≤
      D * T ^ (1 / 4 : ℝ))
    (hRotMean : (∫ sample, (∫ x, inner ℝ (curvature S B₀ x 0 1)
      (S.bracket (Yrot (x, sample) 0) (Yrot (x, sample) 1))) ∂P) =
      ∫ sample, (∫ x, inner ℝ (S.matrixAdjointOperator (R T x) (curvature S B₀ x 0 1))
        (S.bracket (Y (x, sample) 0) (Y (x, sample) 1))) ∂P)
    (hSmoothMean : (∫ sample, (∫ x, inner ℝ (curvature S B₀ x 0 1)
      (S.bracket (Z (x, sample) 0) (Z (x, sample) 1))) ∂P) ≤ -b * |Real.log T| ^ (1 + η) / T)
    {K : Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn} {L : ℝ}
    (hS : ∀ x, KernelSmoothOnTailsFrom (K x) 0 (T / 2).toNNReal)
    (hL : ∀ x s, s ∈ Ioc (0 : ℝ) ((T / 2).toNNReal : ℝ) → ∀ y, ‖K x s y‖ ≤ L)
    (hCon : ∀ s ∈ Ioc (0 : ℝ) ((T / 2).toNNReal : ℝ), ∀ y, Continuous fun x => K x s y)
    (hLim : ∀ x, ∀ᵐ sample ∂P, Tendsto
      (fun r => noisePathIntegral (W sample) (K x) r (T / 2).toNNReal)
      (𝓝[>] (0 : ℝ)) (𝓝 (Y (x, sample))))
    (hCurl : let f sample := ∫ x, ‖covariantCurl S B (v sample) x‖ ^ 2
      Integrable f P ∧ (∫ x, f x ∂P) ≤ C₃ * T⁻¹) :
    let f sample := transferAddedTerms S (B + C) (v sample)
    Integrable f P ∧ (∫ x, f x ∂P) ≤ - (2 * b) * |Real.log T| ^ (1 + η) / T +
      (2 * ‖S.bracket.toContinuousBilinearMap‖ * (C₂ * N + 2 * (Real.sqrt D * Real.sqrt N)) +
        2 * C₃ + 8 * ‖S.bracket.toContinuousBilinearMap‖ ^ 2 * C₁ ^ 2 * N) * T⁻¹ := by
  intro f
  borelize Conn
  let A := B + C
  let F x := curvature S A x 0 1
  let G x := curvature S B₀ x 0 1
  let J x := S.matrixAdjointOperator (R T x) (G x)
  have hA : ContDiff ℝ 2 (A ∘ torusProj) := hB.add hC
  have hF : Continuous F := continuous_of_continuous_comp_torusProj
    (contDiff_curvature S (m := 1) hA 0 1).continuous
  have hG : Continuous G := (continuous_apply 1).comp ((continuous_apply 0).comp hF₀)
  have hJ : Continuous J := hGT.clm_apply hG
  have hJSup x : ‖J x‖ ≤ 1 * T ^ (-1 - α) := by
    dsimp only [J]
    rw [S.norm_matrixAdjointOperator_apply, one_mul]
    exact hFsup x
  have hZero : (∫ p, ‖Y p - Y p‖ ^ 2 ∂((volume : Measure Torus2).prod P)) ≤
      0 * T ^ (1 / 4 : ℝ) := by simp
  obtain ⟨h₁, hMean₁⟩ := nearYM_signedBracket_of_coupledScales_internal S hF hJ hY₂ hY₂
    hT zero_le_one hC₂ hN le_rfl hα he hJSup hCurv hYm hYm hZero
  obtain ⟨_, hMean₂⟩ := nearYM_signedBracket_of_coupledScales_internal S hG hG hRot hZ
    (e := 0) (E := 0) hT zero_le_one le_rfl hN hD hα (by linarith)
    (fun x => by rw [one_mul]; exact hFsup x) (fun x => by simp) hRm hZm hDiff
  have hMean₂' := hRotMean ▸ hMean₂
  rw [hY] at h₁ hMean₁ hMean₂'
  let r sample := ∫ x, inner ℝ (F x) (S.bracket (v sample x 0) (v sample x 1))
  have hr : Integrable r P := h₁
  have hLim' := hLim
  rw [hY] at hLim' hYmeas
  have hbpos : (0 : ℝ) < (T / 2).toNNReal := by
    rw [Real.coe_toNNReal _ (half_pos hT.1).le]
    exact half_pos hT.1
  have hCross := nearYM_fixedCrossMean S hW hbpos
    hS hL hCon hv hYmeas.aestronglyMeasurable hLim' hA
  let j sample := 2 * ∫ x, inner ℝ (F x) (covariantCurl S A (v sample) x)
  let j₂ sample := ∫ x, ‖covariantCurl S A (v sample) x‖ ^ 2
  have hObs : AEMeasurable f P := by
    obtain ⟨M, hM, hValue⟩ := nearYM_measurable_transferCost S
      (X := Ω) (A := fun _ => A) (v := v)
      ((continuous_of_continuous_comp_torusProj hA.continuous).measurable.comp measurable_snd)
      (hvM.comp measurable_swap)
    refine hM.aemeasurable.congr ?_
    filter_upwards [hv] with sample hs
    exact hValue sample (hA.of_le (by simp)) hs
  have hSum : (fun sample => 2 * r sample + j sample + j₂ sample) = f := rfl
  have hJm : AEMeasurable j₂ P := by
    have hMeas := (hObs.sub ((hr.const_mul 2).add hCross.1).aemeasurable)
    refine hMeas.congr (ae_of_all _ fun sample => ?_)
    change f sample - (2 * r sample + j sample) = j₂ sample
    rw [← hSum]
    ring
  have hU := hY₂.norm.integrable_sq.integral_prod_right
  rw [hY] at hU
  have hUM := hYm
  rw [integral_prod_symm _ hY₂.norm.integrable_sq, hY] at hUM
  obtain ⟨hj₂, hjMean⟩ := nearYM_curlSquare_fixedSlab_internal S
    (hB.of_le (by simp)) (hC.of_le (by simp))
    hv hT hN (g := 1 / 2 - g) (h := 2 * α) (M₀ := C₁) (by linarith)
    (fun y => by rw [show -(1 / 2 - g) = -1 / 2 + g by ring]; exact hSize y)
    hJm hCurl.1 hU hCurl.2 (by simpa only [neg_mul] using hUM)
  rw [← hSum]
  have hMain : Integrable (fun sample => 2 * r sample + j sample) P := (hr.const_mul 2).add hCross.1
  have hLast : Integrable j₂ P := hj₂
  have hCross' : Integrable j P := hCross.1
  have hZero' : (∫ x, j x ∂P) = 0 := hCross.2
  refine ⟨hMain.add hLast, ?_⟩
  rw [integral_add hMain hLast, integral_add (hr.const_mul 2) hCross',
    integral_const_mul, hZero', add_zero]
  dsimp only [J, G] at hMean₁ hMean₂'
  simp only [Real.sqrt_zero, mul_zero, zero_mul, add_zero, mul_one, zero_add] at hMean₁ hMean₂'
  change (∫ sample, r sample ∂P) ≤ _ at hMean₁
  change (∫ sample, j₂ sample ∂P) ≤ _ at hjMean
  simp only [div_eq_mul_inv] at hSmoothMean ⊢
  linarith only [hMean₁, hMean₂', hjMean, hSmoothMean]

private noncomputable local instance nearYM_gaugeTopology : TopologicalSpace (GaugeMatrixSpace n) :=
  let m : MetricSpace (GaugeMatrixSpace n) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

private theorem nearYM_sourceRotate (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    {g : ℝ → Torus2 → S.G}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1) (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) :
    let G s y := Proofs.adjointOneFormOperator S (g s y)
    KernelSmoothOnTailsFrom (fun s y => G s y) 0 (T / 2).toNNReal ∧
    Continuous (fun x => Proofs.adjointOneFormOperator S (g T x)⁻¹) := by
  intro G
  have hOperator {a : ℝ → Torus2 → S.G} (ha : ContDiffOn ℝ ∞
      (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (a z.1) (torusProj z.2)) (Ioc 0 T ×ˢ univ)) :
      ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) =>
        Proofs.adjointOneFormOperator S (a z.1 (torusProj z.2)))
        (Ioc 0 T ×ˢ univ) := contDiffOn_clm_apply.2 fun v =>
      Proofs.contDiffOn_adjointOneForm_lift S (g := a) (w := fun _ _ => v) ha contDiffOn_const
  have hA := hOperator hg
  refine ⟨fun r hr => ⟨Ioo 0 T, isOpen_Ioo, ?_, hA.mono (prod_mono_left Ioo_subset_Ioc_self)⟩, ?_⟩
  · intro s hs
    rw [Real.coe_toNNReal _ (half_pos hT).le] at hs
    exact ⟨hr.1.trans_le hs.1, hs.2.trans_lt (half_lt_self hT)⟩
  · let tr : GaugeMatrixSpace n →L[ℝ] GaugeMatrixSpace n :=
      (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap
    have hgInv : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) =>
        gaugeMatrix S (fun x => (g z.1 x)⁻¹) (torusProj z.2)) (Ioc 0 T ×ˢ univ) :=
      (tr.contDiff.comp_contDiffOn hg).congr fun z _ =>
        S.gaugeMatrix_inv_eq_transpose (g z.1) (torusProj z.2)
    let f (s : ℝ) (x : Torus2) := Proofs.adjointOneFormOperator S (g s x)⁻¹
    have hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2))
        (Ioc 0 T ×ˢ univ) := hOperator (a := fun s x => (g s x)⁻¹) hgInv
    exact continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice (f := f) hf (show T ∈ Ioc 0 T from ⟨hT, le_rfl⟩)).continuous

private theorem nearYM_coupling_of_fixedWindow (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ → TestDual Conn} (hW : IsCylindricalWiener 𝓕 P W)
    {T A E : ℝ} (hT : T ∈ Ioc (0 : ℝ) (1 / 2)) (hA : 0 ≤ A) (hE : 0 ≤ E)
    {d : Prepared S} {qs : Kern} (hsq : IsCovHeatKernelCurv S S.bracket T d.Bplus qs)
    (hq : IsCovHeatKernelCurv S S.bracket T d.B d.q)
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (d.g z.1) (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) (hF : Continuous (curvature S (d.Bplus T)))
    (hB : ∀ x s, s ∈ Ioc (0 : ℝ) (T / 2) → ∀ y, ‖d.q s y T x‖ ≤ A * torusHeatKernel (T - s) (x - y))
    (hBs : ∀ x s, s ∈ Ioc (0 : ℝ) (T / 2) → ∀ y, ‖qs s y T x‖ ≤ A * torusHeatKernel (T - s) (x - y))
    {Y Z D : Torus2 × Ω → Conn} (hY : StronglyMeasurable Y) (hZ : StronglyMeasurable Z)
    (hD : StronglyMeasurable D)
    (hYlim : ∀ x, ∀ᵐ sample ∂P, Tendsto
      (fun r => noisePathIntegral (W sample) (fun s y => d.q s y T x) r (T / 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (Y (x, sample))))
    (hZlim : ∀ x, ∀ᵐ sample ∂P, Tendsto
      (fun r => noisePathIntegral (W sample) (fun s y => qs s y T x) r (T / 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (Z (x, sample))))
    (hDlim : ∀ x, ∀ᵐ sample ∂P, Tendsto (fun r => noisePathIntegral (W sample)
      (rotatedKernelDifference S d.g d.q qs T x) r (T / 2)) (𝓝[>] (0 : ℝ)) (𝓝 (D (x, sample))))
    (hMass : (∫⁻ p, ‖D p‖ₑ ^ (2 : ℕ) ∂((volume : Measure Torus2).prod P)) ≤
      ENNReal.ofReal (E * T ^ (1 / 4 : ℝ))) :
    let N := nearYM_secondMomentConstant Conn
    let μ := (volume : Measure Torus2).prod P
    let F x := curvature S (d.Bplus T) x 0 1
    let Fr x := S.matrixAdjointOperator (d.g T x) (F x)
    ∃ U : Torus2 × Ω → Conn, MemLp U 2 μ ∧
      (∫ p, ‖Y p‖ ^ 2 ∂μ) ≤ N * A ^ 2 ∧ (∫ p, ‖Z p‖ ^ 2 ∂μ) ≤ N * A ^ 2 ∧
      (∫ p, ‖U p‖ ^ 2 ∂μ) ≤ N * A ^ 2 ∧ (∫ p, ‖U p - Z p‖ ^ 2 ∂μ) ≤ E * T ^ (1 / 4 : ℝ) ∧
      (∫ sample, (∫ x, inner ℝ (F x) (S.bracket (U (x, sample) 0) (U (x, sample) 1))) ∂P) =
        ∫ sample, (∫ x, inner ℝ (Fr x) (S.bracket (Y (x, sample) 0) (Y (x, sample) 1))) ∂P := by
  intro N μ F Fr
  borelize Conn
  let b := (T / 2).toNNReal
  have hbEq : (b : ℝ) = T / 2 := Real.coe_toNNReal _ (half_pos hT.1).le
  have hb : (0 : ℝ) < b := hbEq.symm ▸ half_pos hT.1
  obtain ⟨hRaw, hRawCont⟩ := nearYM_slabKernel S hT.1 hq
  obtain ⟨hSmooth, hSmoothCont⟩ := nearYM_slabKernel S hT.1 hsq
  obtain ⟨hGS, hGT⟩ := nearYM_sourceRotate S hT.1 hg
  let K (x : Torus2) (s : ℝ) (y : Torus2) := d.q s y T x
  let J (x : Torus2) (s : ℝ) (y : Torus2) :=
    (K x s y).comp (Proofs.adjointOneFormOperator S (d.g s y))
  have hJS (x : Torus2) : KernelSmoothOnTailsFrom (J x) 0 b := by
    intro r hr
    obtain ⟨I, hI, hIncl, hK⟩ := hRaw x r hr
    obtain ⟨I', hI', hIncl', hg'⟩ := hGS r hr
    refine ⟨I ∩ I', hI.inter hI', fun _ hs => ⟨hIncl hs, hIncl' hs⟩, ?_⟩
    have hSub : (I ∩ I') ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ I ×ˢ univ :=
      prod_mono_left inter_subset_left
    exact (hK.mono hSub).clm_comp
      (hg'.mono (prod_mono_left inter_subset_right))
  have hJC (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (b : ℝ)) (y : Torus2) : Continuous fun x => J x s y :=
    (hRawCont s (hbEq ▸ hs) y).clm_comp continuous_const
  have hJnorm x s y : ‖J x s y‖ ≤ ‖K x s y‖ := by
    apply ContinuousLinearMap.opNorm_le_bound (J x s y) (norm_nonneg (K x s y))
    intro u
    change ‖K x s y (Proofs.adjointOneFormOperator S (d.g s y) u)‖ ≤ _
    simpa only [Proofs.adjointOneFormOperator_norm_eq] using
      (K x s y).le_opNorm (Proofs.adjointOneFormOperator S (d.g s y) u)
  obtain ⟨C, hC, hHeat⟩ := exists_torusHeatKernel_le_div_of_le_one
  have hKb x s (hs : s ∈ Ioc (0 : ℝ) (b : ℝ)) y : ‖K x s y‖ ≤ A * (C / b) := by
    rw [hbEq] at hs ⊢
    refine (hB x s hs y).trans (mul_le_mul_of_nonneg_left ((hHeat
      (by linarith [hT.1, hs.2]) (by linarith [hT.2, hs.1]) _).trans ?_) hA)
    exact div_le_div_of_nonneg_left (zero_le_one.trans hC) (half_pos hT.1) (by linarith [hs.2])
  obtain ⟨Y', hY', hY'lim⟩ := hW.exists_stronglyMeasurable_slabField le_rfl hb hJS
    (fun x s hs y => (hJnorm x s y).trans (hKb x s hs y)) hJC
  let L (p : Torus2 × Ω) := Proofs.adjointOneFormOperator S (d.g T p.1)⁻¹
  let U (p : Torus2 × Ω) := L p (Y' p)
  have hL : StronglyMeasurable L := hGT.stronglyMeasurable.comp_measurable measurable_fst
  have hEval : Continuous (fun p : (Conn →L[ℝ] Conn) × Conn => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hU : StronglyMeasurable U := hEval.comp_stronglyMeasurable (hL.prodMk hY')
  have hSub : StronglyMeasurable (fun p => U p - Z p) := hU.sub hZ
  have hNorm (p : Torus2 × Ω) : ‖U p‖ = ‖Y' p‖ := Proofs.adjointOneFormOperator_norm_eq S _ _
  have hMmY := nearYM_slabSecondMoment hW hT hA (K := K) hRaw
    (fun s hs => hRawCont s (hbEq ▸ hs)) (fun x s hs => hB x s (hbEq ▸ hs))
    hY (by simpa only [Real.coe_toNNReal _ (half_pos hT.1).le, K] using hYlim)
  have hMmZ := nearYM_slabSecondMoment hW hT hA hSmooth
    (fun s hs => hSmoothCont s (hbEq ▸ hs)) (fun x s hs => hBs x s (hbEq ▸ hs))
    hZ (by simpa only [Real.coe_toNNReal _ (half_pos hT.1).le] using hZlim)
  have hMmR := nearYM_slabSecondMoment hW hT hA hJS hJC
    (fun x s hs y => (hJnorm x s y).trans (hB x s (hbEq ▸ hs) y)) hY' hY'lim
  have hULp : MemLp U 2 μ := by
    change eLpNorm U 2 μ < ⊤
    rw [← eLpNorm_norm, show (fun p => ‖U p‖) = (fun p => ‖Y' p‖) from funext hNorm, eLpNorm_norm]
    · exact hMmR.1.eLpNorm_lt_top
    · exact hY'.aestronglyMeasurable
    · exact hU.aestronglyMeasurable
  have hEq := nearYM_rotatedDifference_sameNoise_internal S hW hT.1 d.g d.q qs
    (fun _ _ _ _ => rfl) hJS hSmooth hD (by simpa only [hbEq] using hY'lim) hZlim hDlim hSub
  have hInt := (hULp.sub hMmZ.1).norm.integrable_sq
  have hDEq : (fun p => ENNReal.ofReal (‖U p - Z p‖ ^ (2 : ℕ))) =ᵐ[μ] fun p => ‖D p‖ₑ ^ (2 : ℕ) :=
    hEq.mono fun p hp => by
      change D p = U p - Z p at hp
      change ENNReal.ofReal (‖U p - Z p‖ ^ (2 : ℕ)) = ‖D p‖ₑ ^ (2 : ℕ)
      rw [hp, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hDiff : (∫ p, ‖U p - Z p‖ ^ 2 ∂μ) ≤ E * T ^ (1 / 4 : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hE (Real.rpow_nonneg hT.1.le _))).mp (by
    have hi : Integrable (fun p => ‖U p - Z p‖ ^ 2) μ := hInt
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),
      lintegral_congr_ae hDEq]
    exact hMass)
  refine ⟨U, hULp, hMmY.2, hMmZ.2, ?_, hDiff, ?_⟩
  · simpa only [hNorm] using hMmR.2
  have hMean := nearYM_sourceGauge_bracketMean_internal S hW hb d.g (d.g T) (d.Bplus T)
    hF hGT (fun _ _ _ _ => rfl) hRaw hJS hKb hY hY'
    (by simpa only [hbEq] using hYlim) hY'lim
  refine Eq.trans ?_ hMean
  apply integral_congr_ae (ae_of_all _ fun sample => ?_)
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  exact (nearYM_terminalGauge_pairing_internal S (d.g T x) (F x) (Y' (x, sample))).symm

/-- Internal (#98; TeX L14775–14884). On a fixed active window the rough
second group inherits the smooth negative logarithmic mean, with an inverse-step error. -/
theorem nearYM_fixedWindowMean_internal (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise} (hW : IsCylindricalWiener 𝓕 P W)
    {C₀ ϰ T g e C₁ C₂ C₃ D b η : ℝ} (hT : T ∈ Ioc (0 : ℝ) (1 / 128))
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hC₀ : 2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hD : 0 ≤ D) (hα : 2 * deltaLossOf ϰ ≤ 1 / 8)
    (hg : deltaLossOf ϰ ≤ g) (he : e + 2 * deltaLossOf ϰ ≤ 1)
    {d : Prepared S} {z : Split 𝔤 V} (hd : IsPrepared S ϰ T.toNNReal z d)
    (hG : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (d.g z.1) (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hLoss : lossFactor S C₀ ϰ T d.B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)))
    (hLoss' : lossFactor S C₀ ϰ T d.Bplus ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)))
    (hCorr : ∀ x, ‖d.C T x‖ ≤ C₁ * T ^ (-1 / 2 + g))
    (hCurv : ∀ x, ‖curvature S (d.B T + d.C T) x 0 1 -
        S.matrixAdjointOperator (d.g T x) (curvature S (d.Bplus T) x 0 1)‖ ≤ C₂ * T ^ (-e))
    (hSmooth : ∀ {qs : Kern}, IsCovHeatKernelCurv S S.bracket T d.Bplus qs →
      ∃ Z : Torus2 × Ω → Conn, StronglyMeasurable Z ∧ MemLp Z 2 ((volume : Measure Torus2).prod P) ∧
        (∀ y, ∀ᵐ x ∂P, Tendsto (fun r => noisePathIntegral (noiseConn ∘ W x) (fun s z => qs s z T y)
          r (T / 2)) (𝓝[>] (0 : ℝ)) (𝓝 (Z (y, x)))) ∧
        (∫ sample, (∫ x : Torus2, inner ℝ (curvature S (d.Bplus T) x 0 1)
          (S.bracket (Z (x, sample) 0) (Z (x, sample) 1))) ∂P) ≤ -b * |Real.log T| ^ (1 + η) / T)
    (hDifference : ∀ {qs : Kern}, IsCovHeatKernelCurv S S.bracket T d.Bplus qs →
      ∃ Y : Torus2 × Ω → Conn, StronglyMeasurable Y ∧
        (∀ y, ∀ᵐ x ∂P, Tendsto (fun r => noisePathIntegral (noiseConn ∘ W x)
          (rotatedKernelDifference S d.g d.q qs T y) r (T / 2)) (𝓝[>] (0 : ℝ)) (𝓝 (Y (y, x)))) ∧
        (∫⁻ p, ‖Y p‖ₑ ^ (2 : ℕ) ∂((volume : Measure Torus2).prod P)) ≤
          ENNReal.ofReal (D * T ^ (1 / 4 : ℝ)))
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    {v : Ω → C(Torus2, Conn)} (hv : Measurable[mΩ, borel C(Torus2, Conn)] v)
    (hWin : ∀ᵐ x ∂P, ∃ U Z U₁, ModWindowData S ϰ T (T / 2) χ ρ d (W x) U Z U₁ (v x))
    (hCurl : let f sample := ∫ x, ‖covariantCurl S (d.B T) (v sample) x‖ ^ 2
      Integrable f P ∧ (∫ x, f x ∂P) ≤ C₃ * T⁻¹) :
    let N := nearYM_secondMomentConstant Conn
    let f sample := transferAddedTerms S (d.B T + d.C T) (v sample)
    Integrable f P ∧ (∫ x, f x ∂P) ≤ - (2 * b) * |Real.log T| ^ (1 + η) / T +
      (2 * ‖S.bracket.toContinuousBilinearMap‖ * (C₂ * N + 2 * (Real.sqrt D * Real.sqrt N)) +
        2 * C₃ + 8 * ‖S.bracket.toContinuousBilinearMap‖ ^ 2 * C₁ ^ 2 * N) * T⁻¹ := by
  intro N f
  have hC₀₀ : 0 ≤ C₀ := le_trans (by positivity) hC₀
  have hT₁ : T ∈ Ioc 0 1 := ⟨hT.1, hT.2.trans (by norm_num)⟩
  obtain ⟨_, _, _, _, hBs, _, _, _, hI, _, hGauge, _, hSol, _, _, hq, _, hp⟩ := hd
  rw [Real.coe_toNNReal _ hT.1.le] at hI hGauge hSol hq hp
  have hClosed : IsYMFlowOn S (Icc 0 T) d.Bplus := hBs.1.mono Icc_subset_Ici_self
  have hOpen := hClosed.mono Ioc_subset_Icc_self
  obtain ⟨qs, hqs⟩ := (existsUnique_isCovHeatKernelCurv_of_liftedEvolution S hT.1 hOpen).1
  obtain ⟨hY, hY₂, hYLim⟩ := nearYM_convolution_of_fixedWindow S hW hκ hκ₁ hT hI hq hp hχ hρ hv hWin
  obtain ⟨Z, hZ, hZ₂, hZLim, hMean⟩ := hSmooth hqs
  obtain ⟨R, hR, hRLim, hMass⟩ := hDifference hqs
  obtain ⟨_, hInt, _⟩ := hI.exists_integral_curvatureSup_le hκ₁
  have hInt' := intervalIntegrable_iSup_curvature01_of_twoFormL1LinfNorm_ne_top S hT.1.le le_rfl
    hOpen (fun _ _ => rfl) (twoFormL1LinfNorm_curvature_ne_top S hT.1 hClosed)
  have hBd := nearYM_heatEnvelope S hT.1 hC₀ hI.1.2.1 hq hInt hLoss
  have hBd' := nearYM_heatEnvelope S hT.1 hC₀ hOpen hqs hInt' hLoss'
  have hEnd : T ∈ Ioc (0 : ℝ) T := ⟨hT.1, le_rfl⟩
  have hF : Continuous (curvature S (d.Bplus T)) := continuous_pi fun i => continuous_pi fun j =>
    continuous_of_continuous_comp_torusProj (contDiff_curvature S (m := 0)
      ((contDiff_torusLift_slice hOpen.1 hEnd).of_le (by simp)) i j).continuous
  obtain ⟨U, hU, hYMom, hZMom, hUMom, hDiff, hRot⟩ := nearYM_coupling_of_fixedWindow S hW.noiseConn
    ⟨hT.1, hT.2.trans (by norm_num)⟩
    (Real.rpow_nonneg hT.1.le _) hD hqs hq hG hF hBd hBd' hY hZ hR hYLim hZLim hRLim hMass
  have hvS : ∀ᵐ x ∂P, ContDiff ℝ 1 (⇑(v x) ∘ torusProj) := hWin.mono
    fun _ ⟨_, _, _, hw⟩ => forecast_transfer_smooth_internal hw (half_pos hT.1) (half_lt_self hT.1)
  have hvm : Measurable[_, borel Conn] (fun p : Torus2 × Ω => v p.2 p.1) := by
    borelize Conn C(Torus2, Conn)
    exact continuous_eval.measurable.comp ((hv.comp measurable_snd).prodMk measurable_fst)
  let m := (T / 2).toNNReal
  have hm : (m : ℝ) = T / 2 := Real.coe_toNNReal _ (half_pos hT.1).le
  obtain ⟨hS, hCon⟩ := nearYM_slabKernel S hT.1 hq
  obtain ⟨C, hC, hHeat⟩ := exists_torusHeatKernel_le_div_of_le_one
  have hLag x s (hs : s ∈ Ioc (0 : ℝ) (m : ℝ)) y :
      ‖d.q s y T x‖ ≤ T ^ (-deltaLossOf ϰ) * (C / m) := by
    rw [hm] at hs ⊢
    exact (hBd x s hs y).trans (mul_le_mul_of_nonneg_left ((hHeat (by linarith [hT.1, hs.2])
      (by linarith [hT₁.2, hs.1]) _).trans
      (div_le_div_of_nonneg_left (zero_le_one.trans hC) (half_pos hT.1) (by linarith [hs.2])))
      (Real.rpow_nonneg hT.1.le _))
  have hPow : (T ^ (-deltaLossOf ϰ)) ^ (2 : ℕ) = T ^ (-2 * deltaLossOf ϰ) := by
    rw [← Real.rpow_mul_natCast hT.1.le]; congr 1; push_cast; ring
  rw [hPow] at hYMom hZMom hUMom
  exact nearYM_fixedMean_of_scales S hW.noiseConn hT₁ (nearYM_secondMomentConstant_pos Conn).le
    hC₁ hC₂ hα hg he ((contDiff_torusLift_slice hI.1.2.1.1 hEnd).of_le (by simp))
    ((contDiff_torusLift_slice hSol.2.1.1 hEnd).of_le (by simp)) hF
    (nearYM_terminalCurvatureSup S hC₀₀ hT.1 hOpen hLoss') hCorr
    (S.continuous_matrixAdjointOperator_of_isSmoothGauge _ (hGauge T hEnd)) hCurv hvS hvm
    rfl hY hZ₂ hY₂ hU hYMom hZMom hUMom hD hDiff hRot hMean hS hLag
    (fun s hs => hCon s (hm ▸ hs))
    (by simpa only [Real.coe_toNNReal _ (half_pos hT.1).le, Function.comp_def] using hYLim) hCurl

end YangMillsGlobal.Modified

end
