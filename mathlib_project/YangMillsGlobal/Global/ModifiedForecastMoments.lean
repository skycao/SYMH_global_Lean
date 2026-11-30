/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.ModifiedContracts

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import YangMillsGlobal.Global.AdmissibleRestartSmallness
import YangMillsGlobal.Global.InitialClassHorizon
import YangMillsGlobal.Global.OrdinaryForecastMajorantFour
import YangMillsGlobal.Global.OrdinaryRoughJumpThree
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Noise.PartialHistory
import YangMillsGlobal.Probability.CondLExp
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.SmoothData.TimeScaleEstimates
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.Stochastic.CylindricalLollipopCurvatureUniform
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel

/-! # Unrestricted forecast moments for the modified iteration -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal.Modified

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

variable {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}
  {χ ρ : ℝ → ℝ} {b₀ : RestartState S ϰ a ε δ γ₀}

private theorem measurable_forecast_component_paths {W : Ω → ℝ → TestDual Noise}
    (hW : IsCylindricalWiener 𝓕 P W) (hR : RunData D k χ ρ P 𝓕 W b₀ R) (m : ℕ) :
    Measurable (testedConnectionPath (shiftNoise W (R.plannedMidpoint D k m))) ∧
      Measurable (testedHiggsPath (shiftNoise W (R.t m))) := by
  have hd := (hR.2.2.2.1 m).2.2.1
  have hπ : IsStoppingTime 𝓕 (R.plannedMidpoint D k m) :=
    stoppingTime_add_stoppedDelay (R.stop m) hd
  borelize Conn V Noise
  constructor
  · apply Measurable.of_eval
    intro j
    exact ((WithLp.continuous_fst 2 Conn V).inner (𝕜 := ℝ) continuous_const).measurable.comp
      (hW.measurable_shiftNoise hπ j.1 j.2.1)
  · apply Measurable.of_eval
    intro j
    exact ((WithLp.continuous_snd 2 Conn V).inner (𝕜 := ℝ) continuous_const).measurable.comp
      (hW.measurable_shiftNoise (R.stop m) j.1 j.2.1)

/-- Internal (#98; J11/E). The three unrestricted forecast observables are a.e. measurable. -/
theorem unrestrictedForecast_measurable_internal {W : Ω → ℝ → TestDual Noise}
    (hW : IsCylindricalWiener 𝓕 P W)
    (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R) (m : ℕ) :
    AEMeasurable (R.XstarENN D k W (m + 1)) P ∧
    AEMeasurable (R.second D k W (m + 1)) P ∧
    AEMeasurable (R.firstForecast D k W (m + 2)) P := by
  obtain ⟨_, hH, _, _, _, _, hX, _, _, _⟩ := hRun.2.1 m
  obtain ⟨K, hK, hEq⟩ := ((hRun.2.2).2.2 m).2.2
  obtain ⟨hc, hz⟩ := measurable_forecast_component_paths hW hRun.1 m
  exact ⟨(hX.mono hH le_rfl).aemeasurable, ((hRun.2.2.2.1 m).mono hH le_rfl).aemeasurable,
    (hK.comp ((measurable_id'' hH).prodMk (hc.prodMk hz))).aemeasurable.congr hEq.symm⟩

private theorem lintegral_eq_of_map_kernel {X Y Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure X} {ν : Measure Z} [SFinite ν]
    {b : X → Y} {N : X → Z} {J : Y × Z → ℝ≥0∞} (hb : Measurable b)
    (hN : Measurable N) (hJ : Measurable J)
    (hlaw : μ.map (fun x => J (b x, N x)) = ((μ.map b).prod ν).map J) :
    ∫⁻ x, (∫⁻ y, J (b x, y) ∂ν) ∂μ = ∫⁻ x, J (b x, N x) ∂μ := by
  calc
    _ = ∫⁻ q, (∫⁻ y, J (q, y) ∂ν) ∂(μ.map b) :=
      (lintegral_map (hJ.lintegral_prod_right' (ν := ν)) hb).symm
    _ = ∫⁻ z, J z ∂((μ.map b).prod ν) := (lintegral_prod J hJ.aemeasurable).symm
    _ = ∫⁻ r, r ∂(((μ.map b).prod ν).map J) := (lintegral_map measurable_id hJ).symm
    _ = _ := by
      rw [← hlaw]
      exact lintegral_map measurable_id (hJ.comp (hb.prodMk hN))

/-- Internal (#98; J11/E). The conditional absolute moment of the first forecast is its
fixed-history moment against the two fresh component laws. -/
theorem firstForecast_condLExp_eq_component_integral_internal {W : Ω → ℝ → TestDual Noise}
    [IsProbabilityMeasure P]
    (hW : IsCylindricalWiener 𝓕 P W) (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R)
    (m : ℕ) (p : ℝ)
    {K : Ω × TestedWienerPath Conn × TestedWienerPath V → ℝ}
    (hK : Measurable[(R.H D k W (m + 1)).prod inferInstance, borel ℝ] K)
    (hEq : R.firstForecast D k W (m + 2) =ᵐ[P] fun x => K (x,
      testedConnectionPath (shiftNoise W (R.plannedMidpoint D k m)) x,
      testedHiggsPath (shiftNoise W (R.t m)) x)) :
    condLExp (R.H D k W (m + 1)) P (absMomentIntegrand p (R.firstForecast D k W (m + 2)))
      =ᵐ[P] fun x => ∫⁻ y, ENNReal.ofReal |K (x, y)| ^ p
        ∂((P.map (testedConnectionPath W)).prod (P.map (testedHiggsPath W))) := by
  let H : Set.Iic mΩ := ⟨R.H D k W (m + 1), (hRun.2.1 m).2.1⟩
  let ν := (P.map (testedConnectionPath W)).prod (P.map (testedHiggsPath W))
  let N (x : Ω) := (testedConnectionPath (shiftNoise W (R.plannedMidpoint D k m)) x,
    testedHiggsPath (shiftNoise W (R.t m)) x)
  let J (z : Ω × TestedWienerPath Conn × TestedWienerPath V) := ENNReal.ofReal |K z| ^ p
  have hJ : Measurable[H.1.prod inferInstance] J :=
    (ENNReal.continuous_rpow_const (y := p)).measurable.comp
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hK))
  obtain ⟨hc, hz⟩ := measurable_forecast_component_paths hW hRun.1 m
  refine (condLExp_congr_ae (mΩ := H.1) (hEq.fun_comp (fun z => ENNReal.ofReal |z| ^ p))).trans ?_
  let g (x : Ω) := ∫⁻ y, J (x, y) ∂ν
  have hg : Measurable[H.1] g := by
    let : MeasurableSpace Ω := H.1
    exact hJ.lintegral_prod_right' (ν := ν)
  have hTrim : IsFiniteMeasure (P.trim H.property) := isFiniteMeasure_trim H.property
  refine (ae_eq_condLExp H.property P (fun x => J (x, N x)) hg ?_).symm
  intro A hA
  have hd := (hRun.1.2.2.2.1 m).2.2.1
  have hLaw := @IsCylindricalWiener.map_restrict_historyKernel_partialHistory
    Ω 𝔤 V mΩ _ _ _ _ _ _ 𝓕 P W hW inferInstance (R.t m) (R.stop m)
    (clock_ne_top hRun.1 m) (plannedHalf D k ∘ R.state m) hd
    Ω ℝ≥0∞ H.1 inferInstance id (@measurable_id Ω H.1) J hJ A hA
  have hId : Measurable[mΩ, H.1] (id : Ω → Ω) := measurable_id'' H.property
  exact @lintegral_eq_of_map_kernel Ω Ω _ mΩ H.1 inferInstance
    (P.restrict A) ν inferInstance id N J hId (hc.prodMk hz) hJ hLaw

/-- Internal (#98; J11/E). Conditioning the second transfer moment on the incoming history
preserves its support on the active branch. -/
theorem secondForecast_condLExp_indicator_internal {W : Ω → ℝ → TestDual Noise}
    [IsProbabilityMeasure P]
    (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R) (m : ℕ) {p : ℝ} (hp : 0 < p) :
    condLExp (R.G m) P (absMomentIntegrand p (R.second D k W (m + 1))) =ᵐ[P]
      (R.active D k (m + 1)).indicator
        (condLExp (R.G m) P (absMomentIntegrand p (R.second D k W (m + 1)))) := by
  classical
  let A := R.active D k (m + 1)
  let F := absMomentIntegrand p (R.second D k W (m + 1))
  have hH := (hRun.2.1 m).2.1
  have hSecond : Measurable (R.second D k W (m + 1)) :=
    (hRun.2.2.2.1 m).mono hH le_rfl
  have hF : AEMeasurable F P :=
    ((ENNReal.continuous_rpow_const (y := p)).measurable.comp
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hSecond))).aemeasurable
  have hA : MeasurableSet[R.G m] A :=
    ((hRun.1.2.2.2.1 m).2.2.1 (measurableSet_singleton 0)).compl
  have hSupport : A.indicator F = F := by
    funext x
    by_cases hx : x ∈ A
    · exact indicator_of_mem hx F
    · rw [indicator_of_notMem hx]
      simp [F, absMomentIntegrand, ModifiedRun.second, show x ∉ R.active D k (m + 1) from hx,
        ENNReal.zero_rpow_of_pos hp]
  have hIndicator (f : Ω → ℝ≥0∞) : (fun x => A.indicator 1 x * f x) = A.indicator f := by
    funext x
    by_cases hx : x ∈ A <;> simp [hx]
  have hOne : Measurable[R.G m] (1 : Ω → ℝ≥0∞) := measurable_const
  have hPull := condLExp_mul_of_measurable_left (R.G.le m) (hOne.indicator hA) hF
  simpa only [hIndicator, hSupport] using hPull

/-- Internal (#98; J11/E). On the inactive branch, forecast energy is the deterministic
prepared endpoint energy regardless of the actual lifetime. -/
theorem forecastEnergy_eq_prepared_of_inactive_internal {W : Ω → ℝ → TestDual Noise}
    (hR : RunData D k χ ρ P 𝓕 W b₀ R) (m : ℕ) :
    ∀ᵐ x ∂P, x ∉ R.active D k (m + 1) →
      let d := D.base.plan (R.state m x)
      let z := plannedSplit d (R.TNN (m + 1) x)
      R.XstarENN D k W (m + 1) x = covEnergy S (rOf ϰ) k.γ₁ 3 z.Aplus z.Hplus := by
  filter_upwards [hR.2.2.2.2 m] with x hx hInactive
  have hZero : plannedHalf D k (R.runInput W m x).1 = 0 := not_ne_iff.mp hInactive
  have hWindow := hx.2.2.2.2.2.1
  have hTransfer : D.transfer (R.runInput W m x) = 0 := hWindow.2.1 (by simp [hZero])
  simp [ModifiedRun.XstarENN, ModifiedRun.plannedPlus, ModifiedRun.plannedHiggs, plannedSplit,
    ModifiedRun.T, hTransfer]

private theorem forecastSpatialNorm_le {E : Type*} [NormedAddCommGroup E]
    {f : Torus2 → E} (hf : Continuous f) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) :
    eLpNorm f q volume ≤
      ENNReal.ofReal (max 1 ((volume : Measure Torus2) univ).toReal * M) := by
  let v := (volume : Measure Torus2) univ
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

/-- Internal (#98; J11/E). Pointwise endpoint budgets bound the forecast energy. -/
theorem preparedForecastEnergy_le_internal (S : YMHSetting n 𝔤 V)
    {γ r t M : ℝ} {A : Torus2 → Conn} {Φ : Torus2 → V} (hM : 0 < M)
    (ht : t ∈ Ioc 0 1) (hγ : γ ∈ Icc 0 5) (hr : 1 ≤ r)
    (hF : Continuous (fun x => curvature S A x 0 1)) (hΦ : Continuous Φ)
    (hFt : ∀ x, ‖curvature S A x 0 1‖ ≤ M * t ^ (-2 : ℝ))
    (hΦt : ∀ x, ‖Φ x‖ ≤ M * t ^ (-2 : ℝ)) :
    let N := max 1 ((volume : Measure Torus2) univ).toReal * M
    covEnergy S r γ 3 A Φ ≤
      ENNReal.ofReal ((N ^ 2 + N ^ γ + N ^ (3 : ℝ) + 10) * t ^ (-10 : ℝ)) := by
  intro N
  have hN : 0 < N := mul_pos (zero_lt_one.trans_le (le_max_left _ _)) hM
  have hL {Y : ℝ≥0∞} {q : ℝ} (hq : q ∈ Icc 0 5)
      (hY : Y ≤ ENNReal.ofReal (N * t ^ (-2 : ℝ))) :
      Y ^ q ≤ ENNReal.ofReal (N ^ q * t ^ (-10 : ℝ)) := by
    refine (ENNReal.rpow_le_rpow hY hq.1).trans ?_
    rw [ENNReal.ofReal_rpow_of_pos (mul_pos hN (Real.rpow_pos_of_pos ht.1 _)),
      Real.mul_rpow hN.le (Real.rpow_nonneg ht.1.le _), ← Real.rpow_mul ht.1.le]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith [hq.2])) (by positivity))
  have hF₂ := forecastSpatialNorm_le hF (by norm_num : (1 : ℝ≥0∞) ≤ 2) hFt
  rw [← eLpNorm_norm _ hF.aestronglyMeasurable] at hF₂
  simp_rw [← twoFormNorm_curvature_eq_norm S A] at hF₂
  have hΦ₄ := forecastSpatialNorm_le hΦ (by norm_num : (1 : ℝ≥0∞) ≤ 4) hΦt
  have hq : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr
  have hΦᵣ := forecastSpatialNorm_le hΦ hq hΦt
  have hTen : (10 : ℝ≥0∞) ≤ ENNReal.ofReal (10 * t ^ (-10 : ℝ)) := by
    rw [← ENNReal.ofReal_ofNat]
    apply ENNReal.ofReal_le_ofReal
    have hu := Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (show (-10 : ℝ) ≤ 0 by norm_num)
    rw [Real.rpow_zero] at hu
    linarith
  unfold covEnergy
  rw [← ENNReal.rpow_two]
  simp only [← mul_assoc] at hF₂ hΦ₄ hΦᵣ
  refine (add_le_add (add_le_add (add_le_add (hL (by norm_num) hF₂) (hL hγ hΦ₄))
    (hL (by norm_num) hΦᵣ)) hTen).trans ?_
  have ht₀ : 0 ≤ t ^ (-10 : ℝ) := Real.rpow_nonneg ht.1.le _
  have hTerm (q : ℝ) : 0 ≤ N ^ q * t ^ (-10 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hN.le _) ht₀
  rw [← ENNReal.ofReal_add (hTerm 2) (hTerm γ),
    ← ENNReal.ofReal_add (add_nonneg (hTerm 2) (hTerm γ)) (hTerm 3),
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg (hTerm 2) (hTerm γ)) (hTerm 3))
      (mul_nonneg (by norm_num) ht₀), Real.rpow_two]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  exact le_rfl

/-- Internal (#98; J11/E). The inactive energy row has the required moment scale
without a hypothesis on the actual lifetime. -/
theorem inactiveForecastEnergy_moment_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, ∀ᶠ γ₁ : ℝ in 𝓝[>] 4,
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ e > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {ε δ : ℝ}, ε ∈ Ioc 0 e →
      ∀ {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients}, k.γ₁ = γ₁ →
      ∀ {χ ρ Krough E}, OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E →
      ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}
        {b₀ : RestartState S ϰ a ε δ γ₀} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕},
        RunData D k χ ρ P 𝓕 W b₀ R → ∀ (m : ℕ) (p : ℝ), 0 ≤ p →
        condLExp (R.G m) P ((R.active D k (m + 1))ᶜ.indicator
          (fun x => R.XstarENN D k W (m + 1) x ^ p)) ≤ᵐ[P]
          (R.active D k (m + 1))ᶜ.indicator
            (fun x => ENNReal.ofReal (C ^ p * R.T (m + 1) x ^ (-10 * p))) := by
  filter_upwards [ordinaryForecastEndpoint_internal_thm S] with C₀ hEndpoint
  filter_upwards [hEndpoint] with γ₀ hEndpoint
  filter_upwards [hEndpoint] with γ₁ hEndpoint
  filter_upwards [hEndpoint] with a hEndpoint
  filter_upwards [hEndpoint] with ϰ hEndpoint
  obtain ⟨_, _, _, hr, hExponent, hγ, _, e, he, M, hM, hEndpoint⟩ := hEndpoint
  let N := max 1 ((volume : Measure Torus2) univ).toReal * M
  let C := N ^ 2 + N ^ γ₁ + N ^ (3 : ℝ) + 10
  have hN : 0 < N := mul_pos (zero_lt_one.trans_le (le_max_left _ _)) hM
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨min e 1, lt_min he zero_lt_one, C, hC, ?_⟩
  intro ε δ hε D k hk χ ρ Krough E hOrd Ω mΩ P hProb 𝓕 W b₀ R hRun m p hp
  let A := (R.active D k (m + 1))ᶜ
  let g (x : Ω) := ENNReal.ofReal (C ^ p * R.T (m + 1) x ^ (-10 * p))
  have hA : MeasurableSet[R.G m] A :=
    ((hRun.2.2.2.1 m).2.2.1 (measurableSet_singleton 0)).compl.compl
  have hDur : Measurable[R.G m] (R.TNN (m + 1)) := (hRun.2.2.2.1 m).2.1
  have hG : Measurable[R.G m] g := by
    let : MeasurableSpace Ω := R.G m
    have hPow : Measurable fun t : ℝ≥0 => (t : ℝ) ^ (-10 * p) :=
      measurable_coe_nnreal_real.pow_const (-10 * p)
    exact ENNReal.measurable_ofReal.comp (measurable_const.mul (hPow.comp hDur))
  have hMain : A.indicator (fun x => R.XstarENN D k W (m + 1) x ^ p) ≤ᵐ[P] A.indicator g := by
    filter_upwards [hRun.2.2.2.2 m, forecastEnergy_eq_prepared_of_inactive_internal hRun m]
      with x hx hId
    by_cases h : x ∈ A
    · rw [indicator_of_mem h, indicator_of_mem h, hId h]
      let T := R.TNN (m + 1) x
      let b := R.state m x
      let d := D.base.plan b
      have hT : 0 < T := hx.1.trans_le hx.2.1
      have hTε : (T : ℝ) ≤ ε := by
        rw [show T = stateCap S ϰ a ε δ γ₀ b from rfl, stateCap, capOf,
          Real.coe_toNNReal _ ENNReal.toReal_nonneg]
        exact AdmissibleRestart.restartHorizon_le_eps S δ (rOf ϰ) γ₀ b.val.2 hε.1.le _ _
      have ht : (T : ℝ) ∈ Ioc 0 1 :=
        ⟨NNReal.coe_pos.mpr hT, hTε.trans (hε.2.trans (min_le_right _ _))⟩
      obtain ⟨hPrep, hSlab, _⟩ := hOrd.2.2.2.1 b
      obtain ⟨hSmoothA, hSmoothH, hCurv, hHiggs⟩ :=
        hEndpoint hT (hTε.trans (hε.2.trans (min_le_left _ _))) hPrep.1 hSlab
      have hBase := preparedForecastEnergy_le_internal S (r := rOf ϰ) hM ht
        (show γ₁ ∈ Icc 0 5 from ⟨by linarith [hγ.1], hγ.2.le⟩) (by linarith)
        (continuous_curvature_zero_one S (hSmoothA.of_le (by simp)))
        (continuous_of_continuous_comp_torusProj hSmoothH.continuous)
        (fun y => by simpa only [twoFormNorm_curvature_eq_norm] using hCurv y)
        (fun y => (hHiggs y).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith)) hM.le))
      change covEnergy S (rOf ϰ) k.γ₁ 3 (plannedSplit d T).Aplus (plannedSplit d T).Hplus ^ p ≤ g x
      rw [hk]
      refine (ENNReal.rpow_le_rpow hBase hp).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_pos (mul_pos hC (Real.rpow_pos_of_pos ht.1 _)),
        Real.mul_rpow hC.le (Real.rpow_nonneg ht.1.le _), ← Real.rpow_mul ht.1.le]
      rfl
    · simp only [indicator_of_notMem h, le_rfl]
  exact (condLExp_mono hMain).trans_eq (EventuallyEq.of_eq
    (condLExp_eq_self (R.G.le m) P (hG.indicator hA)))

/-- Internal (#98; J11/E). On a fixed rough slab, the full-window limit propagated from
the midpoint has the pointwise Gaussian moment of the first-half kernel row. -/
theorem midpointTransfer_pointMoments_internal (S : YMHSetting n 𝔤 V) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise},
      IsCylindricalWiener 𝓕 P W →
      ∀ {ϰ T C₀ : ℝ}, 0 < kappaOf ϰ → kappaOf ϰ < 1 → T ∈ Ioc 0 (1 / 128) →
        2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ →
      ∀ {A₀ : TestDual Conn} {B : ℝ → Torus2 → Conn}
        {q : ℝ → Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn}
        {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
        IsInitialClassFlow S (kappaOf ϰ) T A₀ B → IsCovHeatKernelCurv S S.bracket T B q →
        IsCovHeatKernel (higgsAct S) T B p →
        lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
        ∀ {χ ρ : ℝ → ℝ}, χ ∈ dyadicCutoffClass → ρ ∈ mollifierClass →
        ∀ (U : Ω → ℝ → TestDual Conn) (Z : Ω → ℝ → TestDual V)
          (v : Ω → ℝ → Torus2 → Conn),
          (∀ᵐ sample ∂P, IsLinearLimit ϰ T χ ρ q p (W sample) (U sample) (Z sample) ∧
            IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) (T - T / 2)
              (fun t => B (T / 2 + t)) (U sample (T / 2)) (v sample)) →
          ∀ (x : Torus2) (r : ℝ), 2 ≤ r →
            eLpNorm (fun sample => v sample (T - T / 2) x) (ENNReal.ofReal r) P ≤
              ENNReal.ofReal (Real.sqrt ((r + 2) * (Module.finrank ℝ Conn : ℝ) *
                (T ^ (-deltaLossOf ϰ) * Real.sqrt C) ^ 2)) := by
  obtain ⟨C, hC, hRows⟩ := exists_const_memLp_and_eLpNorm_row_curv_bracket_le
    (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨C, hC, ?_⟩
  intro Ω mΩ P hProb 𝓕 W hW ϰ T C₀ hκ hκ₁ hT hC₀ A₀ B q p hB hq hp hLoss
    χ ρ hχ hρ U Z v hv x r hr
  let b := T / 2
  have hb : 0 < b := half_pos hT.1
  have hbT : b < T := half_lt_self hT.1
  have hShort : b ≤ 1 / 128 := hbT.le.trans hT.2
  have hLag : T - 0 ≤ 2 := by linarith [hT.2]
  have hκ₂ : kappaOf ϰ ≤ 2 := hκ₁.le.trans (by norm_num)
  have hMid : ∀ᵐ sample ∂P, ∃ F G,
      IsLinearLimit ϰ b χ ρ q p (W sample) F G ∧ U sample b = F b := by
    filter_upwards [hv] with sample hs
    exact ⟨U sample, Z sample, isLinearLimit_restrict_internal S hb hbT.le hT.2 hχ q p hs.1, rfl⟩
  obtain ⟨Λ, hΛ, hTests⟩ := roughJump_cutoff_endpoint_internal S hW hκ hκ₁
    ⟨hb, hShort⟩ (hB.mono_horizon hb hbT.le)
    (IsCovHeatKernelCurv.mono_horizon S S.bracket hbT.le hq)
    (IsFundamentalSolOn.mono_horizon hbT.le hp) hχ hρ (fun sample => U sample b) hMid
  have hFlow := hB.1.2.1
  have hH : twoFormL1LinfNorm (fun t => curvature S (B t)) 0 T ≠ ⊤ := by
    rw [hB.twoFormL1LinfNorm_eq_ofReal_integral_curvatureSup hκ₁]
    exact ENNReal.ofReal_ne_top
  choose F hF using fun j => exists_mem_cylindricalIntervalClosure_row_curv_bracket
    S hFlow hH hq (a := 0) (b := b) (τ := T) le_rfl hb hbT le_rfl hLag x j
  have hK : ContDiff ℝ (⊤ : ℕ∞) ((fun y => q b y T x) ∘ torusProj) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    exact hq.1.comp_contDiff (contDiff_const.prodMk
      (contDiff_id.prodMk (contDiff_const (c := (T, ξ))))) (fun _ => ⟨hb, hbT, le_rfl⟩)
  have hTestRow (j : Fin (Module.finrank ℝ Conn)) :
      (F j : Lp Conn 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        spatialTestedRow q b (fun y => (q b y T x).adjoint (stdOrthonormalBasis ℝ Conn j)) :=
    (hF j).trans (spatialTestedRow_adjoint_terminalSlice_ae_eq_rowOn S hFlow hq hbT le_rfl x j).symm
  have hPair := hW.noiseConn.ae_pairKernel_eq_sum_cylindricalIntegration_of_tested
    hK hΛ hTests F hTestRow
  have hShift : IsYMFlowOn S (Icc 0 (T - b)) (fun t => B (b + t)) :=
    (hFlow.comp_const_add b).mono fun t ht =>
      show b + t ∈ Ioc 0 T from ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hEq : (fun sample => v sample (T - b) x) =ᵐ[P] hW.noiseConn.cylindricalVectorIntegral F := by
    filter_upwards [hv, hPair] with sample hs hPairSample
    have hProp := lollipop_propagation_eq_pairKernel hShift hq hb (show b + (T - b) ≤ T by linarith)
      hκ hκ₂ hs.2 (show T - b ∈ Ioc 0 (T - b) from ⟨sub_pos.mpr hbT, le_rfl⟩) x
    rw [show b + (T - b) = T by ring] at hProp
    exact hProp.trans hPairSample
  rw [eLpNorm_congr_ae hEq]
  apply hW.noiseConn.eLpNorm_cylindricalVectorIntegral_le_of_cutoffRows F hr
  intro j
  have hRow := (hRows S hFlow hH hq (a := 0) (b := b) (τ := T)
    le_rfl hb.le hbT le_rfl hLag x j).2.2
  rw [sub_zero, show T - b = b by dsimp [b]; ring, div_self hb.ne', mul_one] at hRow
  have hG : lollipopRowGronwallFactor S B T ≤ T ^ (-deltaLossOf ϰ) := by
    have hCoef : 0 ≤ 2 * ‖S.bracket.toContinuousBilinearMap‖ := by positivity
    have hExp := ofReal_exp_curvature01_le_gronwallFactor S B hCoef hT.1.le
    have hExp' := hExp.trans (gronwallFactor_mono_const hC₀ (fun t => curvature S (B t)) 0 T)
    have hLe := hExp'.trans ((gronwallFactor_le_gronwallPertLoss S C₀ T B 10).trans
      ((AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ T B).trans hLoss))
    exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hT.1.le _)).mp hLe
  have hNonneg : 0 ≤ lollipopRowGronwallFactor S B T * Real.sqrt C :=
    mul_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.rpow_nonneg hT.1.le _) (Real.sqrt_nonneg _))).mpr
  change ‖(F j : Lp Conn 2 (volume : Measure (ℝ × Torus2)))‖ ≤ _
  rw [Lp.norm_def, eLpNorm_congr_ae (hF j)]
  exact (ENNReal.toReal_le_of_le_ofReal hNonneg hRow).trans
    (mul_le_mul_of_nonneg_right hG (Real.sqrt_nonneg C))

end YangMillsGlobal.Modified

end
