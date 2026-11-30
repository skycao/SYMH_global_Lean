/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.ModifiedFirstFluctuationsTwo

import YangMillsGlobal.Global.ModifiedCompletedKernels
import YangMillsGlobal.Global.ModifiedFirstMean
import YangMillsGlobal.Global.ModifiedFirstMeanTwo
import YangMillsGlobal.Global.ModifiedForecastMomentsFour
import YangMillsGlobal.Global.ModifiedRareErrors
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Global.AdmissibleRestartSmallness
import YangMillsGlobal.Global.OrdinaryForecastMajorantFour
import YangMillsGlobal.Global.OrdinaryRoughJump
import YangMillsGlobal.Global.RestartEndpoints
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.Noise.PartialHistory
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.SmoothData.TimeScaleEstimates
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.CovariantIntegral
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.GlobalSmooth
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureGradientBound
import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Centered first forecast along the modified run -/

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
local notation "Paths" => TestedWienerPath Conn × TestedWienerPath V

section RunKernels

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  {D : ModifiedData S ϰ a ε δ γ₀}
  {k : Coefficients} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}

omit [IsProbabilityMeasure P] in
private theorem firstFluctuation_run_kernel {W : Ω → ℝ → TestDual Noise}
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hγ : 4 < k.γ₁) (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N)
    (hPartial : PartialData D k P 𝓕 W R) (m : ℕ)
    (u : Ω × Paths → TestedWienerPath Conn) (z : Ω × Paths → TestedWienerPath V)
    (hu : Measurable[(R.H D k W (m + 1)).prod inferInstance] u)
    (hz : Measurable[(R.H D k W (m + 1)).prod inferInstance] z) :
    ∃ Y : Ω × Paths → ℝ,
      Measurable[(R.H D k W (m + 1)).prod inferInstance] Y ∧
      ∀ᵐ x ∂P, ∀ w (Hp Z : TestDual V) (U : TestDual Conn) (v : TransferRows 𝔤 V),
        let t := R.T₂ D k W (m + 1) x
        let B := R.forecastFlow (m + 1) x
        let H := R.plannedHiggs D (m + 1) x
        IsRepresentedBy Hp H → IsTransfer S (kappaOf ϰ) t B Hp U Z v →
        (∀ φ e, u (x, w) (0, φ, e) = inner ℝ (U φ) e) →
        (∀ φ e, z (x, w) (0, φ, e) = inner ℝ (Z φ) e) →
        Y (x, w) = iterationTerms S k.γ₁ k.Kmid t B H v := by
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
  obtain ⟨Y, _, hY, _, hId⟩ := firstForecast_measurable_of_endpointTests_internal S
    hκ hκ₁ hγ t' (hTm.coe_nnreal_real.comp hProj) (fun p => p.1.property.1)
    B' hB' hB'm H' hH'm (u ∘ ι) (z ∘ ι) (hu.comp hι.measurable) (hz.comp hι.measurable)
  obtain ⟨Y', hY', hEqY⟩ := hι.exists_measurable_extend hY (fun _ => ⟨0⟩)
  let : MeasurableSpace Ω := mΩ
  refine ⟨Y', hY', ?_⟩
  filter_upwards [hGood] with x hx
  intro w Hp Z U v t B H hRep hv hU hZ
  let p : G × Paths := (⟨x, hx⟩, w)
  exact (congrFun hEqY p).trans (hId p Hp Z U v hRep hv hU hZ).1

private theorem firstFluctuation_fixed_paths {W : Ω → ℝ → TestDual Noise}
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
private theorem firstFluctuation_window_limits {W : Ω → ℝ → TestDual Noise}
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
private theorem firstFluctuation_exists_rows {W : Ω → ℝ → TestDual Noise}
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

private theorem firstFluctuation_endpoint_curvature (S : YMHSetting n 𝔤 V)
    {C₀ ϰ t : ℝ} (hC₀ : 0 ≤ C₀) (hα₀ : 0 ≤ deltaLossOf ϰ) (ht : t ∈ Ioc 0 1)
    {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Icc 0 t) B)
    (hOut : lossFactor S C₀ ϰ t B ≤ ENNReal.ofReal (t ^ (-deltaLossOf ϰ)))
    (hDiss : (∫ r in (0 : ℝ)..t, ∫ x, ‖covDivCurvature S (B r) x‖ ^ 2) ≤
      (2 * (2 * deltaLossOf ϰ))⁻¹ * t ^ (-1 - 2 * deltaLossOf ϰ)) :
    let α := deltaLossOf ϰ
    let F := curvature S (B t)
    let N := (1 + 2 * ‖S.bracket.toContinuousBilinearMap‖) *
      Real.sqrt ((2 * (2 * α))⁻¹)
    eLpNorm (fun x => F x 0 1) ⊤ volume ≤ ENNReal.ofReal (t ^ (-1 - α)) ∧
      (∫⁻ x, ∑ i : Fin 2, ENNReal.ofReal
        (twoFormNorm (covDTwoForm S.bracket (B t) i F x)) ^ 2) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (N * t ^ (-1 - 2 * α)) := by
  intro α F N
  have ht₀ := ht.1
  let Q := curvNorm S B (fun r => curvature S (B r)) 0 t 0
  have hQ : Q ≤ ENNReal.ofReal (t ^ (-α)) := by
    calc
      Q ≤ 1 + Q := le_add_self
      _ ≤ 1 + curvNorm S B (fun r => curvature S (B r)) 0 t 2 :=
        add_le_add_right (curvNorm_mono_k S B _ 0 t (Nat.zero_le 2)) 1
      _ ≤ gronwallPertLoss S C₀ t B 1 := by
        rw [gronwallPertLoss, pow_one]
        exact le_mul_of_one_le_left' (one_le_gronwallFactor hC₀ _ _ _)
      _ ≤ _ := (gronwallPertLoss_mono_k S C₀ t B (show 1 ≤ 10 by decide)).trans
        ((AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ t B).trans hOut)
  have hQreal : Q.toReal ≤ t ^ (-α) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hQ).trans_eq
      (ENNReal.toReal_ofReal (Real.rpow_nonneg ht.1.le _))
  constructor
  · have hBt : ContDiff ℝ 1 (B t ∘ torusProj) :=
      (contDiff_torusLift_slice hB.1 ⟨ht₀.le, le_rfl⟩).of_le (by simp)
    rw [eLpNorm_exponent_top (continuous_curvature_zero_one S hBt).aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards with x
    rw [← twoFormNorm_curvature_eq_norm]
    apply (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg ht.1.le _)).mp
    calc
      _ ≤ ⨆ y, ENNReal.ofReal (twoFormNorm (F y)) := le_iSup _ x
      _ ≤ ENNReal.ofReal t⁻¹ * ENNReal.ofReal (t ^ (-α)) :=
        (iSup_twoFormNorm_curvature_le_inv_mul_curvNorm S (hB.mono Ioc_subset_Icc_self)
          ⟨ht.1, le_rfl⟩).trans (mul_le_mul' le_rfl hQ)
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_neg_one,
        ← Real.rpow_add ht.1, sub_eq_add_neg]
  let E (r : ℝ) := ∫ x, ‖covDivCurvature S (B r) x‖ ^ 2
  have hE : Integrable (fun x => ‖covDivCurvature S (B t) x‖ ^ 2) :=
    ((hB.continuous_energy_densities S ht.1).2.comp
      (continuous_const.prodMk continuous_id : Continuous (fun x : Torus2 =>
        ((⟨t, ht.1.le, le_rfl⟩ : Icc 0 t), x)))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hEq (x : Torus2) : (∑ i : Fin 2, ENNReal.ofReal
        (twoFormNorm (covDTwoForm S.bracket (B t) i F x)) ^ 2) =
      ENNReal.ofReal (‖covDivCurvature S (B t) x‖ ^ 2) := by
    rw [Proofs.norm_covDivCurvature_eq_norm_covariantGradient_curvature01,
      PiLp.norm_sq_eq_of_L2, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    apply Finset.sum_congr rfl
    intro i _
    rw [twoFormNorm_covDTwoForm_curvature_eq_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    rfl
  simp_rw [hEq]
  rw [← ofReal_sqrt_integral_eq_lintegral_rpow_half hE (ae_of_all _ fun _ => sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hGrad : Real.sqrt t * Real.sqrt (E t) ≤
      (1 + 2 * ‖S.bracket.toContinuousBilinearMap‖ * Q.toReal) *
        Real.sqrt (∫ r in (0 : ℝ)..t, E r) := by
    rw [← Real.sqrt_mul ht.1.le]
    simpa only [E, Q, ← Proofs.norm_covDivCurvature_eq_norm_covariantGradient_curvature01]
      using sqrt_time_mul_curvatureGradient_energy_le_curvNorm S ht.1 hB
  have hα : 0 ≤ α := hα₀
  have htp : 1 ≤ t ^ (-α) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2 (by linarith)
  have hLoss : 1 + 2 * ‖S.bracket.toContinuousBilinearMap‖ * Q.toReal ≤
      (1 + 2 * ‖S.bracket.toContinuousBilinearMap‖) * t ^ (-α) := by
    rw [add_mul, one_mul]
    exact add_le_add htp (mul_le_mul_of_nonneg_left hQreal (by positivity))
  have hSqrt : 0 < Real.sqrt t := Real.sqrt_pos.2 ht.1
  apply (mul_le_mul_iff_right₀ hSqrt).mp
  have hBound := (hGrad.trans (mul_le_mul hLoss (Real.sqrt_le_sqrt hDiss)
    (Real.sqrt_nonneg _) (by positivity)))
  refine hBound.trans_eq ?_
  rw [Real.sqrt_mul (inv_nonneg.mpr (by positivity)), Real.sqrt_eq_rpow (t ^ _),
    ← Real.rpow_mul ht.1.le, Real.sqrt_eq_rpow t]
  let c := 1 + 2 * ‖S.bracket.toContinuousBilinearMap‖
  let d := Real.sqrt ((2 * (2 * α))⁻¹)
  change c * t ^ (-α) * (d * t ^ ((-1 - 2 * α) * (1 / 2))) =
    t ^ (1 / 2 : ℝ) * (c * d * t ^ (-1 - 2 * α))
  rw [show c * t ^ (-α) * (d * t ^ ((-1 - 2 * α) * (1 / 2))) =
    c * d * (t ^ (-α) * t ^ ((-1 - 2 * α) * (1 / 2))) by ring,
    show t ^ (-(α : ℝ)) * (t ^ ((-1 - 2 * α) * (1 / 2))) =
      t ^ (1 / 2 : ℝ) * t ^ (-1 - 2 * α) by
      rw [← Real.rpow_add ht.1, ← Real.rpow_add ht.1]; congr 1; ring]
  ring

private theorem firstFluctuation_map_moments {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {P : Measure X} {N : X → Y} (hN : Measurable N) {f : Y → ℝ} (hf : Measurable f)
    {g : X → ℝ} (hEq : f ∘ N =ᵐ[P] g) (hg : Integrable g P)
    (p : ℝ) :
    Integrable f (P.map N) ∧
      (∫⁻ y, absMomentIntegrand p (fun y => f y - ∫ z, f z ∂P.map N) y ∂P.map N) =
        ∫⁻ y, absMomentIntegrand p (fun y => g y - ∫ z, g z ∂P) y ∂P := by
  refine ⟨(integrable_map_measure hf.aestronglyMeasurable hN.aemeasurable).2
    (hg.congr hEq.symm), ?_⟩
  rw [integral_map hN.aemeasurable hf.aestronglyMeasurable,
    integral_congr_ae (show (fun x => f (N x)) =ᵐ[P] g from hEq)]
  rw [lintegral_map _ hN]
  · exact lintegral_congr_ae (hEq.mono fun _ he => by
      change f (N _) = g _ at he
      simp only [absMomentIntegrand, he])
  · unfold absMomentIntegrand
    fun_prop

private theorem firstFluctuation_glued_flow (S : YMHSetting n 𝔤 V)
    {T s : ℝ} {B₀ B : ℝ → Torus2 → Conn} {A : Torus2 → Conn}
    (hB : IsSmoothYMFlowFrom S A B) :
    let Bmix (r : ℝ) := if r < T then B₀ r else B (r - T)
    IsYMFlowOn S (Icc T (s + 2)) Bmix ∧
    (∀ r ∈ Ioo s T, Bmix r = B₀ r) ∧ (∀ r ∈ Icc T (s + 2), Bmix r = B (r - T)) := by
  intro Bmix
  have hPre (r : ℝ) (hr : r ∈ Ioo s T) : Bmix r = B₀ r := ite_eq_left hr.2
  have hPost (r : ℝ) (hr : r ∈ Icc T (s + 2)) : Bmix r = B (r - T) := ite_eq_right hr.1.not_gt
  refine ⟨IsYMFlowOn.of_locally_eqOn (fun r hr => ?_), hPre, hPost⟩
  refine ⟨univ, isOpen_univ, mem_univ _, fun r => B (r - T), ?_, fun r hr => hPost r hr.1⟩
  simpa only [sub_eq_neg_add] using (hB.1.comp_const_add (-T)).mono
    (fun r (hr : r ∈ Icc T (s + 2) ∩ univ) => show 0 ≤ -T + r by linarith [hr.1.1])

private theorem firstFluctuation_connection_factors {T t α N : ℝ}
    (hT : T ∈ Ioc 0 1) (ht : t ∈ Ioc 0 1) (hα : 0 ≤ α) (hN : 0 ≤ N)
    {g g₂ D K F : ℝ≥0∞} (hg₂ : g₂ = g ^ 2)
    (hg : g ≤ ENNReal.ofReal (T ^ (-α)) * ENNReal.ofReal (t ^ (-α)))
    (hD : g₂ * D ≤ (ENNReal.ofReal (T ^ (-α)) * ENNReal.ofReal (t ^ (-α))) ^ 2)
    (hK : K ≤ ENNReal.ofReal (N * t ^ (-1 - 2 * α)))
    (hF : F ≤ ENNReal.ofReal (t ^ (-1 - α))) :
    let w := T ^ (-2 * α) * t ^ (-1 - 3 * α)
    ENNReal.ofReal t⁻¹ * g₂ * D ≤ ENNReal.ofReal w ∧
    g * K ≤ ENNReal.ofReal (N * w) ∧ g₂ * F ≤ ENNReal.ofReal w := by
  intro w
  have hT₀ := hT.1
  have ht₀ := ht.1
  have hTα : T ^ (-α) ≤ T ^ (-2 * α) :=
    Real.rpow_le_rpow_of_exponent_ge hT.1 hT.2 (by linarith)
  have hgt : (ENNReal.ofReal (T ^ (-α)) * ENNReal.ofReal (t ^ (-α))) ^ (2 : ℕ) =
      ENNReal.ofReal (T ^ (-2 * α) * t ^ (-2 * α)) := by
    rw [mul_pow, ← ENNReal.ofReal_pow (Real.rpow_nonneg hT.1.le _),
      ← ENNReal.ofReal_pow (Real.rpow_nonneg ht.1.le _),
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul_natCast hT.1.le,
      ← Real.rpow_mul_natCast ht.1.le]
    norm_num [mul_comm α, mul_neg]
  have hg₂' := (pow_le_pow_left' hg 2).trans_eq hgt
  rw [← hg₂] at hg₂'
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_assoc]
    refine (mul_le_mul_right (hD.trans_eq hgt) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_neg_one,
      mul_left_comm, ← Real.rpow_add ht.1]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith))
      (Real.rpow_nonneg hT.1.le _))
  · refine (mul_le_mul' hg hK).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [show T ^ (-α) * t ^ (-α) * (N * t ^ (-1 - 2 * α)) =
      N * (T ^ (-α) * (t ^ (-α) * t ^ (-1 - 2 * α))) by ring,
      ← Real.rpow_add ht.1, show -α + (-1 - 2 * α) = -1 - 3 * α by ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hTα (Real.rpow_nonneg ht.1.le _)) hN
  · refine (mul_le_mul' hg₂' hF).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.rpow_add ht.1,
      show -2 * α + (-1 - α) = -1 - 3 * α by ring]

private theorem firstFluctuation_scale_connection {L D T t s J α κ : ℝ}
    (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hT : T ∈ Ioc 0 1) (ht : t ∈ Ioc 0 1) (hs : 0 ≤ s) (hsT : s ≤ T)
    (hJ : 0 ≤ J) (hAdj : T ≤ J * t ^ (1 / 10 : ℝ))
    (hα : α ≤ 1 / 1000) (hκ : κ ≤ 1 / 1000) {v w : ℝ≥0∞}
    (hv : v ≤ ENNReal.ofReal (L * (T - s) ^ (1 / 2 : ℝ)) * w)
    (hw : w ≤ ENNReal.ofReal (D * (T ^ (-2 * α) * t ^ (-1 - 3 * α)))) :
    v ≤ ENNReal.ofReal ((L * D * J ^ (1 / 4 : ℝ)) * t ^ (-1 + 2 * κ)) := by
  have hLag := sub_nonneg.mpr hsT
  refine hv.trans ((mul_le_mul_right hw _).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (L * D) * ((T - s) ^ (1 / 2 : ℝ) * T ^ (-2 * α) * t ^ (-1 - 3 * α)) := by ring
    _ ≤ (L * D) * (J ^ (1 / 4 : ℝ) * t ^ (-1 + 2 * κ)) :=
      mul_le_mul_of_nonneg_left
        (firstFluctuation_connection_time_budget hT ht hs hsT hJ hAdj hα hκ)
        (mul_nonneg hL hD)
    _ = _ := by ring

private theorem firstFluctuation_higgs_cap_four (S : YMHSetting n 𝔤 V)
    {ε δ r γ₀ t : ℝ} (hγ₀ : 0 < γ₀) (hr : 4 ≤ r) (ht : 0 < t)
    {A : Torus2 → Conn} {H : Torus2 → V} {L : ℕ} (hH : Continuous H)
    (hCap : t ≤ (capOf S ε δ r γ₀ A H L : ℝ)) :
    let D := max 1 (volume (univ : Set Torus2)).toReal
    eLpNorm H 4 volume ≤ ENNReal.ofReal (D * t ^ (-γ₀⁻¹)) := by
  intro F
  let V₀ : ℝ≥0∞ := (volume : Measure Torus2) univ
  have hR : eLpNorm H (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (t ^ (-γ₀⁻¹)) :=
    AdmissibleRestart.eLpNorm_le_of_le_timeScale1 S hγ₀ ht
      (hCap.trans (forecast_cap_timeScale1_internal S A H L))
  have hVR : V₀ ^ (1 / (4 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal r).toReal) ≤ ENNReal.ofReal F := by
    have hr' : 0 < r := by linarith
    have h₀ : 0 ≤ (1 / 4 : ℝ) - 1 / r :=
      sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hr)
    have h₁ : (1 / 4 : ℝ) - 1 / r ≤ 1 := by linarith [one_div_nonneg.mpr hr'.le]
    rw [ENNReal.toReal_ofReal hr'.le, ENNReal.toReal_ofNat]
    refine (ENNReal.rpow_le_rpow (le_max_right 1 V₀) h₀).trans ?_
    change max 1 V₀ ^ (1 / 4 - 1 / r) ≤ ENNReal.ofReal (max 1 V₀.toReal)
    rw [ENNReal.ofReal_max, ENNReal.ofReal_one, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_le
      (le_max_left 1 V₀) h₁
  have hq : (4 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hr
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hH.aestronglyMeasurable).trans ?_
  exact (mul_le_mul' hR hVR).trans_eq (by rw [mul_comm, ENNReal.ofReal_mul
    (zero_le_one.trans (le_max_left 1 _))])

private theorem firstFluctuation_scale_higgs {P : Measure Ω} [IsProbabilityMeasure P]
    {T t κ γ₀ γ₁ b K M D q : ℝ} (hT : T ∈ Ioc 0 1) (ht : t ∈ Ioc 0 1)
    (hγ₀ : 0 < γ₀) (hγ₁ : 4 < γ₁) (hγ : γ₁ - 2 ≤ γ₀ * (1 - 2 * κ))
    (hb : b ≤ 1 / 2) (hK : 0 ≤ K) (hM : 0 ≤ M) (hD : 0 ≤ D) (hq : 2 ≤ q)
    {X : Ω → ℝ} {Q : ℝ≥0∞} (hQ : Q ≤ ENNReal.ofReal (D * t ^ (-γ₀⁻¹)))
    (hX : MemLp X (ENNReal.ofReal q) P ∧
      eLpNorm X (ENNReal.ofReal q) P ≤ ENNReal.ofReal
        (Real.sqrt (q + 2) * Real.sqrt T * (M * T ^ (-b))) * Q ^ (2 : ℕ)) :
    let F x := K * Q.toReal ^ (γ₁ - 4) * |X x|
    Integrable F P ∧ eLpNorm (fun x => F x - ∫ y, F y ∂P) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (((2 * Real.sqrt (q + 2)) * K * M * D ^ (γ₁ - 2)) * t ^ (-1 + 2 * κ)) := by
  intro F
  have hT₀ := hT.1
  have ht₀ := ht.1
  have hAbs := continuous_abs.comp_aestronglyMeasurable hX.1.aestronglyMeasurable
  have hQfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hQ
  have hQ' := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hQ).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
  let m := K * Q.toReal ^ (γ₁ - 4)
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  have hF : eLpNorm F (ENNReal.ofReal q) P ≤ ENNReal.ofReal
      (Real.sqrt (q + 2) * (K * M * D ^ (γ₁ - 2) * t ^ (-1 + 2 * κ))) := by
    change eLpNorm (m • (fun x => |X x|)) (ENNReal.ofReal q) P ≤ _
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hm]
    have he : eLpNorm (fun x => |X x|) (ENNReal.ofReal q) P = eLpNorm X (ENNReal.ofReal q) P :=
      eLpNorm_congr_norm_ae hAbs hX.1.aestronglyMeasurable (Eventually.of_forall fun x => by simp)
    rw [he]
    refine (mul_le_mul_right hX.2 _).trans ?_
    rw [← ENNReal.ofReal_toReal hQfin, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hm]
    apply ENNReal.ofReal_le_ofReal
    rw [show m * ((Real.sqrt (q + 2) * Real.sqrt T * (M * T ^ (-b))) * Q.toReal ^ (2 : ℕ)) =
      Real.sqrt (q + 2) * (m * T ^ (1 / 2 : ℝ) * (M * T ^ (-b) * Q.toReal ^ (2 : ℕ))) by
        rw [Real.sqrt_eq_rpow T]; ring]
    exact mul_le_mul_of_nonneg_left
      (firstFluctuation_higgs_time_budget hT ht hγ₀ hγ₁ hγ hb hK hM
        ENNReal.toReal_nonneg hD hQ') (Real.sqrt_nonneg _)
  obtain ⟨hI, hCenter⟩ := firstFluctuation_center_real (hAbs.const_mul m)
    (show 1 ≤ q by linarith) ENNReal.ofReal_ne_top hF
  refine ⟨hI, hCenter.trans_eq ?_⟩
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

private theorem firstFluctuation_fixed_rows_internal (S : YMHSetting n 𝔤 V) :
    ForModifiedRuns.{uLaw} S (ℝ → ℕ → ℝ)
      fun _ _ _ C _ _ {_ _ _ δ _ _} [_] _ D k R P W =>
        (∀ p, 0 < C δ p) ∧ FirstFluctuationFixedAt D k R P W (C δ) := by
  intro χ hχ
  filter_upwards [firstFluctuation_connection_of_linearLimit S,
    firstForecast_incomingGeometry_uniform_internal.{uLaw} S,
    ordinaryForecastEndpoint_internal_thm S, eventually_ge_atTop (0 : ℝ)]
    with C₀ hConn hGeom hReg hC₀
  obtain ⟨C, hC, hConn⟩ := hConn
  filter_upwards [hGeom, hReg, self_mem_nhdsWithin (s := Ioi (2 : ℝ))]
    with γ₀ hGeom hReg hγ₀
  have hγ₀' : 2 < γ₀ := hγ₀
  have hγ₀p : 0 < γ₀ := by linarith
  filter_upwards [hGeom, hReg, Ioo_mem_nhdsGT (show (4 : ℝ) < min 5 (γ₀ + 2) from
    lt_min (by norm_num) (by linarith))] with γ₁ hGeom hReg hγ₁
  have hγ₁₄ := hγ₁.1
  have hγ₁₅ := hγ₁.2.trans_le (min_le_left _ _)
  have hgap : 0 < γ₀ - (γ₁ - 2) := by linarith [hγ₁.2.trans_le (min_le_right _ _)]
  filter_upwards [hGeom, hReg] with a hGeom hReg
  filter_upwards [hGeom, hReg, exists_forecastTransfer_kernel_internal.{uLaw} S χ hχ,
    Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 1000)
      (div_pos hgap (by positivity : 0 < 2 * γ₀)))] with ϰ hGeom hReg hWin hϰ
  let α := deltaLossOf ϰ
  let κ := kappaOf ϰ
  let bH := γ₀⁻¹ + (rOf ϰ)⁻¹ + α
  obtain ⟨_, hα, _, hr, hbH, _, _, _⟩ := hReg
  obtain ⟨eG, heG, M, hM, J₀, hJ₀, hGeom⟩ := hGeom
  obtain ⟨eW, heW, hWin⟩ := hWin
  have hϰsmall := hϰ.2.trans_le (min_le_left _ _)
  have hPow (l : ℕ) (hl : l ≠ 0) : ϰ ^ l ≤ ϰ :=
    pow_le_of_le_one hϰ.1.le (by linarith) hl
  have hαsmall : α ≤ 1 / 1000 := (hPow 256 (by decide)).trans hϰsmall.le
  have hκsmall : κ ≤ 1 / 1000 := (hPow 64 (by decide)).trans hϰsmall.le
  have hκ : 0 < κ := pow_pos hϰ.1 _
  have hκ₂ : κ < 1 / 2 := hκsmall.trans_lt (by norm_num)
  have hκ₁ : κ < 1 := hκ₂.trans (by norm_num)
  have hγ : γ₁ - 2 ≤ γ₀ * (1 - 2 * κ) := by
    have hϰgap := (lt_div_iff₀ (by positivity : 0 < 2 * γ₀)).1
      (hϰ.2.trans_le (min_le_right _ _))
    have hm := mul_le_mul_of_nonneg_right (show κ ≤ ϰ from hPow 64 (by decide))
      (show 0 ≤ 2 * γ₀ by positivity)
    linarith
  obtain ⟨eL, heL, hLoss⟩ :=
    IsSmoothYMFlowFrom.exists_lossFactor_le_rpow_neg_of_le_restartHorizon S hC₀ hϰ.1 hα
  obtain ⟨Ccap, hCcap, hCap⟩ := firstFluctuation_forecastCap_lower S hγ₀'.le
    (show γ₁ ∈ Icc 0 5 from ⟨by linarith, hγ₁₅.le⟩) hr
  let J := J₀ * Ccap ^ (1 / 10 : ℝ)
  have hJ : 0 < J := mul_pos hJ₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hCcap) _)
  let N := (1 + 2 * ‖S.bracket.toContinuousBilinearMap‖) * Real.sqrt ((2 * (2 * α))⁻¹)
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  let D₄ := max 1 (volume (univ : Set Torus2)).toReal
  have hD₄ : 0 ≤ D₄ := zero_le_one.trans (le_max_left _ _)
  let e := min (10 ^ (-10 : ℤ) : ℝ) (min eG (min eL eW))
  refine ⟨1, 1, zero_lt_one, zero_lt_one, fun c₄ _ cᵣ _ Krough _ =>
    ⟨1, zero_lt_one, fun Kmid hKmid => ⟨e, ⟨lt_min (by positivity)
      (lt_min heG (lt_min heL heW.1)), min_le_left _ _⟩, ?_⟩⟩⟩
  intro ε hε
  have hKmid₀ : 0 ≤ Kmid := zero_le_one.trans hKmid
  have hεG : ε ∈ Ioc 0 eG := ⟨hε.1, hε.2.trans (min_le_right _ _ |>.trans (min_le_left _ _))⟩
  have hεL : ε ≤ eL := hε.2.trans (min_le_right _ _ |>.trans
    (min_le_right _ _ |>.trans (min_le_left _ _)))
  have hεW : ε ∈ Ioc 0 eW := ⟨hε.1, hε.2.trans (min_le_right _ _ |>.trans
    (min_le_right _ _ |>.trans (min_le_right _ _)))⟩
  have hεsmall : ε ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)) := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hεtiny : ε ≤ 1 / 128 := hεsmall.2.trans (by norm_num)
  have hεhalf : ε ≤ 1 / 2 := hεtiny.trans (by norm_num)
  let q (p : ℕ) : ℝ := max 2 (p : ℝ)
  let C₁ (p : ℕ) := C * q p * 1 * J ^ (1 / 4 : ℝ)
  let C₂ (p : ℕ) := C * q p * N * J ^ (1 / 4 : ℝ)
  let C₄ (p : ℕ) := (2 * Real.sqrt (q p + 2)) * Kmid * M * D₄ ^ (γ₁ - 2)
  have hq (p : ℕ) : 2 ≤ q p := le_max_left _ _
  have hC₁ (p : ℕ) : 0 < C₁ p := by dsimp only [C₁]; positivity
  have hC₂ (p : ℕ) : 0 ≤ C₂ p := by dsimp only [C₂]; positivity
  have hC₄ (p : ℕ) : 0 ≤ C₄ p := by dsimp only [C₄]; positivity
  let Cp (p : ℕ) := (C₁ p + 2 * C₂ p + 2 * C₁ p + C₄ p) ^ (p : ℝ)
  refine ⟨1, zero_lt_one, fun Cchange _ => ?_⟩
  let k : Coefficients := ⟨γ₁, c₄, cᵣ, Kmid, Cchange⟩
  refine ⟨1, zero_lt_one, fun _ => Cp, ?_⟩
  intro ρ hρ δ hδ D E hOrd Ω mΩ P hP 𝓕 hRC W hW hNull L₀ hL₀ z₀ hz₀ hA₀ hH₀ R hRun
  refine ⟨fun p => Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  obtain ⟨_, _, hWindows⟩ := hWin ρ hρ hεW hOrd
  obtain ⟨hWindows, _⟩ := hWindows hW
  have hGeom := hGeom hεG hδ.1 (show k.γ₁ = γ₁ from rfl) hOrd hRun.1 hRun.2.1
  have hAdj := firstFluctuation_adjacent_on_agreement hRun hCcap hJ₀ (hCap ⟨hε.1, hεhalf⟩)
    (fun m => (hGeom m).mono fun _ hx he => (hx he).1)
  intro m
  obtain ⟨u, z, hu, hz, hActual, hFixed⟩ :=
    firstForecast_endpointTests_internal hOrd hκ hκ₁ hεsmall hχ hρ hW hRun.1 hRun.2.1 m
  obtain ⟨Y, hY, hId⟩ :=
    firstFluctuation_run_kernel hκ hκ₁ hγ₁₄ hNull hRun.2.1 m u z hu hz
  refine ⟨J, Y, hY, ?_, ?_⟩
  · obtain ⟨_, hFore, _⟩ := hRun.2.2.2.2 m
    filter_upwards [hId, hFore, hActual] with x hx hFore hAct
    obtain ⟨Hp, hHp, hTransfer⟩ := hFore
    exact (hx _ Hp _ _ _ hHp hTransfer hAct.2.2.1 hAct.2.2.2).symm
  have hSmooth := (hRun.2.1 m).2.2.2.2.2.2.2.2.1
  filter_upwards [hId, hSmooth, hAdj m, hGeom m] with x hId hSmooth hAdj hGeom hx
  have hAdjacent := hAdj hx
  obtain ⟨_, hPoint, _⟩ := hGeom hx.1.1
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
    obtain ⟨F, Q, hF⟩ := firstFluctuation_window_limits hW hw
    exact ⟨F, U, Q, Z, hF, hw.1⟩
  have hH : Continuous H := continuous_of_continuous_comp_torusProj hSmooth.2.2.1.continuous
  have hB : IsSmoothYMFlowFrom S A B := hSmooth.2.2.2
  obtain ⟨F, U, Q, Z, v, Hp, hHp, hv⟩ := firstFluctuation_exists_rows hκ hκ₂ ht₁ hT₀ hsT hB hH hLin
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
  have htcap' := htcap
  rw [capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg] at htcap'
  have hOut := hLoss hB hε.1 hεL hεhalf ht₀ htcap'
  let Bmix (r : ℝ) := if r < T then d.B r else B (r - T)
  obtain ⟨hMix, hPre, hPost⟩ :=
    firstFluctuation_glued_flow S (T := T) (s := (s : ℝ)) (B₀ := d.B) hB
  change IsYMFlowOn S (Icc T ((s : ℝ) + 2)) Bmix at hMix
  change ∀ r ∈ Ioo (s : ℝ) T, Bmix r = d.B r at hPre
  change ∀ r ∈ Icc T ((s : ℝ) + 2), Bmix r = B (r - T) at hPost
  have hPost' (r : ℝ) (hr : r ∈ Ioc 0 t) : Bmix (T + r) = B r := by
    rw [hPost _ (show T + r ∈ Icc T ((s : ℝ) + 2) from
      ⟨by linarith [hr.1], by linarith [hr.2, hTt, htt, s.coe_nonneg]⟩), add_sub_cancel_left]
  obtain ⟨hFin, hGrowth, hGrowth'⟩ := firstFluctuation_connection_growth_internal S hC₀ ht₀
    (show (s : ℝ) ∈ Icc 0 T from ⟨s.coe_nonneg, hsT.le⟩) hPre
    hPost' (show lossFactor S C₀ ϰ T d.B ≤ _ from hSlab.2.1) hOut
  let L (y : Ω) := F y (T - s)
  obtain ⟨hX, hY', hZ', hRows⟩ := hConn hW hκ hκ₂ hTsmall htsmall s.coe_nonneg hsT
    hPr.1 hB hMix (fun r hr => (hPre r hr).symm) hPost hFin hχ hρ L (fun y => (v y).a) hWin
  have hDis := roughJump_smooth_dissipation_internal S hB ⟨hε.1.le, hεhalf.trans (by norm_num)⟩
    ht₀ (show 0 < 2 * α by positivity) htcap
  obtain ⟨hEndF, hEndD⟩ := firstFluctuation_endpoint_curvature S hC₀ hα.le ht₁
    (hB.1.mono Icc_subset_Ici_self) hOut hDis
  let Hmix r := curvature S (Bmix r)
  obtain ⟨hFX, hFY, hFZ⟩ := firstFluctuation_connection_factors hT₁ ht₁ hα.le hN
    (gronwallFactor_sq C₀ Hmix (s : ℝ) (T + t)).symm hGrowth hGrowth' hEndD hEndF
  have hHiggsRows : ∀ᵐ y ∂P, ∃ (U : ℝ → TestDual Conn) (Z : ℝ → TestDual V) (Hp : TestDual V),
      IsLinearLimit ϰ T χ ρ d.q d.p (W y) U Z ∧ IsRepresentedBy Hp H ∧
      IsCovHeatPropagation (higgsAct S) κ t B Hp (v y).hplus ∧
      IsCovHeatPropagation (higgsAct S) κ t B (Z T) (v y).hminus :=
    hv.mono fun y hy => ⟨U y, Z y, Hp, hy.2.1, hHp, hy.2.2.2⟩
  have hQcap := firstFluctuation_higgs_cap_four S hγ₀p hr ht₀ hH htcap
  let rows (y : Ω) := iterationTerms S k.γ₁ k.Kmid t B H (v y)
  have hBounds (p : ℕ) (hp : 0 < p) :
      Integrable rows P ∧ (∫⁻ y, absMomentIntegrand (p : ℝ)
        (fun y => rows y - ∫ z, rows z ∂P) y ∂P) ≤
        ENNReal.ofReal (Cp p * t ^ ((p : ℝ) * (-1 + 2 * κ))) := by
    have hqp : 0 < q p := (by norm_num : (0 : ℝ) < 2).trans_le (hq p)
    obtain ⟨hx, hy, hz⟩ := hRows (q p) (hq p)
    have hScale {D : ℝ} (hD : 0 ≤ D) {u w : ℝ≥0∞} :=
      firstFluctuation_scale_connection (L := C * q p) (α := α) (κ := κ)
        (v := u) (w := w) (mul_nonneg hC.le hqp.le) hD hT₁ ht₁ s.coe_nonneg hsT.le
        hJ.le hAdjacent hαsmall hκsmall
    have hxs := hScale (D := 1) zero_le_one hx (by simpa only [one_mul] using hFX)
    have hys := hScale hN hy hFY
    have hzs := hScale (D := 1) zero_le_one hz (by simpa only [one_mul] using hFZ)
    have hHG := firstFluctuation_higgs_gaussian_norm S hW hκ hκ₁ hTsmall ht₀ hPr.1 hB hχ hρ
      hH (mul_nonneg hM.le (Real.rpow_nonneg hT₀.le _)) hPoint (hq p) v hHiggsRows
    obtain ⟨hHI, hHS⟩ := firstFluctuation_scale_higgs (κ := κ) hT₁ ht₁ hγ₀p hγ₁₄ hγ hbH
      hKmid₀ hM.le hD₄ (hq p) hQcap hHG
    have hweighted := firstFluctuation_sum_moment hX hY' hZ' hHI hp
      (show (p : ℝ) ≤ q p by exact le_max_right _ _) (hC₁ p).le (hC₂ p)
      (hC₁ p).le (hC₄ p) (Real.rpow_nonneg ht₀.le _) hxs hys hzs hHS
    simpa only [rows, iterationTerms, k, Cp, ← Real.rpow_mul ht₀.le, mul_comm (p : ℝ)]
      using hweighted
  obtain ⟨hNmap, hLaw⟩ := firstFluctuation_fixed_paths hW s
  let Npath (y : Ω) : Paths :=
    (testedConnectionPath (shiftNoise W (fun _ => (s : WithTop ℝ≥0))) y, testedHiggsPath W y)
  have hEq : (fun y => Y (x, Npath y)) =ᵐ[P]
      fun y => iterationTerms S k.γ₁ k.Kmid t B H (v y) := by
    filter_upwards [hFixed x, hv] with y hTests hy
    obtain ⟨hu, hz⟩ := hTests (F y) (U y) (Q y) (Z y) hy.1 hy.2.1
    exact hId (Npath y) Hp (Z y T) (F y (T - s)) (v y) hHp hy.2.2 hu hz
  refine ⟨hAdjacent, ?_, ?_⟩
  · rw [← hLaw]
    exact (firstFluctuation_map_moments hNmap (hY.comp measurable_prodMk_left) hEq
      (hBounds 1 (by decide)).1 1).1
  intro p hp
  rw [← hLaw]
  obtain ⟨hInt, hMom⟩ := hBounds p hp
  exact (firstFluctuation_map_moments hNmap (hY.comp measurable_prodMk_left) hEq hInt p).2.trans_le
    hMom

/-- Internal (#98; H). The centered first forecast and its one-sided excess
satisfy the preceding-history bounds in the modified iteration. -/
theorem firstFluctuationGoal_internal_thm (S : YMHSetting n 𝔤 V) :
    firstFluctuationGoal.{uLaw, _, _} S :=
  firstFluctuationGoal_of_fixed_rows_and_rareErrors S (rareErrorsGoal_internal_thm S)
    (firstFluctuation_fixed_rows_internal S)

end YangMillsGlobal.Modified
