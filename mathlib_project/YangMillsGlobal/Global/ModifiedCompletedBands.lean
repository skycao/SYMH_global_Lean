/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.ModifiedCompletedKernels
public import YangMillsGlobal.Stochastic.CylindricalKernelCovariance
public import YangMillsGlobal.Stochastic.CylindricalScalarTimeIntegral

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.Prod
import YangMillsGlobal.Heat.RoughStartScalarLp
import YangMillsGlobal.Global.OrdinaryRoughJumpThree
import YangMillsGlobal.Global.RoughRestartMoments
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CovariantLpContraction
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvaturePropagationKernelPairing
import YangMillsGlobal.Heat.KernelCurvGeneralExistence
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.ParametrixResidualRegularity
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.ScalarClosedSourceKernel
import YangMillsGlobal.Stochastic.CylindricalHiggsLollipopRows
import YangMillsGlobal.Stochastic.CylindricalKernelLollipopRows
import YangMillsGlobal.Stochastic.CylindricalLollipopCurvatureUniform
import YangMillsGlobal.Stochastic.CylindricalTestedKernelRows
import YangMillsGlobal.Stochastic.CutoffLinearLimit
import YangMillsGlobal.Stochastic.HiggsJumpKernel
import YangMillsGlobal.Stochastic.JumpKernel
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.Stochastic.WindowFieldChaos
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantComparison
import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison
import YangMillsGlobal.Stochastic.ClosedSourceCurvatureBounds
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Gaussian lag bands for the completed modified step -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal.Modified

private theorem band_measurable_version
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

private theorem band_spatial_moment
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℝ} (hq : 0 < q)
    {X : Torus2 × Ω → E} (hX : Measurable X)
    {M : ℝ≥0∞} (hM : ∀ x, eLpNorm (fun sample => X (x, sample)) (ENNReal.ofReal q) P ≤ M) :
    let L (sample : Ω) := eLpNorm (fun y => X (y, sample)) (ENNReal.ofReal q) volume
    Measurable L ∧
      eLpNorm L (ENNReal.ofReal q) P ≤ M * volume (univ : Set Torus2) ^ q⁻¹ := by
  intro L
  have hY (sample : Ω) : Measurable (fun y => X (y, sample)) :=
    hX.comp (measurable_id.prodMk measurable_const)
  have hL (sample : Ω) : L sample = (∫⁻ y, ‖X (y, sample)‖ₑ ^ q ∂volume) ^ q⁻¹ := by
    change eLpNorm (fun y => X (y, sample)) (ENNReal.ofReal q) volume = _
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.2 hq)
      ENNReal.ofReal_ne_top (hY sample).aestronglyMeasurable, ENNReal.toReal_ofReal hq.le, one_div]
  have hSwap := (hX.comp measurable_swap).enorm.pow_const q
  have hLm : Measurable L := by
    rw [funext hL]
    exact (hSwap.lintegral_prod_right').pow_const _
  refine ⟨hLm, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.2 hq)
    ENNReal.ofReal_ne_top hLm.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le, one_div]
  have hInt : (∫⁻ sample, L sample ^ q ∂P) ≤ M ^ q * volume (univ : Set Torus2) := by
    calc
      _ = ∫⁻ sample, ∫⁻ y, ‖X (y, sample)‖ₑ ^ q ∂volume ∂P := by
        apply lintegral_congr
        intro sample
        rw [hL, ← ENNReal.rpow_mul, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one]
      _ = ∫⁻ y, ∫⁻ sample, ‖X (y, sample)‖ₑ ^ q ∂P ∂volume :=
        lintegral_lintegral_swap hSwap.aemeasurable
      _ ≤ ∫⁻ _ : Torus2, M ^ q := lintegral_mono fun y => by
        have hh := ENNReal.rpow_le_rpow (hM y) hq.le
        have hm : Measurable (fun sample => X (y, sample)) :=
          hX.comp (measurable_const.prodMk measurable_id)
        rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.2 hq)
          ENNReal.ofReal_ne_top hm.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le, one_div,
          ← ENNReal.rpow_mul, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one] at hh
      _ = _ := lintegral_const _
  simpa only [enorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hq.le),
    ← ENNReal.rpow_mul, mul_inv_cancel₀ hq.ne', ENNReal.rpow_one] using
    ENNReal.rpow_le_rpow hInt (inv_nonneg.mpr hq.le)

/-- Internal (#98; L10852–10892). A Gaussian moment on the half-band slice
and the outgoing heat kernel control the entire band. The deterministic
smoothing is used at a fixed slice before taking any spatial or time supremum. -/
theorem exists_completed_band_of_slice_moments_internal {κ : ℝ} (hκ : 0 < κ) :
    ∃ D > (0 : ℝ), ∀ {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
      [MeasurableSpace E] [BorelSpace E]
      {H R A : ℝ}, 0 < R → 2 * R ≤ H → H ≤ 1 → 0 < A →
      (f : Ω → ℝ → Torus2 → E) →
      (∀ᵐ sample ∂P, Continuous fun y => f sample (R / 2) y) →
      (∀ y, AEStronglyMeasurable (fun sample => f sample (R / 2) y) P) →
      (∀ᵐ sample ∂P, ∀ t ∈ Icc R (2 * R), ∀ x,
        ‖f sample t x‖ ≤ H ^ (-(κ / 16)) *
          ∫ y, torusHeatKernel (t - R / 2) (x - y) * ‖f sample (R / 2) y‖) →
      (∀ p ≥ (2 : ℝ), ∀ y, eLpNorm (fun sample => f sample (R / 2) y) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (A * Real.sqrt p * R ^ (-(κ / 8)))) →
      let band (sample : Ω) := ⨆ z : Icc R (2 * R) × Torus2,
        ENNReal.ofReal ((z.1 : ℝ) ^ (κ / 2) * ‖f sample z.1 z.2‖)
      AEMeasurable band P →
      ∀ p ≥ (2 : ℝ), eLpNorm band (ENNReal.ofReal p) P ≤
        ENNReal.ofReal ((D * A) * Real.sqrt p * H ^ (κ / 4)) * ENNReal.ofReal R ^ (κ / 100) := by
  obtain ⟨C, hC, hSmooth⟩ := exists_integral_torusHeatKernel_smul_norm_le_rpow
  let v := max (volume (univ : Set Torus2)).toReal 1
  have hv : 1 ≤ v := le_max_right _ _
  let q₀ := 64 / κ
  have hq₀ : 0 ≤ q₀ := by dsimp only [q₀]; positivity
  refine ⟨2 * C * (2 : ℝ) ^ (κ / 2) * v * Real.sqrt (1 + q₀), by positivity, ?_⟩
  intro Ω E mΩ P hP _ _ _ _ _ _ H R A hR hRH hH hA f hc hm hProp hPt band hBand p hp
  have hH₀ : 0 < H := (by positivity : 0 < 2 * R).trans_le hRH
  have hR₁ : R ≤ 1 := by linarith
  have hp₀ : 0 < p := by linarith
  let q := max p q₀
  have hpq : p ≤ q := le_max_left _ _
  have hq₂ := hp.trans hpq
  have hq₁ : 1 ≤ q := one_le_two.trans hq₂
  have hq : 0 < q := zero_lt_one.trans_le hq₁
  have hqInv : q⁻¹ ≤ κ / 64 := by
    rw [inv_le_iff_one_le_mul₀ hq]
    have hh := (div_le_iff₀ hκ).mp (le_max_right p q₀)
    dsimp only [q₀] at hh
    linarith only [hh]
  obtain ⟨X, hX, hXc, hXe⟩ := band_measurable_version hc hm
  let L (sample : Ω) := eLpNorm (fun y => X (y, sample)) (ENNReal.ofReal q) volume
  obtain ⟨hL, hLp⟩ := band_spatial_moment hq hX (fun y => by
    rw [eLpNorm_congr_ae (hXe.mono fun sample h => h y)]
    exact hPt q hq₂ y)
  have hvle : volume (univ : Set Torus2) ^ q⁻¹ ≤ ENNReal.ofReal v := by
    have hVol : volume (univ : Set Torus2) ≤ ENNReal.ofReal v := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top volume univ)]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    refine (ENNReal.rpow_le_rpow hVol (inv_nonneg.mpr hq.le)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans hv) (inv_nonneg.mpr hq.le)]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hv
        ((inv_le_one₀ hq).2 hq₁))
  let B := (2 * C * (2 : ℝ) ^ (κ / 2)) * R ^ (κ / 2 - κ / 64) * H ^ (-(κ / 16))
  have hB₀ : 0 ≤ B := by dsimp only [B]; positivity
  have hDom : band ≤ᵐ[P] fun sample => ENNReal.ofReal B * L sample := by
    filter_upwards [hXe, hProp] with sample hsample hD
    apply iSup_le
    intro z
    let t : ℝ := z.1
    have ht : t ∈ Icc R (2 * R) := z.1.property
    have hlag : 0 < t - R / 2 := by linarith [ht.1]
    have hlag₁ : t - R / 2 ≤ 1 := by linarith [ht.2]
    have ht₀ : 0 < t := hR.trans_le ht.1
    have hF : MemLp (fun y => X (y, sample)) (ENNReal.ofReal q) volume :=
      ((hXc sample).memLp_top_of_hasCompactSupport (.of_compactSpace _) volume).mono_exponent le_top
    have hSm := hSmooth hq₁ hlag hlag₁ hF z.2
    simp only [smul_eq_mul] at hSm
    have hEqL : ENNReal.ofReal ((∫ y, ‖X (y, sample)‖ ^ q) ^ (1 / q)) = L sample := by
      have hInt : Integrable (fun y : Torus2 => ‖X (y, sample)‖ ^ q) :=
        by simpa only [ENNReal.toReal_ofReal hq.le] using hF.integrable_norm_rpow'
      have hReal : ENNReal.ofReal (∫ y, ‖X (y, sample)‖ ^ q) =
          ∫⁻ y, ‖X (y, sample)‖ₑ ^ q ∂volume := by
        rw [ofReal_integral_eq_lintegral_ofReal hInt
          (ae_of_all _ fun y => Real.rpow_nonneg (norm_nonneg (X (y, sample))) _)]
        exact lintegral_congr fun y => by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
      change _ = eLpNorm (fun y => X (y, sample)) (ENNReal.ofReal q) volume
      have hI : 0 ≤ ∫ y, ‖X (y, sample)‖ ^ q :=
        integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg (X (y, sample))) q
      have hPow := ENNReal.ofReal_rpow_of_nonneg hI (show 0 ≤ 1 / q by positivity)
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.2 hq)
        ENNReal.ofReal_ne_top (hXc sample).aestronglyMeasurable,
        ENNReal.toReal_ofReal hq.le, ← hPow]
      exact congrArg (· ^ (1 / q)) hReal
    have hLagPow : (t - R / 2) ^ (-(1 / q)) ≤ 2 * R ^ (-(κ / 64)) := by
      calc
        _ ≤ (R / 2) ^ (-(1 / q)) :=
          Real.rpow_le_rpow_of_nonpos (half_pos hR) (by linarith [ht.1])
            (neg_nonpos.mpr (by positivity))
        _ = (2 : ℝ) ^ q⁻¹ * R ^ (-q⁻¹) := by
          rw [Real.div_rpow hR.le (by norm_num : (0 : ℝ) ≤ 2), one_div,
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
          ring
        _ ≤ _ := mul_le_mul
          (by
            simpa only [Real.rpow_one] using
              Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ((inv_le_one₀ hq).2 hq₁))
          (Real.rpow_le_rpow_of_exponent_ge hR hR₁ (neg_le_neg hqInv))
          (by positivity) (by norm_num)
    rw [← hEqL, ← ENNReal.ofReal_mul hB₀]
    apply ENNReal.ofReal_le_ofReal
    have hD' := hD t ht z.2
    simp_rw [← hsample] at hD'
    have htPow := Real.rpow_le_rpow ht₀.le ht.2 (show 0 ≤ κ / 2 by positivity)
    calc
      _ ≤ (2 * R) ^ (κ / 2) * (H ^ (-(κ / 16)) *
            (C * (t - R / 2) ^ (-(1 / q)) * (∫ y, ‖X (y, sample)‖ ^ q) ^ (1 / q))) := by
        gcongr
        exact hD'.trans (mul_le_mul_of_nonneg_left hSm (by positivity))
      _ ≤ (2 * R) ^ (κ / 2) * (H ^ (-(κ / 16)) *
            (C * (2 * R ^ (-(κ / 64))) * (∫ y, ‖X (y, sample)‖ ^ q) ^ (1 / q))) := by
        gcongr
      _ = _ := by
        dsimp only [B]
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR.le, Real.rpow_sub hR]
        rw [Real.rpow_neg hR.le, div_eq_mul_inv]
        ring
  have hqle : Real.sqrt q ≤ Real.sqrt p * Real.sqrt (1 + q₀) := by
    rw [← Real.sqrt_mul hp₀.le]
    apply Real.sqrt_le_sqrt
    apply max_le
    · exact le_mul_of_one_le_right hp₀.le (by linarith)
    · nlinarith only [hp, hq₀, mul_nonneg (show 0 ≤ p - 1 by linarith) hq₀]
  have hPow : R ^ (κ / 2 - κ / 64) * H ^ (-(κ / 16)) * R ^ (-(κ / 8)) ≤
      H ^ (κ / 4) * R ^ (κ / 100) := by
    have hh : H ^ (-(κ / 16)) ≤ R ^ (-(κ / 16)) :=
      Real.rpow_le_rpow_of_nonpos hR (by linarith) (by linarith)
    calc
      _ ≤ R ^ (κ / 2 - κ / 64) * R ^ (-(κ / 16)) * R ^ (-(κ / 8)) := by gcongr
      _ = R ^ (κ / 2 - κ / 64 - κ / 16 - κ / 8) := by
        rw [← Real.rpow_add hR, ← Real.rpow_add hR]
        congr 1
      _ ≤ R ^ (κ / 4 + κ / 100) :=
        Real.rpow_le_rpow_of_exponent_ge hR hR₁ (by linarith)
      _ ≤ _ := by
        rw [Real.rpow_add hR]
        gcongr
        linarith
  calc
    _ ≤ eLpNorm band (ENNReal.ofReal q) P :=
      eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpq)
    _ ≤ eLpNorm (fun sample => ENNReal.ofReal B * L sample) (ENNReal.ofReal q) P :=
      eLpNorm_mono_enorm_ae hBand.aestronglyMeasurable
        (hDom.mono fun _ h => by simpa only [enorm_eq_self] using h)
    _ ≤ ENNReal.ofReal B * (ENNReal.ofReal (A * Real.sqrt q * R ^ (-(κ / 8))) *
          ENNReal.ofReal v) := by
      rw [eLpNorm_const_mul_ennreal hL.aestronglyMeasurable]
      exact mul_le_mul' le_rfl (hLp.trans (mul_le_mul' le_rfl hvle))
    _ ≤ _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg hR.le (show 0 ≤ κ / 100 by positivity),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ A * Real.sqrt q * R ^ (-(κ / 8))),
        ← ENNReal.ofReal_mul hB₀, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [B]
      calc
        _ = (2 * C * (2 : ℝ) ^ (κ / 2) * v * A) * Real.sqrt q *
            (R ^ (κ / 2 - κ / 64) * H ^ (-(κ / 16)) * R ^ (-(κ / 8))) := by ring
        _ ≤ (2 * C * (2 : ℝ) ^ (κ / 2) * v * A) *
            (Real.sqrt p * Real.sqrt (1 + q₀)) * (H ^ (κ / 4) * R ^ (κ / 100)) := by
          gcongr
        _ = _ := by ring

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

/-- Internal (#98; TeX L10815–10849). A heat-kernel majorant on a fixed forcing
window gives the logarithmic Gaussian point moment for either component across a jump. -/
theorem exists_completedLollipop_pointMoment_internal :
    ∃ C > (0 : ℝ), ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
      {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] {W' : Ω → ℝ → TestDual E} (hW' : IsCylindricalWiener 𝓕 P W')
      {u v t G : ℝ}, 0 ≤ u → u < v → v < t → t - u ≤ 2 → 0 ≤ G →
      ∀ (x : Torus2) (K : ℝ → Torus2 → E →L[ℝ] E),
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => K z.1 (torusProj z.2))
          (Ioo u v ×ˢ univ) →
        (∀ s ∈ Ioo u v, ∀ y, ‖K s y‖ ≤ G * torusHeatKernel (t - s) (x - y)) →
        ∃ F : Fin (Module.finrank ℝ E) → cylindricalIntervalClosure E,
          (∀ j, (F j : Lp E 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            cylindricalKernelRowOn K j u v) ∧
          Tendsto (fun w : ℝ × ℝ => eLpNorm (fun sample =>
              noisePathIntegral (W' sample) K w.1 w.2 - hW'.cylindricalVectorIntegral F sample) 2 P)
            ((𝓝[>] u) ×ˢ (𝓝[<] v)) (𝓝 0) ∧
          ∀ p : ℝ, 2 ≤ p → eLpNorm (hW'.cylindricalVectorIntegral F) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (Real.sqrt p * (Real.sqrt (2 * (Module.finrank ℝ E : ℝ)) * G *
              Real.sqrt (C * min (Real.log ((t - u) / (t - v))) ((v - u) / (t - v))))) := by
  obtain ⟨C, hC, hDiag⟩ := exists_torusHeatKernel_two_mul_zero_le_div_of_le_two
  refine ⟨C, hC, ?_⟩
  intro Ω mΩ P _ 𝓕 E _ _ _ W' hW' u v t G hu huv hvt ht hG x K hSmooth hBound
  let K₀ (s : ℝ) (y : Torus2) := if s ∈ Ioo u v then K s y else 0
  have heq (s : ℝ) (hs : s ∈ Ioo u v) (y : Torus2) : K₀ s y = K s y := ite_eq_left hs
  have hCont (s : ℝ) (hs : s ∈ Ioc u v) : Continuous (K₀ s) := by
    by_cases hs' : s ∈ Ioo u v
    · rw [show K₀ s = K s from funext (heq s hs')]
      apply torusProj_isOpenQuotientMap.continuous_comp_iff.mp
      exact hSmooth.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ => ⟨hs', mem_univ _⟩)
    · simpa only [K₀, ite_eq_right hs'] using (continuous_const (y := (0 : E →L[ℝ] E)))
  have hBound₀ (s : ℝ) (hs : s ∈ Ioc u v) (y : Torus2) :
      ‖K₀ s y‖ ≤ G * torusHeatKernel (t - s) (x - y) := by
    by_cases hs' : s ∈ Ioo u v
    · rw [heq s hs' y]
      exact hBound s hs' y
    · simpa only [K₀, ite_eq_right hs', norm_zero] using
        mul_nonneg hG (torusHeatKernel_pos (sub_pos.mpr (hs.2.trans_lt hvt)) (x - y)).le
  have hMass (s : ℝ) (hs : s ∈ Ioc u v) :
      (∫ y, ‖K₀ s y‖ ^ 2) ≤ (G ^ 2 * C) * (t - s)⁻¹ := by
    have hLag : 0 < t - s := sub_pos.mpr (hs.2.trans_lt hvt)
    have hHeat : Continuous (fun y => torusHeatKernel (t - s) (x - y)) :=
      (continuous_torusHeatKernel hLag).comp (continuous_const.sub continuous_id)
    calc
      _ ≤ ∫ y, (G * torusHeatKernel (t - s) (x - y)) ^ 2 :=
        integral_mono (integrable_of_continuous_torus ((hCont s hs).norm.pow 2))
          (integrable_of_continuous_torus ((continuous_const.mul hHeat).pow 2))
          (fun y => pow_le_pow_left₀ (norm_nonneg _) (hBound₀ s hs y) 2)
      _ = G ^ 2 * torusHeatKernel (2 * (t - s)) 0 := by
        simp_rw [mul_pow, integral_const_mul, Proofs.integral_torusHeatKernel_sub_sq hLag x]
      _ ≤ G ^ 2 * (C / (t - s)) := mul_le_mul_of_nonneg_left
        (hDiag _ hLag ((sub_le_sub_left hs.1.le t).trans ht)) (sq_nonneg _)
      _ = _ := by rw [div_eq_mul_inv, mul_assoc]
  obtain ⟨M, hM⟩ := exists_bound_torusHeatKernel_positive_lag (b := t - u) (sub_pos.mpr hvt)
  have hUniform (s : ℝ) (hs : s ∈ Ioo u v) (y : Torus2) : ‖K s y‖ ≤ G * (M : ℝ) :=
    (hBound s hs y).trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (hM _ ⟨sub_le_sub_left hs.2.le _, sub_le_sub_left hs.1.le _⟩ _)) hG)
  obtain ⟨F, hF, hLimit⟩ :=
    hW'.exists_tendsto_eLpNorm_noisePathIntegral_window hu huv hSmooth hUniform
  have hLog : 0 ≤ Real.log ((t - u) / (t - v)) :=
    Real.log_nonneg ((one_le_div (sub_pos.mpr hvt)).mpr (by linarith))
  have hMin : min (Real.log ((t - u) / (t - v))) ((v - u) / (t - v)) =
      Real.log ((t - u) / (t - v)) := min_eq_left (log_terminalLag_le_length_div huv.le hvt)
  have hRow (j : Fin (Module.finrank ℝ E)) :
      ‖F j‖ ^ 2 ≤ G ^ 2 * C * Real.log ((t - u) / (t - v)) := by
    have hlint := lintegral_enorm_sq_cylindricalKernelRowOn_le_log K₀ j huv.le hvt
      (mul_nonneg (sq_nonneg G) hC.le)
      (fun s hs => integrable_of_continuous_torus ((hCont s hs).norm.pow 2)) hMass
    have hAe : cylindricalKernelRowOn K j u v =ᵐ[volume] cylindricalKernelRowOn K₀ j u v := by
      have hEnd : ∀ᵐ z ∂(volume : Measure (ℝ × Torus2)), z.1 ≠ v := by
        rw [Measure.volume_eq_prod]
        exact Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ s ∂(volume : Measure ℝ), s ≠ v by
          simp [ae_iff, measure_singleton])
      filter_upwards [hEnd] with z hz
      by_cases hz' : z ∈ Prod.fst ⁻¹' Ioc u v
      · have hInside : z.1 ∈ Ioo u v := ⟨hz'.1, lt_of_le_of_ne hz'.2 hz⟩
        simp only [cylindricalKernelRowOn, indicator_of_mem hz', cylindricalKernelRow_eq_adjoint,
          heq z.1 hInside]
      · simp only [cylindricalKernelRowOn, indicator_of_notMem hz']
    exact norm_sq_lagBandClosure_le_of_lintegral ((hF j).trans hAe)
      (mul_nonneg (mul_nonneg (sq_nonneg G) hC.le) hLog) hlint
  refine ⟨F, hF, hLimit, fun p hp => (hW'.eLpNorm_cylindricalVectorIntegral_le_of_cutoffRows
    F hp hRow).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  calc
    _ ≤ Real.sqrt ((p * (2 * (Module.finrank ℝ E : ℝ))) *
        (G ^ 2 * C * Real.log ((t - u) / (t - v)))) := by
      apply Real.sqrt_le_sqrt
      rw [show p * (2 * (Module.finrank ℝ E : ℝ)) = (2 * p) * Module.finrank ℝ E by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
        (mul_nonneg (mul_nonneg (sq_nonneg G) hC.le) hLog)
    _ = _ := by
      rw [hMin, Real.sqrt_mul (by positivity : 0 ≤ p * (2 * (Module.finrank ℝ E : ℝ))),
        Real.sqrt_mul (by positivity : 0 ≤ p), mul_assoc (G ^ 2),
        Real.sqrt_mul (sq_nonneg G), Real.sqrt_sq hG, mul_assoc, mul_assoc]

/-- Internal (#98; TeX L10815–10849, L14713–14722). On fixed incoming and outgoing
backgrounds the delayed connection propagation has the logarithmic Gaussian point bound. -/
theorem exists_completedConnection_pointMoment_internal (S : YMHSetting n 𝔤 V) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}
      {ϰ s T b : ℝ}, 0 < kappaOf ϰ → kappaOf ϰ < 1 →
      T ∈ Ioc 0 (1 / 128) → b ∈ Ioc 0 (1 / 128) → 0 ≤ s → s < T →
      ∀ {z : Split 𝔤 V} {d : Prepared S}, IsPrepared S ϰ (Real.toNNReal T) z d →
      ∀ {A : Torus2 → Conn} {B : ℝ → Torus2 → Conn}, IsSmoothYMFlowFrom S A B →
      ∀ {χ ρ : ℝ → ℝ}, χ ∈ dyadicCutoffClass → ρ ∈ mollifierClass →
      ∀ (_hW : IsCylindricalWiener 𝓕 P W) (U : Ω → TestDual Conn) (u : Ω → ℝ → Torus2 → Conn),
      (∀ᵐ x ∂P, ∃ (F : ℝ → TestDual Conn) (Z : ℝ → TestDual V),
        IsLinearLimit ϰ (T - s) χ ρ (modWindowQ d s) (modWindowP d s)
          (modWindowNoise (W x) s) F Z ∧ U x = F (T - s) ∧
        IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) b B (U x) (u x)) →
      let curvSup (B : ℝ → Torus2 → Conn) (r : ℝ) := ⨆ x, ‖curvature S (B r) x 0 1‖
      let G := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
        ((∫ r in (0 : ℝ)..T, curvSup d.B r) + ∫ r in (0 : ℝ)..b, curvSup B r))
      ∀ (x : Torus2) (p : ℝ), 2 ≤ p →
        eLpNorm (fun sample => u sample b x) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (Real.sqrt p * (Real.sqrt (2 * (Module.finrank ℝ Conn : ℝ)) * G *
            Real.sqrt (C * min (Real.log ((T + b - s) / b)) ((T - s) / b)))) := by
  obtain ⟨C, hC, hPoint⟩ := exists_completedLollipop_pointMoment_internal
  refine ⟨C, hC, ?_⟩
  intro Ω mΩ P _ 𝓕 W ϰ s T b hκ hκ₁ hT hb hs hsT z d hd A B hB χ ρ hχ hρ hW
    U u hu curvSup G x p hp
  let Bp (r : ℝ) := B (-T + r)
  have hBp : IsYMFlowOn S (Icc T (s + 2)) Bp :=
    (hB.1.comp_const_add (-T)).mono fun r hr => by
      change 0 ≤ -T + r
      linarith [hr.1]
  have hBpEq : (fun r => Bp (T + r)) = B := by
    funext r
    simp only [Bp, ← add_assoc, neg_add_cancel, zero_add]
  have hT₂ : T < s + 2 := by linarith [hT.2]
  obtain ⟨qp, hqp, Kp, hKp⟩ := exists_jumpKernel_data S hT₂ hBp
  let Q (r : ℝ) (y : Torus2) (t : ℝ) (x : Torus2) := ∫ w, (Kp t x w).comp (d.q r y T w)
  have hU : ∀ᵐ sample ∂P, ∃ F Z,
      IsLinearLimit ϰ (T - s) χ ρ (modWindowQ d s) (modWindowP d s)
        (modWindowNoise (W sample) s) F Z ∧ U sample = F (T - s) ∧
      IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) b (fun r => Bp (T + r))
        (U sample) (u sample) := hBpEq ▸ hu
  have hVal := roughJump_glued_value_window_internal S hW hκ hκ₁ hT hb hs hsT hd
    hBp hqp hKp hχ hρ U u hU x
  unfold IsPrepared at hd
  rw [Real.coe_toNNReal _ hT.1.le] at hd
  obtain ⟨_, _, _, _, _, _, _, _, hInit, _, _, _, _, _, _, hqd, _⟩ := hd
  obtain ⟨_, hInt, _⟩ := hInit.exists_integral_curvatureSup_le hκ₁
  have hFlow : IsYMFlowOn S (Ioc s T) d.B :=
    hInit.1.2.1.mono fun _ hr => ⟨hs.trans_lt hr.1, hr.2⟩
  have hq := IsCovHeatKernelCurv.comp_const_add S S.bracket hs hqd
  have hQ r (_ : r ∈ Ioo s T) y t (_ : t ∈ Ioc T (s + 2)) x' :
      Q r y t x' = ∫ w, (Kp t x' w).comp ((modWindowQ d s) (r - s) y (T - s) w) := by
    simp only [Q, modWindowQ, add_sub_cancel]
  have ht : T + b ∈ Ioc T (s + 2) := ⟨by linarith [hb.1], by linarith [hb.2, hT.2]⟩
  have hSmooth := contDiffOn_jumpKernel_source S hBp hq hqp hKp hQ ht x
  have hGrowth : (∫ r in T..(T + b), curvSup Bp r) = ∫ r in (0 : ℝ)..b, curvSup B r := by
    have hShift := intervalIntegral.integral_comp_add_left (curvSup Bp) T (a := (0 : ℝ)) (b := b)
    have he : (fun r => curvSup Bp (T + r)) = curvSup B := congrArg curvSup hBpEq
    simpa only [he, add_zero] using hShift.symm
  have hBound (r : ℝ) (hr : r ∈ Ioo s T) (y : Torus2) :
      ‖Q r y (T + b) x‖ ≤ G * torusHeatKernel (T + b - r) (x - y) := by
    refine (norm_jumpKernel_le_of_Ioc S hFlow hBp hq hqp hKp hQ hr ht y x).trans ?_
    have hCurv : (∫ v in r..T, curvSup d.B v) ≤ ∫ v in (0 : ℝ)..T, curvSup d.B v :=
      intervalIntegral.integral_mono_interval (hs.trans hr.1.le) hr.2.le le_rfl
        (ae_of_all _ fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) hInt
    rw [show (∫ r' in T..(T + b), ⨆ y', ‖curvature S (Bp r') y' 0 1‖) = _ from hGrowth]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add hCurv le_rfl) (by positivity)))
      (torusHeatKernel_pos (by linarith [hr.2, hb.1]) _).le
  obtain ⟨F, _, hLim, hMom⟩ := hPoint hW.noiseConn hs hsT ht.1
    (show T + b - s ≤ 2 by linarith [ht.2]) (Real.exp_nonneg _) x _ hSmooth hBound
  have hEq : (fun sample => u sample b x) =ᵐ[P] hW.noiseConn.cylindricalVectorIntegral F :=
    tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hVal)
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hLim)
  rw [eLpNorm_congr_ae hEq]
  simpa only [add_sub_cancel_left] using hMom p hp

/-- Internal (#98; TeX L10815–10849, L14713–14722). The two-background Higgs
point moment follows from the uncut tests and the outgoing closed-source kernel. -/
theorem exists_completedHiggs_pointMoment_of_uncutTests_internal (S : YMHSetting n 𝔤 V) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}
      {T b : ℝ}, 0 < T → 0 < b → T + b ≤ 2 →
      ∀ {B : ℝ → Torus2 → Conn}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}, IsCovHeatKernel (higgsAct S) T B q →
      ∀ {K : Torus2 → Torus2 → V →L[ℝ] V},
        ContDiff ℝ (⊤ : ℕ∞)
          (fun y : (Fin 2 → ℝ) × (Fin 2 → ℝ) => K (torusProj y.1) (torusProj y.2)) →
        (∀ y x, ‖K y x‖ ≤ torusHeatKernel b (x - y)) →
      ∀ (hW : IsCylindricalWiener 𝓕 P W) (Z : Ω → TestDual V),
        (∀ (φ : testFunctions) (v : V), ∃ J : cylindricalIntervalClosure V,
          (J : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            covariantSpatialTestedRow q T ⇑(testComponentEmbedding v φ) ∧
          (fun sample => inner ℝ v (Z sample φ)) =ᵐ[P]
            (hW.noiseHiggs.cylindricalIntegration J : Ω → ℝ)) →
      ∀ (x : Torus2) (p : ℝ), 2 ≤ p →
        eLpNorm (fun sample => pairKernel (Z sample) (fun y => K y x)) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (Real.sqrt p * (Real.sqrt (2 * (Module.finrank ℝ V : ℝ)) *
            Real.sqrt (C * min (Real.log ((T + b) / b)) (T / b)))) := by
  obtain ⟨C, hC, hPoint⟩ := exists_completedLollipop_pointMoment_internal
  refine ⟨C, hC, ?_⟩
  intro Ω mΩ P _ 𝓕 W T b hT hb hTb B hB q hq K hK hBound hW Z hTests x p hp
  let Q (r : ℝ) (y : Torus2) (_ : ℝ) (x : Torus2) := ∫ z, (K z x).comp (q r y T z)
  have hq₀ : IsCovHeatKernel (higgsAct S) (T - 0) (fun τ => B (0 + τ)) q := by
    simpa only [sub_zero, zero_add] using hq
  have hQ r (_ : r ∈ Ioo 0 T) y x' :
      Q r y (T + b) x' = ∫ z, (K z x').comp (q (r - 0) y (T - 0) z) := by
    simp only [Q, sub_zero]
  have ht : T < T + b := lt_add_of_pos_right T hb
  have hSmooth := contDiffOn_higgsJumpKernel_source S hq₀ hK hQ x
  have hBound' := norm_higgsJumpKernel_le S ht hB hq₀
    (by simpa only [add_sub_cancel_left] using hBound) hQ
  obtain ⟨F, hF, _, hMom⟩ := hPoint hW.noiseHiggs le_rfl hT ht (by rwa [sub_zero]) zero_le_one
    x (fun r y => Q r y (T + b) x) hSmooth
    (by simpa only [one_mul] using fun r hr y => hBound' r hr y x)
  obtain ⟨ξ, hξ⟩ := torusProj_surjective x
  have hKx : ContDiff ℝ (⊤ : ℕ∞) ((fun y => K y x) ∘ torusProj) := by
    rw [← hξ]
    exact hK.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨J, hJ, hPair⟩ :=
    hW.noiseHiggs.exists_pairKernel_eq_cylindricalVectorIntegral_of_uncutTests
      le_rfl (show IsFundamentalSolOn _ T q from hq) hKx hTests
  have hRow (j : Fin (Module.finrank ℝ V)) :
      covariantSpatialTestedRow q T (fun y => (K y x).adjoint (stdOrthonormalBasis ℝ V j))
        =ᵐ[volume] cylindricalKernelRowOn (fun r y => Q r y (T + b) x) j 0 T := by
    have hEnd : ∀ᵐ z ∂(volume : Measure (ℝ × Torus2)), z.1 ≠ T := by
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_fst.ae ((volume : Measure ℝ).ae_ne T)
    filter_upwards [hEnd] with z hz
    by_cases h : z.1 ∈ Ioo 0 T
    · have hIn : z ∈ Ioo 0 T ×ˢ (univ : Set Torus2) := ⟨h, mem_univ _⟩
      have hIn' : z ∈ Prod.fst ⁻¹' Ioc 0 T := Ioo_subset_Ioc_self h
      rw [covariantSpatialTestedRow, indicator_of_mem hIn, cylindricalKernelRowOn,
        indicator_of_mem hIn', cylindricalKernelRow_eq_adjoint]
      have hPre : Continuous (fun y => q z.1 z.2 T y) :=
        (Proofs.continuous_fundamentalSol_spatial_pair_lp (show IsFundamentalSolOn _ T q from hq)
          h.1 h.2 le_rfl).comp (continuous_const.prodMk continuous_id)
      have hPost : Continuous (fun y => K y x) :=
        continuous_of_continuous_comp_torusProj hKx.continuous
      rw [show Q z.1 z.2 (T + b) x = ∫ y, (K y x).comp (q z.1 z.2 T y) from rfl]
      let evalAdjoint : (V →L[ℝ] V) →L[ℝ] V :=
        (ContinuousLinearMap.apply ℝ V (stdOrthonormalBasis ℝ V j)).comp
          (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toLinearIsometry.toContinuousLinearMap
      change _ = evalAdjoint (∫ y, (K y x).comp (q z.1 z.2 T y))
      rw [← evalAdjoint.integral_comp_comm (integrable_kernel_comp_of_continuous hPre hPost)]
      apply integral_congr_ae
      filter_upwards with y
      change _ = ((K y x).comp (q z.1 z.2 T y)).adjoint (stdOrthonormalBasis ℝ V j)
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]
    · have hOut : z ∉ Ioo 0 T ×ˢ (univ : Set Torus2) := fun hz' => h hz'.1
      have hOut' : z ∉ Prod.fst ⁻¹' Ioc 0 T := fun hz' => h ⟨hz'.1, lt_of_le_of_ne hz'.2 hz⟩
      rw [covariantSpatialTestedRow, indicator_of_notMem hOut, cylindricalKernelRowOn,
        indicator_of_notMem hOut']
  have hJF : J = F :=
    funext fun j => Subtype.ext (Lp.ext ((hJ j).trans ((hRow j).trans (hF j).symm)))
  rw [hJF] at hPair
  rw [eLpNorm_congr_ae hPair]
  simpa only [sub_zero, add_sub_cancel_left, mul_one] using hMom p hp

/-- Internal (#98; TeX L10852–10892). The logarithmic point bound absorbs the
incoming loss and leaves a positive power of the outgoing smoothing horizon when the
weight has strict slack. All coefficients are independent of the small upper cap. -/
theorem completedLollipop_scaledLog_le_internal {T H s θ α β ν : ℝ}
    (hT : T ∈ Ioc 0 1) (hH : H ∈ Ioc 0 1) (hs : s ∈ Ioc 0 H)
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1 / 2) (hα : α ≤ θ) (hν : θ ≤ ν) :
    T ^ (-α) * H ^ (-β) * s ^ ν * Real.sqrt (Real.log (1 + T / s)) ≤
      (Real.sqrt θ)⁻¹ * H ^ (ν - θ - β) := by
  have hT₀ := hT.1
  have hH₀ := hH.1
  have hs₀ := hs.1
  let x := T / s
  have hx : 0 < x := div_pos hT.1 hs.1
  have hLog : Real.log (1 + x) ≤ x ^ (2 * θ) / θ := by
    by_cases h : x ≤ 1
    · calc
        _ ≤ x := by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + x by positivity)]
        _ ≤ x ^ (2 * θ) := by
          conv_lhs => rw [← Real.rpow_one x]
          exact Real.rpow_le_rpow_of_exponent_ge hx h (by linarith)
        _ ≤ _ := (le_div_iff₀ hθ).2 (mul_le_of_le_one_right (by positivity) (by linarith))
    · have hx₁ : 1 ≤ x := le_of_lt (lt_of_not_ge h)
      have h₂ : (2 : ℝ) ^ (2 * θ) ≤ 2 := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) (show 2 * θ ≤ 1 by linarith)
      calc
        _ ≤ (1 + x) ^ (2 * θ) / (2 * θ) := Real.log_le_rpow_div (by positivity) (by positivity)
        _ ≤ (2 * x) ^ (2 * θ) / (2 * θ) :=
          div_le_div_of_nonneg_right
            (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
            (by positivity)
        _ = ((2 : ℝ) ^ (2 * θ) * x ^ (2 * θ)) / (2 * θ) := by
          rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hx.le]
        _ ≤ (2 * x ^ (2 * θ)) / (2 * θ) := by gcongr
        _ = _ := by field_simp
  have hSqrt := Real.sqrt_le_sqrt hLog
  rw [Real.sqrt_div (Real.rpow_nonneg hx.le _), Real.sqrt_eq_rpow (x ^ (2 * θ)),
    ← Real.rpow_mul hx.le, show 2 * θ * (1 / 2 : ℝ) = θ by ring] at hSqrt
  have hIncoming : T ^ (θ - α) ≤ 1 := Real.rpow_le_one hT.1.le hT.2 (sub_nonneg.mpr hα)
  have hOut : s ^ (ν - θ) ≤ H ^ (ν - θ) := Real.rpow_le_rpow hs.1.le hs.2 (sub_nonneg.mpr hν)
  calc
    _ ≤ T ^ (-α) * H ^ (-β) * s ^ ν * (x ^ θ / Real.sqrt θ) := by
      exact mul_le_mul_of_nonneg_left hSqrt (by positivity)
    _ = (Real.sqrt θ)⁻¹ * H ^ (-β) * T ^ (θ - α) * s ^ (ν - θ) := by
      dsimp only [x]
      rw [Real.div_rpow hT.1.le hs.1.le, sub_eq_add_neg θ α, Real.rpow_add hT.1,
        Real.rpow_sub hs.1]
      ring
    _ ≤ (Real.sqrt θ)⁻¹ * H ^ (-β) * 1 * H ^ (ν - θ) := by
      gcongr
    _ = _ := by
      rw [mul_one, mul_assoc, ← Real.rpow_add hH.1,
        show -β + (ν - θ) = ν - θ - β by ring]

private theorem band_compose_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] {T : ℝ} {L : ℝ → (Torus2 → E) → Torus2 → E}
    {q : Kernel E} (hq : IsFundamentalSolOn L T q)
    {K : Torus2 → E →L[ℝ] E} (hK : ContDiff ℝ (⊤ : ℕ∞) (K ∘ torusProj)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun r : ℝ × (Fin 2 → ℝ) =>
      ∫ z, (K z).comp (q r.1 (torusProj r.2) T z)) (Ioo 0 T ×ˢ univ) := by
  let Q : Set ((ℝ × (Fin 2 → ℝ)) × E) := (Ioo 0 T ×ˢ univ) ×ˢ univ
  have hOpen : IsOpen Q := (isOpen_Ioo.prod isOpen_univ).prod isOpen_univ
  have hPar : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ((ℝ × (Fin 2 → ℝ)) × E) × (Fin 2 → ℝ) => p.1.1) :=
    contDiff_fst.comp contDiff_fst
  have hIn : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ((ℝ × (Fin 2 → ℝ)) × E) × (Fin 2 → ℝ) =>
        q p.1.1.1 (torusProj p.1.1.2) T (torusProj p.2)) (Q ×ˢ univ) :=
    hq.1.comp (((contDiff_fst.comp hPar).prodMk ((contDiff_snd.comp hPar).prodMk
      (contDiff_const.prodMk contDiff_snd))).contDiffOn)
      (fun _ hp => ⟨hp.1.1.1.1, hp.1.1.1.2, le_rfl⟩)
  have h := contDiffOn_torusIntegral_comp_of_lift hOpen
    (A := fun _ => K) (B := fun p z => q p.1.1 (torusProj p.1.2) T z)
    ((hK.comp contDiff_snd).contDiffOn) hIn
  exact h.comp (contDiff_id.prodMk (contDiff_const (c := (0 : E)))).contDiffOn
    (fun _ hx => ⟨hx, mem_univ _⟩)

private theorem band_connection_point :
    ∃ C > (0 : ℝ), ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {W : Ω → ℝ → TestDual Noise}, IsCylindricalWiener 𝓕 P W →
    ∀ (S : YMHSetting n 𝔤 V) {ϰ T b M N : ℝ}, 0 < kappaOf ϰ → kappaOf ϰ < 1 →
    T ∈ Ioc 0 (1 / 128) → 0 < b → T + b ≤ 2 → 0 ≤ M → 0 ≤ N →
    ∀ {A₀ : TestDual Conn} {B : ℝ → Torus2 → Conn}, IsInitialClassFlow S (kappaOf ϰ) T A₀ B →
    ∀ {q : Kernel Conn}, IsCovHeatKernelCurv S S.bracket T B q →
    ∀ {p : Kernel V}, IsCovHeatKernel (higgsAct S) T B p →
    (∀ s ∈ Ioo 0 T, ∀ y z, ‖q s y T z‖ ≤ M * torusHeatKernel (T - s) (z - y)) →
    ∀ {χ ρ : ℝ → ℝ}, χ ∈ dyadicCutoffClass → ρ ∈ mollifierClass →
    ∀ (U : Ω → TestDual Conn),
    (∀ᵐ sample ∂P, ∃ (F : ℝ → TestDual Conn) (Z : ℝ → TestDual V),
      IsLinearLimit ϰ T χ ρ q p (W sample) F Z ∧ U sample = F T) →
    ∀ (x : Torus2) {K : Torus2 → Conn →L[ℝ] Conn}, ContDiff ℝ (⊤ : ℕ∞) (K ∘ torusProj) →
    (∀ y, ‖K y‖ ≤ N * torusHeatKernel b (x - y)) →
    let X (sample : Ω) := pairKernel (U sample) K
    AEStronglyMeasurable X P ∧ ∀ p ≥ (2 : ℝ),
      eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal
        (Real.sqrt p * (Real.sqrt (2 * (Module.finrank ℝ Conn : ℝ)) * (M * N) *
          Real.sqrt (C * min (Real.log ((T + b) / b)) (T / b)))) := by
  obtain ⟨C, hC, hPoint⟩ := exists_completedLollipop_pointMoment_internal
  refine ⟨C, hC, ?_⟩
  intro Ω mΩ P hP 𝓕 W hW S ϰ T b M N hκ hκ₁ hT hb hTb hM hN A₀ B hI q hq p hp
    hqB χ ρ hχ hρ U hU x K hK hKB X
  let Q (s : ℝ) (y : Torus2) := ∫ z, (K z).comp (q s y T z)
  have hQs := band_compose_smooth (show IsFundamentalSolOn _ T q from hq) hK
  have hQB s (hs : s ∈ Ioo 0 T) y :
      ‖Q s y‖ ≤ (M * N) * torusHeatKernel (T + b - s) (x - y) := by
    simpa only [show T - s + b = T + b - s by ring, mul_comm N M] using
      norm_integral_kernel_comp_le_torusHeatKernel_add (P := fun z => q s y T z) (Q := K)
        (sub_pos.mpr hs.2) hb (hqB s hs y) hKB
  obtain ⟨Λ, hΛ, hTest⟩ :=
    roughJump_cutoff_endpoint_internal S hW hκ hκ₁ hT hI hq hp hχ hρ U hU
  obtain ⟨F, _, hFL, hFM⟩ := hPoint hW.noiseConn le_rfl hT.1 (lt_add_of_pos_right T hb)
    (by rwa [sub_zero]) (mul_nonneg hM hN) x Q hQs hQB
  obtain ⟨L, hL⟩ := exists_bound_torusHeatKernel_positive_lag (b := T + b) hb
  have hUQ s (hs : s ∈ Ioo 0 T) y : ‖Q s y‖ ≤ (M * N) * (L : ℝ) :=
    (hQB s hs y).trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (hL _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ _)) (by positivity))
  have hQL := roughJump_pairKernel_window_internal hW.noiseConn hT.1 hΛ hTest hK
    (K := Q) (fun _ _ _ => rfl) (fun s hs y => integrable_kernel_comp_of_continuous
      (continuous_isCovHeatKernelCurv_jump_column S hq hs.1 hs.2 y)
      (continuous_of_continuous_comp_torusProj hK.continuous)) hQs hUQ
  have he : X =ᵐ[P] hW.noiseConn.cylindricalVectorIntegral F :=
    tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hQL)
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hFL)
  refine ⟨(hW.noiseConn.stronglyMeasurable_cylindricalVectorIntegral F).aestronglyMeasurable.congr
    he.symm, fun p hp => ?_⟩
  rw [eLpNorm_congr_ae he]
  simpa only [add_sub_cancel_left, sub_zero] using hFM p hp

private theorem completed_band_source_limit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r t : ℝ} (hr : 0 < r) {x : Torus2}
    {J : ℝ → Torus2 → E →L[ℝ] E} {K : Kernel E}
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => J z.1 (torusProj z.2))
      (Icc 0 r ×ˢ univ)) (heq : ∀ b ∈ Ioc 0 r, ∀ y, J b y = K b y t x) (y : Torus2) :
    Tendsto (fun b => K b y t x) (𝓝[>] 0) (𝓝 (J 0 y)) := by
  have hc : ContinuousOn (fun b => J b y) (Icc 0 r) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective y
    exact hJ.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun b hb => ⟨hb, mem_univ _⟩)
  have hn : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 r] 0 := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hr]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  refine ((hc 0 ⟨le_rfl, hr.le⟩).mono_left hn).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hr] with b hb
  exact heq b hb y

private theorem band_growth_le (S : YMHSetting n 𝔤 V) {C₀ κ H s t : ℝ}
    (hC : 2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    {B : ℝ → Torus2 → Conn} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ H)
    (hLoss : gronwallPertLoss S C₀ H B 2 ≤ ENNReal.ofReal (H ^ (-(κ / 16)))) :
    Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
      (∫ r in s..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖)) ≤ H ^ (-(κ / 16)) := by
  have hc : 0 ≤ C₀ := (by positivity : (0 : ℝ) ≤ 2 * ‖S.bracket.toContinuousBilinearMap‖).trans hC
  have h := (ofReal_exp_curvature01_le_gronwallFactor S B (by positivity) hst).trans
    ((gronwallFactor_mono_const hC (fun r => curvature S (B r)) s t).trans
      ((gronwallFactor_mono_interval hc (fun r => curvature S (B r)) hs ht).trans
        ((gronwallFactor_le_gronwallPertLoss S C₀ H B 2).trans hLoss)))
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (hs.trans (hst.trans ht)) _)).mp h

private theorem band_log_bound {κ T H R c : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1 / 2)
    (hT : T ∈ Ioc 0 1) (hH : H ∈ Ioc 0 1) (hR : 0 < R) (hRH : 2 * R ≤ H)
    (hc : 0 ≤ c) (hcT : c ≤ T) :
    T ^ (-(κ / 16)) * H ^ (-(κ / 16)) * Real.sqrt (Real.log ((c + R / 2) / (R / 2))) ≤
      ((Real.sqrt (κ / 16))⁻¹ * (2 : ℝ) ^ (κ / 16)) * R ^ (-(κ / 8)) := by
  let θ := κ / 16
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have hθ₁ : θ ≤ 1 / 2 := by dsimp only [θ]; linarith
  have hb : R / 2 ∈ Ioc 0 H := ⟨half_pos hR, by linarith⟩
  have hLog : Real.sqrt (Real.log ((c + R / 2) / (R / 2))) ≤
      Real.sqrt (Real.log (1 + T / (R / 2))) := by
    apply Real.sqrt_le_sqrt
    apply Real.log_le_log (div_pos (by linarith [hb.1]) hb.1)
    rw [add_div, div_self hb.1.ne', add_comm]
    gcongr
  have hh := completedLollipop_scaledLog_le_internal hT hH hb hθ hθ₁
    (α := θ) (β := θ) (ν := θ) le_rfl le_rfl
  have hJ := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hb.1.le (-θ))
  rw [show θ - θ - θ = -θ by ring] at hJ
  have hOne : (R / 2) ^ θ * (R / 2) ^ (-θ) = 1 := by
    rw [← Real.rpow_add hb.1, add_neg_cancel, Real.rpow_zero]
  calc
    _ ≤ T ^ (-θ) * H ^ (-θ) * Real.sqrt (Real.log (1 + T / (R / 2))) :=
      mul_le_mul_of_nonneg_left hLog
        (mul_nonneg (Real.rpow_nonneg hT.1.le _) (Real.rpow_nonneg hH.1.le _))
    _ ≤ (Real.sqrt θ)⁻¹ * H ^ (-θ) * (R / 2) ^ (-θ) := by
      rwa [show T ^ (-θ) * H ^ (-θ) * (R / 2) ^ θ *
        Real.sqrt (Real.log (1 + T / (R / 2))) * (R / 2) ^ (-θ) =
        T ^ (-θ) * H ^ (-θ) * Real.sqrt (Real.log (1 + T / (R / 2))) by
          rw [show T ^ (-θ) * H ^ (-θ) * (R / 2) ^ θ *
            Real.sqrt (Real.log (1 + T / (R / 2))) * (R / 2) ^ (-θ) =
            T ^ (-θ) * H ^ (-θ) * Real.sqrt (Real.log (1 + T / (R / 2))) *
              ((R / 2) ^ θ * (R / 2) ^ (-θ)) by ring, hOne, mul_one]] at hJ
    _ ≤ (Real.sqrt θ)⁻¹ * R ^ (-θ) * (R / 2) ^ (-θ) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hb.1.le _)
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
      exact Real.rpow_le_rpow_of_nonpos hR (by linarith) (neg_nonpos.mpr hθ.le)
    _ = _ := by
      rw [Real.div_rpow hR.le (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
      rw [show κ / 8 = θ + θ by dsimp only [θ]; ring, neg_add, Real.rpow_add hR]
      ring

private theorem band_slice_measurable {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] {P : Measure Ω} {R κ : ℝ}
    (hR : 0 < R) (f : Ω → ℝ → Torus2 → E)
    (hm : ∀ t ∈ Icc R (2 * R), ∀ x, AEStronglyMeasurable (fun sample => f sample t x) P)
    (hc : ∀ᵐ sample ∂P, Continuous fun z : Icc R (2 * R) × Torus2 => f sample z.1 z.2) :
    AEMeasurable (fun sample => ⨆ z : Icc R (2 * R) × Torus2,
      ENNReal.ofReal ((z.1 : ℝ) ^ (κ / 2) * ‖f sample z.1 z.2‖)) P := by
  let J := Icc R (2 * R) × Torus2
  let F (z : J) (sample : Ω) := ENNReal.ofReal ((z.1 : ℝ) ^ (κ / 2) * ‖f sample z.1 z.2‖)
  obtain ⟨D, hD, hDense⟩ := TopologicalSpace.exists_countable_dense J
  let : Countable D := hD.to_subtype
  have hM (z : J) : AEMeasurable (F z) P :=
    (aemeasurable_const.mul (hm z.1 z.1.property z.2).aemeasurable.norm).ennreal_ofReal
  refine (AEMeasurable.iSup (fun z : D => hM z)).congr ?_
  filter_upwards [hc] with sample hsample
  apply le_antisymm
  · exact iSup_le fun z : D => le_iSup (fun w : J => F w sample) z
  · apply iSup_le
    intro z
    have hc' : Continuous (fun w : J => F w sample) :=
      ENNReal.continuous_ofReal.comp (((continuous_subtype_val.comp continuous_fst).rpow_const
        (fun w => Or.inl (hR.trans_le w.1.property.1).ne')).mul hsample.norm)
    apply closure_minimal _ (isClosed_le hc' continuous_const) (hDense z)
    exact fun w hw => le_iSup (fun d : D => F d sample) ⟨w, hw⟩

private theorem band_higgs_slice (S : YMHSetting n 𝔤 V) :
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

private theorem band_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R H : ℝ}
    (hSub : Icc R (2 * R) ⊆ Ioc 0 H)
    {v : ℝ → Torus2 → E} (hv : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => v q.1 (torusProj q.2)) (Ioc 0 H ×ˢ univ)) :
    Continuous (fun q : Icc R (2 * R) × Torus2 => v q.1 q.2) :=
  (continuousOn_torus_slab_of_lift (f := fun p => v p.1 p.2) hv.continuousOn).comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    (fun q => ⟨hSub q.1.property, mem_univ _⟩)

private theorem band_kernel_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l M : ℝ} (hl : 0 < l) {x : Torus2} {K : Torus2 → E →L[ℝ] E}
    (hK : ∀ y, ‖K y‖ ≤ M * torusHeatKernel l (x - y))
    {g : Torus2 → E} (hg : Continuous g) :
    ‖∫ y, K y (g y)‖ ≤ M * ∫ y, torusHeatKernel l (x - y) * ‖g y‖ := by
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le
  · exact (continuous_const.mul (((continuous_torusHeatKernel hl).comp
      (continuous_const.sub continuous_id)).mul hg.norm)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  · refine ae_of_all _ fun y => ((K y).le_opNorm _).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hK y) (norm_nonneg _)

private theorem band_scale_moment {κ T H R c C J p : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1 / 2)
    (hT : T ∈ Ioc 0 1) (hH : H ∈ Ioc 0 1) (hR : 0 < R) (hRH : 2 * R ≤ H)
    (hc : c ∈ Icc 0 T) (hC : 0 ≤ C) (hJ : 0 ≤ J) :
    Real.sqrt p * (J * (T ^ (-(κ / 16)) * H ^ (-(κ / 16))) *
      Real.sqrt (C * min (Real.log ((c + R / 2) / (R / 2))) (c / (R / 2)))) ≤
        (J * Real.sqrt C * ((Real.sqrt (κ / 16))⁻¹ * (2 : ℝ) ^ (κ / 16)) + 1) *
          Real.sqrt p * R ^ (-(κ / 8)) := by
  rw [Real.sqrt_mul hC]
  have hT₀ : 0 ≤ T ^ (-(κ / 16)) := Real.rpow_nonneg hT.1.le _
  have hH₀ : 0 ≤ H ^ (-(κ / 16)) := Real.rpow_nonneg hH.1.le _
  have hLe := Real.sqrt_le_sqrt (min_le_left (Real.log ((c + R / 2) / (R / 2))) (c / (R / 2)))
  have hScale := band_log_bound hκ hκ₁ hT hH hR hRH hc.1 hc.2
  let L := Real.sqrt (Real.log ((c + R / 2) / (R / 2)))
  let E := (Real.sqrt (κ / 16))⁻¹ * (2 : ℝ) ^ (κ / 16)
  calc
    _ ≤ Real.sqrt p * (J * (T ^ (-(κ / 16)) * H ^ (-(κ / 16))) * (Real.sqrt C * L)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hLe (Real.sqrt_nonneg _)) (by positivity)) (Real.sqrt_nonneg _)
    _ = (J * Real.sqrt C * Real.sqrt p) * (T ^ (-(κ / 16)) * H ^ (-(κ / 16)) * L) := by ring
    _ ≤ (J * Real.sqrt C * Real.sqrt p) * (E * R ^ (-(κ / 8))) :=
      mul_le_mul_of_nonneg_left hScale (by positivity)
    _ = (J * Real.sqrt C * E) * Real.sqrt p * R ^ (-(κ / 8)) := by ring
    _ ≤ _ := by gcongr; linarith

private theorem band_finish (S : YMHSetting n 𝔤 V) {κ C₁ C₂ : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ < 1 / 2) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ A > (0 : ℝ), ∀ {Ω : Type uLaw} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {C₀ T c H : ℝ}, 2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ →
      T ∈ Ioc 0 1 → c ∈ Ioc 0 T → H ∈ Ioc 0 1 →
      ∀ {B : ℝ → Torus2 → Conn} {q : Kernel Conn} {k : Kernel V},
      IsYMFlowOn S (Icc 0 H) B → IsCovHeatKernelCurv S S.bracket H B q →
      IsCovHeatKernel (higgsAct S) H B k →
      gronwallPertLoss S C₀ H B 2 ≤ ENNReal.ofReal (H ^ (-(κ / 16))) →
      ∀ (u : Ω → TestDual Conn) (w : Ω → TestDual V)
        (f : Ω → ℝ → Torus2 → Conn) (g : Ω → ℝ → Torus2 → V),
      (∀ᵐ sample ∂P, IsCovHeatPropagationCurv S S.bracket κ H B (u sample) (f sample)) →
      (∀ᵐ sample ∂P, IsCovHeatPropagation (higgsAct S) κ H B (w sample) (g sample)) →
      (∀ b ∈ Ioc 0 H, ∀ x, AEStronglyMeasurable (fun sample => f sample b x) P ∧
        ∀ p ≥ (2 : ℝ), eLpNorm (fun sample => f sample b x) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (Real.sqrt p * (Real.sqrt (2 * (Module.finrank ℝ Conn : ℝ)) *
            (T ^ (-(κ / 16)) *
              (max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖) * H ^ (-(κ / 16)))) *
            Real.sqrt (C₁ * min (Real.log ((c + b) / b)) (c / b))))) →
      (∀ b ∈ Ioc 0 H, ∀ x, AEStronglyMeasurable (fun sample => g sample b x) P ∧
        ∀ p ≥ (2 : ℝ), eLpNorm (fun sample => g sample b x) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (Real.sqrt p * (Real.sqrt (2 * (Module.finrank ℝ V : ℝ)) *
            Real.sqrt (C₂ * min (Real.log ((T + b) / b)) (T / b))))) →
      ∀ j : ℕ,
        let R := cylindricalDyadicRadius H j
        let band (sample : Ω) := ⨆ y : Icc R (2 * R) × Torus2,
          max (ENNReal.ofReal ((y.1 : ℝ) ^ (κ / 2) * ‖f sample y.1 y.2‖))
            (ENNReal.ofReal ((y.1 : ℝ) ^ (κ / 2) * ‖g sample y.1 y.2‖))
        AEMeasurable band P ∧ ∀ p ≥ (2 : ℝ), eLpNorm band (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (A * Real.sqrt p * H ^ (κ / 4)) *
            ENNReal.ofReal R ^ (κ / 100) := by
  let K₀ := max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)
  have hK₀ : 0 ≤ K₀ := zero_le_one.trans (le_max_left _ _)
  obtain ⟨D₁, hD₁, hBand₁⟩ := exists_completed_band_of_slice_moments_internal.{uLaw, _} hκ
  obtain ⟨D₂, hD₂, hBand₂⟩ := exists_completed_band_of_slice_moments_internal.{uLaw, _} hκ
  let E₀ := (Real.sqrt (κ / 16))⁻¹ * (2 : ℝ) ^ (κ / 16)
  let M₁ := Real.sqrt (2 * (Module.finrank ℝ Conn : ℝ)) * K₀ * Real.sqrt C₁ * E₀ + 1
  let M₂ := Real.sqrt (2 * (Module.finrank ℝ V : ℝ)) * Real.sqrt C₂ * E₀ + 1
  have hM₁ : 0 < M₁ := by dsimp only [M₁, E₀]; positivity
  have hM₂ : 0 < M₂ := by dsimp only [M₂, E₀]; positivity
  refine ⟨D₁ * M₁ + D₂ * M₂, by positivity, ?_⟩
  intro Ω mΩ P hP C₀ T c H hC' hT hc hH B q k hB hq hk hOutLoss u w f g hf hg hA hG
  borelize Conn V
  have hPos := hB.mono Ioc_subset_Icc_self
  intro j R band
  have hR : 0 < R := cylindricalDyadicRadius_pos hH.1 j
  have hRH : 2 * R ≤ H := two_mul_cylindricalDyadicRadius_le hH.1 j
  have hR₀ : R / 2 ∈ Ioc 0 H := ⟨half_pos hR, by linarith⟩
  have hSub : Icc R (2 * R) ⊆ Ioc 0 H := fun _ hx => ⟨hR.trans_le hx.1, hx.2.trans hRH⟩
  let BA (sample : Ω) := ⨆ y : Icc R (2 * R) × Torus2,
    ENNReal.ofReal ((y.1 : ℝ) ^ (κ / 2) * ‖f sample y.1 y.2‖)
  let BG (sample : Ω) := ⨆ y : Icc R (2 * R) × Torus2,
    ENNReal.ofReal ((y.1 : ℝ) ^ (κ / 2) * ‖g sample y.1 y.2‖)
  have hBA : AEMeasurable BA P := band_slice_measurable hR f
    (fun t ht x => (hA t (hSub ht) x).1) (hf.mono fun _ hu => band_continuous hSub hu.1.1)
  have hBG : AEMeasurable BG P := band_slice_measurable hR g
    (fun t ht x => (hG t (hSub ht) x).1) (hg.mono fun _ hu => band_continuous hSub hu.1.1)
  have hbEq : band = fun sample => max (BA sample) (BG sample) := by
    funext sample
    exact iSup_sup_eq
  have hfD : ∀ᵐ sample ∂P, ∀ t ∈ Icc R (2 * R), ∀ x,
      ‖f sample t x‖ ≤ H ^ (-(κ / 16)) *
        ∫ y, torusHeatKernel (t - R / 2) (x - y) * ‖f sample (R / 2) y‖ := by
    filter_upwards [hf] with sample hu
    intro t ht x
    have hs : R / 2 < t := by linarith [ht.1]
    have htH := (hSub ht).2
    have hy := (contDiff_torusLift_slice hu.1.1 hR₀).continuous
    have hCo := band_growth_le S hC' hR₀.1.le hs.le htH hOutLoss
    rw [hu.eq_kernelIntegral_of_pos hPos hq hR₀.1 hs htH x]
    apply band_kernel_norm (sub_pos.mpr hs) _ (continuous_of_continuous_comp_torusProj hy)
    intro y
    exact (Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel S hPos hq
      hR₀.1 hs htH y x).trans (mul_le_mul_of_nonneg_right hCo
        (torusHeatKernel_pos (sub_pos.mpr hs) _).le)
  have hgD : ∀ᵐ sample ∂P, ∀ t ∈ Icc R (2 * R), ∀ x,
      ‖g sample t x‖ ≤ H ^ (-(κ / 16)) *
        ∫ y, torusHeatKernel (t - R / 2) (x - y) * ‖g sample (R / 2) y‖ := by
    filter_upwards [hg] with sample hu
    intro t ht x
    have hs : R / 2 < t := by linarith [ht.1]
    have htH := (hSub ht).2
    have hy := (contDiff_torusLift_slice hu.1.1 hR₀).continuous
    have hn : 1 ≤ H ^ (-(κ / 16)) := by
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_ge hH.1 hH.2 (show -(κ / 16) ≤ 0 by linarith)
    rw [hu.eq_kernelIntegral_of_pos S.inner_rhoStar_left hPos.1 hk hR₀.1 hs htH x]
    apply band_kernel_norm (sub_pos.mpr hs) _ (continuous_of_continuous_comp_torusProj hy)
    intro y
    exact (Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew (higgsAct S)
      S.inner_rhoStar_left hk hR₀.1 hs htH (fun t' ht' => contDiff_torusLift_slice
        (hPos.1.of_le (by simp)) ⟨hR₀.1.trans ht'.1, ht'.2.le.trans htH⟩) y x).trans
      (le_mul_of_one_le_left (torusHeatKernel_pos (sub_pos.mpr hs) _).le hn)
  have hAs (p : ℝ) (hp : 2 ≤ p) (x : Torus2) :
      eLpNorm (fun sample => f sample (R / 2) x) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (M₁ * Real.sqrt p * R ^ (-(κ / 8))) := by
    refine ((hA _ hR₀ x).2 p hp).trans (ENNReal.ofReal_le_ofReal ?_)
    have hSc := band_scale_moment (C := C₁) (p := p)
      (J := Real.sqrt (2 * (Module.finrank ℝ Conn : ℝ)) * K₀) hκ hκ₁ hT hH hR hRH
      (Ioc_subset_Icc_self hc) hC₁.le (mul_nonneg (Real.sqrt_nonneg _) hK₀)
    convert hSc using 1
    ring
  have hGs (p : ℝ) (hp : 2 ≤ p) (x : Torus2) :
      eLpNorm (fun sample => g sample (R / 2) x) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (M₂ * Real.sqrt p * R ^ (-(κ / 8))) := by
    refine ((hG _ hR₀ x).2 p hp).trans (ENNReal.ofReal_le_ofReal ?_)
    have hOne {t : ℝ} (ht : t ∈ Ioc 0 1) : 1 ≤ t ^ (-(κ / 16)) := by
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (show -(κ / 16) ≤ 0 by linarith)
    have hSc := band_scale_moment (C := C₂) (p := p) (c := T)
      (J := Real.sqrt (2 * (Module.finrank ℝ V : ℝ))) hκ hκ₁ hT hH hR hRH
      ⟨hT.1.le, le_rfl⟩ hC₂.le (Real.sqrt_nonneg _)
    refine le_trans ?_ hSc
    have hOne' := one_le_mul_of_one_le_of_one_le (hOne hT) (hOne hH)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (Real.sqrt_nonneg _) hOne') (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hFA := hBand₁ hR hRH hH.2 hM₁ f
    (hf.mono fun _ hu => continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hu.1.1 hR₀).continuous) (fun x => (hA _ hR₀ x).1) hfD hAs hBA
  have hFG := hBand₂ hR hRH hH.2 hM₂ g
    (hg.mono fun _ hu => continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hu.1.1 hR₀).continuous) (fun x => (hG _ hR₀ x).1) hgD hGs hBG
  rw [hbEq]
  refine ⟨hBA.max hBG, fun p hp => ?_⟩
  refine (eLpNorm_mono_enorm_ae (hBA.max hBG).aestronglyMeasurable
    (Eventually.of_forall fun sample => ?_)).trans
    ((eLpNorm_add_le (f := BA) (g := BG)
      (by simpa using ENNReal.ofReal_le_ofReal (one_le_two.trans hp))).trans ?_)
  · simpa only [enorm_eq_self, Pi.add_apply] using
      (max_le le_self_add le_add_self : max (BA sample) (BG sample) ≤ BA sample + BG sample)
  · refine (add_le_add (hFA p hp) (hFG p hp)).trans_eq ?_
    have hPow : 0 ≤ H ^ (κ / 4) := Real.rpow_nonneg hH.1.le _
    rw [← add_mul, ← ENNReal.ofReal_add
      (mul_nonneg (mul_nonneg (mul_nonneg hD₁.le hM₁.le) (Real.sqrt_nonneg _)) hPow)
      (mul_nonneg (mul_nonneg (mul_nonneg hD₂.le hM₂.le) (Real.sqrt_nonneg _)) hPow)]
    congr 2
    ring

/-- Internal (#98; L10852–10892, L14713–14722). At fixed incoming and outgoing
backgrounds the fresh cutoff fields admit outgoing propagations whose weighted
dyadic value bands have Gaussian moments, uniformly on both guarded horizons. -/
theorem exists_completed_fixed_bands_internal (S : YMHSetting n 𝔤 V)
    {ϰ : ℝ} (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1 / 2) :
    ∃ A > (0 : ℝ), ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
      {W : Ω → ℝ → TestDual Noise}, IsCylindricalWiener 𝓕 P W →
      ∀ {C₀ h H : ℝ} {T : ℝ≥0} {z : Split 𝔤 V} {d : Prepared S} {Bext : ℝ → Torus2 → Conn}
        {B : ℝ → Torus2 → Conn} {χ ρ : ℝ → ℝ},
      108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ →
      (T : ℝ) ∈ Ioc 0 (1 / 128) → H ∈ Ioc 0 1 → h ∈ Ico 0 (T : ℝ) →
      IsCapPreparation S C₀ ϰ T z d Bext → IsYMFlowOn S (Icc 0 H) B →
      gronwallPertLoss S C₀ T d.B 2 ≤ ENNReal.ofReal ((T : ℝ) ^ (-(kappaOf ϰ / 16))) →
      gronwallPertLoss S C₀ H B 2 ≤ ENNReal.ofReal (H ^ (-(kappaOf ϰ / 16))) →
      χ ∈ dyadicCutoffClass → ρ ∈ mollifierClass →
      ∃ (q : Kernel Conn) (k : Kernel V) (U UH : Ω → ℝ → TestDual Conn)
        (ZA Z : Ω → ℝ → TestDual V) (f : Ω → ℝ → Torus2 → Conn) (g : Ω → ℝ → Torus2 → V),
        IsCovHeatKernelCurv S S.bracket H B q ∧ IsCovHeatKernel (higgsAct S) H B k ∧
        (∀ᵐ sample ∂P,
          IsLinearLimit ϰ (T - h) χ ρ (modWindowQ d h) (modWindowP d h) (W sample)
            (U sample) (ZA sample) ∧
          IsLinearLimit ϰ T χ ρ d.q d.p (W sample) (UH sample) (Z sample) ∧
          IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) H B (U sample (T - h)) (f sample) ∧
          IsCovHeatPropagation (higgsAct S) (kappaOf ϰ) H B (Z sample T) (g sample)) ∧
        ∀ j : ℕ,
          let R := cylindricalDyadicRadius H j
          let band (sample : Ω) := ⨆ y : Icc R (2 * R) × Torus2,
            max (ENNReal.ofReal ((y.1 : ℝ) ^ (kappaOf ϰ / 2) * ‖f sample y.1 y.2‖))
              (ENNReal.ofReal ((y.1 : ℝ) ^ (kappaOf ϰ / 2) * ‖g sample y.1 y.2‖))
          AEMeasurable band P ∧ ∀ p ≥ (2 : ℝ), eLpNorm band (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (A * Real.sqrt p * H ^ (kappaOf ϰ / 4)) *
              ENNReal.ofReal R ^ (kappaOf ϰ / 100) := by
  classical
  let κ := kappaOf ϰ
  let K₀ := max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)
  have hK₀ : 1 ≤ K₀ := le_max_left _ _
  obtain ⟨C₁, hC₁, hPoint⟩ := band_connection_point (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨C₂, hC₂, hHiggs⟩ := band_higgs_slice S
  obtain ⟨A, hA₀, hFinish⟩ := band_finish S hκ hκ₁ hC₁ hC₂
  refine ⟨A, hA₀, ?_⟩
  intro Ω mΩ P _ 𝓕 W hW C₀ h H T z d Bext B χ ρ hC hT hH hh hd hB hInLoss hOutLoss hχ hρ
  borelize Conn V
  have hκ' : κ < 1 := hκ₁.trans (by norm_num)
  have hκ₂ : κ ≤ 2 := hκ'.le.trans (by norm_num)
  have hT₁ : (T : ℝ) ≤ 1 := hT.2.trans (by norm_num)
  have hC' : 2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ := by
    linarith [norm_nonneg S.bracket.toContinuousBilinearMap]
  have hPos := hB.mono Ioc_subset_Icc_self
  obtain ⟨q, hq⟩ := (Proofs.exists_isCovHeatKernelCurv_and_unique_on_of_smooth_skewAction
    S S.bracket S.inner_bracket_left hPos.1).1
  obtain ⟨k, hk⟩ := (exists_isCovHeatKernel_and_unique_on_of_smooth_skewAction
    (higgsAct S) S.inner_rhoStar_left hPos.1).1
  obtain ⟨_, pₑ, UH, Z, _, hpₑ, hWhole, _, hZRows⟩ :=
    hd.1.exists_ae_rough_restart_tested_limits_internal hW hT.2 hd.2.1 hd.2.2.1 hχ hρ
  obtain ⟨_, _, _, _, _, _, _, _, hI, _, _, _, _, _, _, hqi, _, hpi⟩ := hd.1
  let c : ℝ := (T : ℝ) - h
  let B' (r : ℝ) := d.B (h + r)
  have hc : c ∈ Ioc 0 (1 / 128) := ⟨sub_pos.mpr hh.2, (sub_le_self _ hh.1).trans hT.2⟩
  have hqi' : IsCovHeatKernelCurv S S.bracket c B' (modWindowQ d h) :=
    IsCovHeatKernelCurv.comp_const_add S S.bracket hh.1 hqi
  have hpi' : IsCovHeatKernel (higgsAct S) c B' (modWindowP d h) :=
    IsFundamentalSolOn.comp_const_add hh.1 hpi
  obtain ⟨A₀, hI'⟩ : ∃ A₀, IsInitialClassFlow S κ c A₀ B' := by
    rcases hh.1.eq_or_lt with he | he
    · exact ⟨d.A₀, by simpa only [B', c, ← he, zero_add, sub_zero] using hI⟩
    · have hB' : IsYMFlowOn S (Icc 0 c) B' :=
        (hI.1.2.1.comp_const_add h).mono fun r hr =>
          show h + r ∈ Ioc 0 (T : ℝ) from ⟨by linarith [hr.1], by linarith [hr.2]⟩
      obtain ⟨a, _, ha⟩ := hB'.exists_isInitialClassFlow_of_Icc hκ hc.1
        (hc.2.trans (by norm_num))
      exact ⟨a, ha⟩
  have hEx : ∀ᵐ sample ∂P, ∃ U ZA,
      IsLinearLimit ϰ c χ ρ (modWindowQ d h) (modWindowP d h) (W sample) U ZA := by
    filter_upwards [Proofs.ae_cutoffLinearSum_closed_negHolderLimit S hW hκ hκ' hc.1 hc.2
      hI' hqi' hpi' hχ hρ] with sample hL
    obtain ⟨a, b, U, Z, hab, hRep, hu, hu₀, hz, hz₀, hA, hZ⟩ := hL
    exact ⟨U, Z, hu, hu₀, hz, hz₀, a, b, fun m =>
      ⟨(hab m).2.1, (hab m).2.2.2, (hab m).1, (hab m).2.2.1, hRep m⟩, hA, hZ⟩
  let U (sample : Ω) : ℝ → TestDual Conn := if e : ∃ u z,
    IsLinearLimit ϰ c χ ρ (modWindowQ d h) (modWindowP d h) (W sample) u z then e.choose else 0
  let ZA (sample : Ω) : ℝ → TestDual V := if e : ∃ u z,
    IsLinearLimit ϰ c χ ρ (modWindowQ d h) (modWindowP d h) (W sample) u z then
      e.choose_spec.choose else 0
  have hWindow : ∀ᵐ sample ∂P,
      IsLinearLimit ϰ c χ ρ (modWindowQ d h) (modWindowP d h) (W sample) (U sample) (ZA sample) :=
    hEx.mono fun _ he => by simpa only [U, ZA, dite_eq_left he] using he.choose_spec.choose_spec
  let u (sample : Ω) := U sample c
  let w (sample : Ω) := Z sample T
  have hExf : ∀ᵐ sample ∂P, ∃ f, IsCovHeatPropagationCurv S S.bracket κ H B (u sample) f := by
    filter_upwards [hWindow] with sample hu
    exact (existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc S hκ hκ₁ hH.1 hH.2 hB
      (hu.1.1 c ⟨hc.1.le, le_rfl⟩)).1
  have hExg : ∀ᵐ sample ∂P, ∃ g, IsCovHeatPropagation (higgsAct S) κ H B (w sample) g := by
    filter_upwards [hWhole] with sample hz
    exact (completed_smooth_scalar_propagation_internal S hκ hκ₁ hH hB
      (hz.2.2.1.1 T ⟨T.coe_nonneg, le_rfl⟩)).1
  let f (sample : Ω) : ℝ → Torus2 → Conn :=
    if e : ∃ f, IsCovHeatPropagationCurv S S.bracket κ H B (u sample) f then e.choose else 0
  let g (sample : Ω) : ℝ → Torus2 → V :=
    if e : ∃ g, IsCovHeatPropagation (higgsAct S) κ H B (w sample) g then e.choose else 0
  have hf : ∀ᵐ sample ∂P, IsCovHeatPropagationCurv S S.bracket κ H B (u sample) (f sample) :=
    hExf.mono fun _ e => by simpa only [f, dite_eq_left e] using e.choose_spec
  have hg : ∀ᵐ sample ∂P, IsCovHeatPropagation (higgsAct S) κ H B (w sample) (g sample) :=
    hExg.mono fun _ e => by simpa only [g, dite_eq_left e] using e.choose_spec
  refine ⟨q, k, U, UH, ZA, Z, f, g, hq, hk, hWindow.and (hWhole.and (hf.and hg)), ?_⟩
  have hPosₑ : IsYMFlowOn S (Ioc 0 (T : ℝ)) Bext := hd.2.2.1.1.2.1.mono
    (Ioc_subset_Ioc_right (by linarith [T.coe_nonneg]))
  have hpₑ' : IsCovHeatKernel (higgsAct S) (T : ℝ) Bext pₑ :=
    IsFundamentalSolOn.mono_horizon (by linarith [T.coe_nonneg]) hpₑ
  have hA (b : ℝ) (hb : b ∈ Ioc 0 H) (x : Torus2) :
      AEStronglyMeasurable (fun sample => f sample b x) P ∧
      ∀ p ≥ (2 : ℝ), eLpNorm (fun sample => f sample b x) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Real.sqrt p * (Real.sqrt (2 * (Module.finrank ℝ Conn : ℝ)) *
          ((T : ℝ) ^ (-(κ / 16)) * (K₀ * H ^ (-(κ / 16)))) *
          Real.sqrt (C₁ * min (Real.log ((c + b) / b)) (c / b)))) := by
    obtain ⟨L, hL, hLq, hLB, _⟩ := exists_curvatureKernel_closed_source_slice_bracket S
      (half_pos hb.1) (half_lt_self hb.1) hb.2 hB hq x
    have hLim := fun y => completed_band_source_limit (half_pos hb.1) hL hLq y
    have hBnd (y : Torus2) : ‖L 0 y‖ ≤ K₀ * H ^ (-(κ / 16)) * torusHeatKernel b (x - y) := by
      refine (hLB 0 ⟨le_rfl, (half_pos hb.1).le⟩ y).trans ?_
      rw [sub_zero]
      refine mul_le_mul_of_nonneg_right ?_ (torusHeatKernel_pos hb.1 _).le
      have hM := ENNReal.toReal_mono ENNReal.ofReal_ne_top hOutLoss
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hH.1.le _)] at hM
      exact (curvatureHeatGradientFactor_le_gronwallPertLoss_toReal S hH.1 hB hb.1 hb.2 hC).trans
        (mul_le_mul_of_nonneg_left hM (zero_le_one.trans hK₀))
    have hqB (s : ℝ) (hs : s ∈ Ioo 0 c) (y a : Torus2) :
        ‖modWindowQ d h s y c a‖ ≤ (T : ℝ) ^ (-(κ / 16)) * torusHeatKernel (c - s) (a - y) := by
      have hsT : h + s < (T : ℝ) := by linarith [hs.2]
      rw [show c - s = (T : ℝ) - (h + s) by dsimp only [c]; ring]
      simp only [modWindowQ, show h + c = (T : ℝ) by dsimp only [c]; ring]
      exact (Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel S hI.1.2.1 hqi
        (add_pos_of_nonneg_of_pos hh.1 hs.1) hsT le_rfl y a).trans
        (mul_le_mul_of_nonneg_right
          (band_growth_le S hC' (by linarith [hh.1, hs.1]) hsT.le le_rfl hInLoss)
          (torusHeatKernel_pos (sub_pos.mpr hsT) _).le)
    obtain ⟨hM, hP⟩ := hPoint hW S hκ hκ' hc hb.1
      (by linarith [hc.2, hb.2, hH.2]) (Real.rpow_nonneg T.coe_nonneg _)
      (mul_nonneg (zero_le_one.trans hK₀) (Real.rpow_nonneg hH.1.le _)) hI' hqi' hpi' hqB hχ hρ
      u (hWindow.mono fun sample he => ⟨U sample, ZA sample, he, rfl⟩) x
      (contDiff_torusLift_slice hL ⟨le_rfl, (half_pos hb.1).le⟩) hBnd
    have hEq : (fun sample => f sample b x) =ᵐ[P] fun sample => pairKernel (u sample) (L 0) :=
      hf.mono fun _ he => he.apply_eq_pairKernel_sourceSlice hB hq hκ hκ₂ hb.1 hb.2 hLim
    exact ⟨hM.congr hEq.symm, fun p hp => (eLpNorm_congr_ae hEq).le.trans (hP p hp)⟩
  have hG := hHiggs hW hκ hκ' ⟨hT.1, hT₁⟩ hH hPosₑ hpₑ' hB hk w g hg
    (hZRows T ⟨T.coe_nonneg, le_rfl⟩)
  exact hFinish hC' ⟨hT.1, hT₁⟩ ⟨hc.1, sub_le_self _ hh.1⟩ hH hB hq hk hOutLoss
    u w f g hf hg hA hG

end YangMillsGlobal.Modified
