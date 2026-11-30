/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.ModifiedSecondFluctuations

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import YangMillsGlobal.Deterministic.IterationParameters
import YangMillsGlobal.Frozen.Section5.DeterministicDecrease
import YangMillsGlobal.Global.AdmissibleRestartSmallness
import YangMillsGlobal.Global.ModifiedForecastMomentsFour
import YangMillsGlobal.Global.ModifiedForecastMomentsTwo
import YangMillsGlobal.Global.ModifiedRareEvents
import YangMillsGlobal.Global.ModifiedRareErrors
import YangMillsGlobal.Global.ModifiedRareErrorsTwo
import YangMillsGlobal.Global.OneStepEstimates
import YangMillsGlobal.Global.OrdinaryCertificateSize
import YangMillsGlobal.Global.OrdinaryCloseAndSelectTwo
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.SmoothData.TimeScaleEstimates
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.CovariantIntegral
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Uniform second-group fluctuation estimate on modified runs -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal.Modified

open Proofs

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "vol" => (volume : Measure Torus2) univ

private theorem active_half {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients}
    {b : RestartState S ϰ a ε δ γ₀} (h : plannedHalf D k b ≠ 0) :
    let T := stateCap S ϰ a ε δ γ₀ b
    plannedHalf D k b = T / 2 ∧ decrease D k b T ≤ (16 * k.Cchange + 1) * (T : ℝ)⁻¹ := by
  intro T
  dsimp only [plannedHalf, halfDelay] at h ⊢
  split_ifs at h ⊢ with hc
  · exact ⟨rfl, hc.1⟩
  · exact (h rfl).elim

private theorem active_dissipation (D : ModifiedData S ϰ a ε δ γ₀)
    (k : Coefficients) (b : RestartState S ϰ a ε δ γ₀)
    (hChange : 0 ≤ k.Cchange) (hc₄ : 0 ≤ k.c₄) (hcᵣ : 0 ≤ k.cᵣ)
    (hActive : plannedHalf D k b ≠ 0) :
    let T : ℝ := stateCap S ϰ a ε δ γ₀ b
    Real.sqrt (∫ s in Ioc 0 T, ∫ x, ‖covDivCurvature S ((D.base.plan b).Bplus s) x‖ ^ 2) ≤
      Real.sqrt (16 * k.Cchange + 1) * T ^ (-(1 / 2 : ℝ)) := by
  intro T
  let d := D.base.plan b
  let I := ∫ s in Ioc 0 T, ∫ x : Torus2, ‖covDivCurvature S (d.Bplus s) x‖ ^ 2
  have hI : 0 ≤ I := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hDec : 2 * I ≤ decrease D k b T := by
    unfold decrease deterministicDecrease
    dsimp only
    have hR : 0 ≤ (if 1 ≤ (eLpNorm b.val.1.Hplus (ENNReal.ofReal (rOf ϰ)) volume).toReal
        then k.cᵣ * (eLpNorm b.val.1.Hplus (ENNReal.ofReal (rOf ϰ)) volume).toReal ^
          (3 + 2 : ℝ) * T else 0) := by
      split <;> positivity [NNReal.coe_nonneg (stateCap S ϰ a ε δ γ₀ b)]
    have hQ : 0 ≤ (if 1 ≤ (eLpNorm b.val.1.Hplus 4 volume).toReal then
        max (k.γ₁ * (eLpNorm (D.large b T) 4 volume).toReal ^ (k.γ₁ - 4) *
          higgsFourDissipation S T (d.B + d.C) (D.large b))
          (k.c₄ * (eLpNorm b.val.1.Hplus 4 volume).toReal ^ (k.γ₁ + 2) * T) else 0) := by
      split
      · exact le_trans (by positivity [NNReal.coe_nonneg (stateCap S ϰ a ε δ γ₀ b)])
          (le_max_right _ _)
      · exact le_rfl
    change 2 * I ≤ _
    linarith only [hR, hQ]
  have hBound := hDec.trans (active_half hActive).2
  have hT : 0 ≤ T := NNReal.coe_nonneg _
  change Real.sqrt I ≤ _
  rw [Real.rpow_neg hT, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (by linarith only [hBound, hI])

private theorem smooth_curvature_budgets (S : YMHSetting n 𝔤 V)
    {C₀ a T : ℝ} (hC₀ : 0 ≤ C₀) (hT : 0 < T) {B : ℝ → Torus2 → Conn}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    (hLoss : gronwallPertLoss S C₀ T B 100 ≤ ENNReal.ofReal (T ^ (-a))) :
    let F s x := twoFormNorm (curvature S (B s) x)
    (eLpNorm (fun s => s ^ (1 / 2 : ℝ) * (eLpNorm (F s) ⊤ volume).toReal)
        2 (volume.restrict (Ioc 0 T))).toReal ≤ T ^ (-a) ∧
    (eLpNorm (F T) 2 volume).toReal ≤ (vol ^ (1 / 2 : ℝ)).toReal * T ^ (-1 - a) := by
  intro F
  let G s := curvature S (B s)
  have hFc (s : ℝ) (hs : s ∈ Icc 0 T) : AEStronglyMeasurable (F s) volume := by
    have h := (continuous_curvature_zero_one S
      ((contDiff_torusLift_slice hB.1 hs).of_le (by simp))).norm
    simpa only [F, twoFormNorm_curvature_eq_norm] using h.aestronglyMeasurable
  have hN : curvNorm S B G 0 T 0 ≤ ENNReal.ofReal (T ^ (-a)) := by
    let M := 1 + curvNorm S B G 0 T 2
    have hM : 1 ≤ M := le_self_add
    calc
      _ ≤ M := (curvNorm_mono_k S B G 0 T (by decide : 0 ≤ 2)).trans le_add_self
      _ ≤ M ^ (100 : ℕ) := by
        simpa only [pow_one] using pow_le_pow_right₀ hM (by decide : (1 : ℕ) ≤ 100)
      _ ≤ _ := (le_mul_of_one_le_left' (one_le_gronwallFactor hC₀ G 0 T)).trans hLoss
  constructor
  · let f s := s ^ (1 / 2 : ℝ) * (eLpNorm (F s) ⊤ volume).toReal
    by_cases hf : AEStronglyMeasurable f (volume.restrict (Ioc 0 T))
    · have hh (s : ℝ) (hs : s ∈ Ioc 0 T) :
          ‖f s‖ₑ ≤ weightedTwoFormSup S B G [] (1 / 2) 0 s := by
        let U := ⨆ x : Torus2, ENNReal.ofReal (F s x)
        have hF (x : Torus2) : 0 ≤ F s x := Real.sqrt_nonneg _
        have hu : eLpNorm (F s) ⊤ volume ≤ U := by
          rw [eLpNorm_exponent_top (hFc s (Ioc_subset_Icc_self hs))]
          exact eLpNormEssSup_le_of_ae_enorm_bound (ae_of_all _ fun x => by
            rw [← ofReal_norm, Real.norm_of_nonneg (hF x)]
            exact le_iSup (fun y => ENNReal.ofReal (F s y)) x)
        have hn : 0 ≤ s ^ (1 / 2 : ℝ) := Real.rpow_nonneg hs.1.le _
        rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg hn ENNReal.toReal_nonneg),
          ENNReal.ofReal_mul hn, weightedTwoFormSup, sub_zero]
        apply mul_le_mul_right
        exact ENNReal.ofReal_toReal_le.trans hu
      have he : eLpNorm f 2 (volume.restrict (Ioc 0 T)) ≤ curvNorm S B G 0 T 0 := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf,
          curvNorm_eq_Ioc]
        simp only [ENNReal.toReal_ofNat]
        change (∫⁻ s in Ioc 0 T, ‖f s‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ _
        simp only [Finset.sum_range_one, covariantDerivativeWords, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_zero, zero_add, zero_div]
        apply le_add_of_le_of_nonneg _ bot_le
        exact ENNReal.rpow_le_rpow (setLIntegral_mono' measurableSet_Ioc fun s hs =>
          ENNReal.rpow_le_rpow (hh s hs) (by norm_num)) (by norm_num)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (he.trans hN)).trans_eq
        (ENNReal.toReal_ofReal (Real.rpow_nonneg hT.le _))
    · change (eLpNorm f 2 _).toReal ≤ _
      rw [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.toReal_top]
      exact Real.rpow_nonneg hT.le _
  · have hFlow := hB.mono (Ioc_subset_Icc_self : Ioc (0 : ℝ) T ⊆ Icc 0 T)
    have hF (x : Torus2) : ENNReal.ofReal (F T x) ≤ ENNReal.ofReal (T ^ (-1 - a)) := by
      refine (le_iSup (fun y => ENNReal.ofReal (F T y)) x).trans
        ((iSup_twoFormNorm_curvature_le_inv_mul_curvNorm S hFlow ⟨hT, le_rfl⟩).trans ?_)
      refine (mul_le_mul' le_rfl hN).trans_eq ?_
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hT.le), ← Real.rpow_neg_one T, ← Real.rpow_add hT]
      rfl
    have hh := eLpNorm_le_of_ae_enorm_bound (p := 2) (hFc T ⟨hT.le, le_rfl⟩)
      (ae_of_all _ fun x => by
        rw [← ofReal_norm, Real.norm_of_nonneg (show 0 ≤ F T x from Real.sqrt_nonneg _)]
        exact hF x)
    simp only [ENNReal.toReal_ofNat, ← one_div, smul_eq_mul] at hh
    have hVol : vol ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (measure_ne_top _ _)
    have hd := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVol) hh
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hT.le _)] at hd
    exact hd.trans_eq (mul_comm _ _)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem initial_higgs_four {r g T : ℝ} (hr : 4 ≤ r) (hg : 0 ≤ g) (hT : T ∈ Ioc 0 1)
    {h : Torus2 → V} (hh : MemLp h (ENNReal.ofReal r) volume)
    (hData : ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * eLpNorm h (ENNReal.ofReal r) volume ≤
      ENNReal.ofReal (T ^ g)) :
    (eLpNorm h 4 volume).toReal ≤ (vol ^ (1 / 4 - r⁻¹)).toReal * T ^ (-(1 / 2 : ℝ)) := by
  have hr₀ : 0 ≤ r := by linarith
  have hr₄ : (4 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hr
  let U := vol ^ (1 / 4 - r⁻¹)
  have hU : U ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg
    (sub_nonneg.mpr (by simpa only [one_div] using inv_anti₀ (by norm_num) hr)) (measure_ne_top _ _)
  have hData' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hData
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hT.1.le _),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hT.1.le _)] at hData'
  have hR : (eLpNorm h (ENNReal.ofReal r) volume).toReal ≤ T ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hT.1.le, ← one_div]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hT.1 _)).mpr
    rw [mul_comm]
    exact hData'.trans (Real.rpow_le_one hT.1.le hT.2 hg)
  have h4 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hr₄ (μ := volume) hh.aestronglyMeasurable
  simp only [ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hr₀, one_div r] at h4
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hh.eLpNorm_ne_top hU) h4
  rw [ENNReal.toReal_mul] at hreal
  exact (hreal.trans_eq (mul_comm _ _)).trans
    (mul_le_mul_of_nonneg_left hR ENNReal.toReal_nonneg)

private theorem active_derivative_scale {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients}
    {C₀ K : ℝ} (hC₀ : 0 ≤ C₀) (hK : 0 < K) (hParams : IterationParameterBounds γ₀ k.γ₁ a ϰ)
    (hChange : 0 ≤ k.Cchange) (hc₄ : 0 ≤ k.c₄) (hcᵣ : 0 ≤ k.cᵣ)
    (b : RestartState S ϰ a ε δ γ₀) (hActive : plannedHalf D k b ≠ 0) :
    let T : ℝ := stateCap S ϰ a ε δ γ₀ b
    let d := D.base.plan b
    let M := (vol ^ (1 / 4 - (rOf ϰ)⁻¹)).toReal
    let L := 2 * K * Real.sqrt (16 * k.Cchange + 1) + K +
      K * ((vol ^ (1 / 2 : ℝ)).toReal + K * M ^ (k.γ₁ / 2))
    T ∈ Ioc 0 1 → IsSmoothYMFlowFrom S b.val.1.Aplus d.Bplus →
    PreparedSlabBounds S C₀ ϰ a γ₀ T b.val.1 d →
    (∃ h, deterministicIterationCurvatureDerivativeBound S (rOf ϰ) γ₀ k.γ₁ a K T T d.Bplus
      (d.B + d.C) (fun y => S.ρ (d.g 0 y) (b.val.1.Hplus y)) h) →
    eLpNorm (covDivCurvature S (d.B T + d.C T)) 2 volume ≤
      ENNReal.ofReal (L * T ^ (-3 / 2 + 3 * kappaOf ϰ)) := by
  intro T d M L hT hSmooth hSlab hDerivative
  obtain ⟨h, hh⟩ := hDerivative
  have hDis := active_dissipation D k b hChange hc₄ hcᵣ hActive
  have hB : IsYMFlowOn S (Icc 0 T) d.Bplus := hSmooth.1.mono Icc_subset_Ici_self
  obtain ⟨hTime, hF⟩ := smooth_curvature_budgets S hC₀ hT.1 hB hSlab.2.2.2.2.1
  let h₀ y := S.ρ (d.g 0 y) (b.val.1.Hplus y)
  have hH : (eLpNorm h₀ 4 volume).toReal ≤ M * T ^ (-(1 / 2 : ℝ)) :=
    initial_higgs_four hParams.r_ge_four (by linarith [hParams.gammaZero_gt]) hT
      hSlab.2.2.1.1 hSlab.2.2.2.2.2.2.1
  have hγ : 0 ≤ k.γ₁ / 2 := by linarith [hParams.gammaOne_gt]
  have hDrop : Real.sqrt ((eLpNorm h₀ 4 volume).toReal ^ k.γ₁ -
      (eLpNorm (h T) 4 volume).toReal ^ k.γ₁) ≤ M ^ (k.γ₁ / 2) * T ^ (-(k.γ₁ / 4)) := by
    calc
      _ ≤ Real.sqrt ((eLpNorm h₀ 4 volume).toReal ^ k.γ₁) :=
        Real.sqrt_le_sqrt (sub_le_self _ (Real.rpow_nonneg ENNReal.toReal_nonneg _))
      _ = (eLpNorm h₀ 4 volume).toReal ^ (k.γ₁ / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ENNReal.toReal_nonneg]
        congr 1
        ring
      _ ≤ (M * T ^ (-(1 / 2 : ℝ))) ^ (k.γ₁ / 2) :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg hH hγ
      _ = _ := by
        rw [Real.mul_rpow ENNReal.toReal_nonneg (Real.rpow_nonneg hT.1.le _),
          ← Real.rpow_mul hT.1.le]
        congr 2
        ring
  let e := -3 / 2 + 3 * kappaOf ϰ
  let g := (γ₀ - 2) / 50 - 2 * a - 2 / rOf ϰ
  have ha := hParams.a_pos
  have hκ := hParams.kappa_le_a
  have hγ₁ := hParams.gammaOne_gt
  have hR : 2 / rOf ϰ = 2 * (1 / rOf ϰ) := by ring
  have hg₁ : e ≤ -1 - a := by dsimp only [e]; linarith [hParams.current_small_case]
  have hg₂ : e ≤ -3 / 2 + g := by
    dsimp only [e, g]; rw [hR]
    linarith only [hParams.regular_smallness_gain, hκ, ha, hγ₁]
  have hg₃ : e ≤ -3 / 2 + g - a := by
    dsimp only [e, g]; rw [hR]
    linarith only [hParams.regular_smallness_gain, hκ, ha, hγ₁]
  have hg₄ : e ≤ -1 / 2 + g - k.γ₁ / 4 := by
    dsimp only [e, g]; rw [hR]
    linarith only [hParams.regular_smallness_gain, hκ, ha, hγ₁]
  have hOne : 1 ≤ T ^ (-a) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hT.1 hT.2 (neg_nonpos.mpr ha.le)
  have hTime' := (add_le_add hOne hTime).trans_eq
    (show T ^ (-a) + T ^ (-a) = 2 * T ^ (-a) by ring)
  have hMono {a b : ℝ} (h : a ≤ b) := Real.rpow_le_rpow_of_exponent_ge hT.1 hT.2 h
  have he₀ : 0 ≤ T ^ e := Real.rpow_nonneg hT.1.le _
  have hT₀ : 0 ≤ T := hT.1.le
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hvol : 0 ≤ (vol ^ (1 / 2 : ℝ)).toReal := ENNReal.toReal_nonneg
  have hSqrt : 0 ≤ Real.sqrt (16 * k.Cchange + 1) := Real.sqrt_nonneg _
  unfold deterministicIterationCurvatureDerivativeBound at hh
  obtain ⟨hFin, hBound⟩ := hh
  refine (ENNReal.ofReal_toReal hFin.ne).symm.le.trans (ENNReal.ofReal_le_ofReal ?_)
  refine hBound.trans ?_
  change K * T ^ (-(1 / 2 : ℝ)) * _ * _ + K * T ^ (-(3 / 2 : ℝ) + g) +
    K * T ^ (-(1 / 2 : ℝ) + g) * (_ + K * _) ≤ L * T ^ e
  calc
    _ ≤ K * T ^ (-(1 / 2 : ℝ)) * (2 * T ^ (-a)) *
          (Real.sqrt (16 * k.Cchange + 1) * T ^ (-(1 / 2 : ℝ))) +
        K * T ^ (-(3 / 2 : ℝ) + g) + K * T ^ (-(1 / 2 : ℝ) + g) *
          ((vol ^ (1 / 2 : ℝ)).toReal * T ^ (-1 - a) +
            K * (M ^ (k.γ₁ / 2) * T ^ (-(k.γ₁ / 4)))) := by
      gcongr
    _ = (2 * K * Real.sqrt (16 * k.Cchange + 1)) * T ^ (-1 - a) +
        K * T ^ (-3 / 2 + g) + K * ((vol ^ (1 / 2 : ℝ)).toReal * T ^ (-3 / 2 + g - a) +
          K * M ^ (k.γ₁ / 2) * T ^ (-1 / 2 + g - k.γ₁ / 4)) := by
      rw [show -3 / 2 + g - a = -(1 / 2 : ℝ) + g + (-1 - a) by ring,
        show -1 - a = -(1 / 2 : ℝ) + (-a + -(1 / 2)) by ring,
        show -1 / 2 + g - k.γ₁ / 4 = -(1 / 2 : ℝ) + g + -(k.γ₁ / 4) by ring,
        show -3 / 2 + g = -(3 / 2 : ℝ) + g by ring]
      simp only [Real.rpow_add hT.1]
      ring
    _ ≤ (2 * K * Real.sqrt (16 * k.Cchange + 1)) * T ^ e + K * T ^ e +
        K * ((vol ^ (1 / 2 : ℝ)).toReal * T ^ e + K * M ^ (k.γ₁ / 2) * T ^ e) := by
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (hMono hg₁) (by positivity))
        (mul_le_mul_of_nonneg_left (hMono hg₂) hK.le))
        (mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (hMono hg₃) hvol)
          (mul_le_mul_of_nonneg_left (hMono hg₄) (by positivity))) hK.le)
    _ = _ := by dsimp only [L]; ring

private theorem measurable_second_rows (S : YMHSetting n 𝔤 V)
    {X : Type*} [MeasurableSpace X] {A v : X → Torus2 → Conn}
    (hA : Measurable[_, borel Conn] (Function.uncurry A))
    (hv : Measurable[_, borel Conn] (Function.uncurry v)) :
    ∃ K Q : X → ℝ, Measurable K ∧ Measurable Q ∧ ∀ x,
      ContDiff ℝ 1 (A x ∘ torusProj) → ContDiff ℝ 1 (v x ∘ torusProj) →
      K x = transferAddedTerms S (A x) (v x) ∧
      Q x = ∫ y, ‖covariantCurl S (A x) (v x) y‖ ^ 2 := by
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
  have hI {f : X × Torus2 → ℝ} (hf : Measurable f) :
      Measurable (fun x => ∫ y, f (x, y)) :=
    (hf.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  let Q (x : X) := ∫ y, ‖J (x, y)‖ ^ 2
  refine ⟨K, Q, (((hI (hF.inner (hBr hv))).const_mul 2).add
    ((hI (hF.inner hJ)).const_mul 2)).add (hI (hJ.norm.pow_const 2)), hI (hJ.norm.pow_const 2), ?_⟩
  intro x hAs hvs
  have hDbEq (i j : Fin 2) (y : Torus2) :
      Db i j (x, y) = torusPartial i (fun z => A x z j) y :=
    (cA j).partial_eq rfl i y
      (CertificateSize.differentiableAt_torusLine ((pr j).contDiff.comp hAs) i y)
  have hDvEq (i j : Fin 2) (y : Torus2) :
      Dv i j (x, y) = covD S.bracket (A x) i (fun z => v x z j) y :=
    CertificateSize.Field.covariant_eq S.bracket A' (cv j) rfl rfl i y
      (CertificateSize.differentiableAt_torusLine ((pr j).contDiff.comp hvs) i y)
  have hFEq (y : Torus2) : F (x, y) = curvature S (A x) y 0 1 := by
    simp only [F, hDbEq, curvature, bracket]
  have hJEq (y : Torus2) : J (x, y) = covariantCurl S (A x) (v x) y := by
    simp only [J, hDvEq, covariantCurl]
  simp only [K, Q, hFEq, hJEq, bracket, transferAddedTerms, and_self]

private theorem moment_jet_majorant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T κ p N : ℝ} (hT : T ∈ Ioc 0 1) (hκ : κ ∈ Icc 0 (1 / 2)) (hp : 1 ≤ p) (hN : 0 ≤ N)
    {B : Torus2 → Conn} {v : Ω → Torus2 → Conn} {X : Ω → ℝ≥0∞} (hX : AEMeasurable X P)
    (hNorm : eLpNorm (fun x => ENNReal.ofReal (T ^ (-(κ / 5))) * X x)
      (ENNReal.ofReal (2 * p)) P ≤ ENNReal.ofReal (N * Real.sqrt (2 * p)))
    (hJet : ∀ᵐ x ∂P, ∀ (i : Fin 2) (y : Torus2),
      ENNReal.ofReal ((T / 2) ^ (κ / 2)) * ‖v x y‖ₑ ≤ X x ∧
      ENNReal.ofReal ((T / 2) ^ ((1 + κ) / 2)) * ‖covDOneForm S.bracket B i (v x) y‖ₑ ≤ X x) :
    ∃ Z : Ω → ℝ, (∀ᵐ x ∂P, 0 ≤ Z x ∧ ∀ y,
      ‖covariantCurl S B (v x) y‖ ≤ (4 * T ^ (-((1 + κ) / 2))) * Z x ∧
      ‖v x y‖ ≤ (2 * T ^ (-(κ / 2))) * Z x) ∧
      eLpNorm (fun x => Z x ^ 2) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal ((N * Real.sqrt (2 * p)) ^ 2) := by
  let w := ENNReal.ofReal (T ^ (-(κ / 5)))
  let Y x := w * X x
  have hw : 1 ≤ w := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hT.1 hT.2
      (by linarith [hκ.1]))
  have hY : AEMeasurable Y P := aemeasurable_const.mul hX
  have hp₀ : 0 < 2 * p := by linarith
  have hFin : ∀ᵐ x ∂P, Y x ≠ ⊤ := by
    have hL := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (p := ENNReal.ofReal (2 * p))
      (ENNReal.ofReal_pos.mpr hp₀).ne' ENNReal.ofReal_ne_top hY.aestronglyMeasurable).mp
        (hNorm.trans_lt ENNReal.ofReal_lt_top)
    have hM : AEMeasurable (fun x => Y x ^ (2 * p)) P := hY.pow_const _
    simp only [ENNReal.toReal_ofReal hp₀.le, enorm_eq_self] at hL
    filter_upwards [ae_lt_top' hM hL.ne] with x hx ht
    exact hx.ne (by rw [ht, ENNReal.top_rpow_of_pos hp₀])
  refine ⟨fun x => (Y x).toReal, ?_, ?_⟩
  · filter_upwards [hFin, hJet] with x hx hJ
    refine ⟨ENNReal.toReal_nonneg, fun y => ?_⟩
    have hXY : X x ≤ Y x := le_mul_of_one_le_left' hw
    have hvy := forecast_jet_unweight_internal hT (norm_nonneg (v x y)) (le_rfl (a := κ / 2))
      (by linarith [hκ.2]) hx (by simpa only [ofReal_norm] using (hJ 0 y).1.trans hXY)
    have hDy (i j : Fin 2) : ‖covD S.bracket B i (fun y => v x y j) y‖ ≤
        2 * (Y x).toReal * T ^ (-((1 + κ) / 2)) :=
      (PiLp.norm_apply_le (covDOneForm S.bracket B i (v x) y) j).trans
        (forecast_jet_unweight_internal hT (norm_nonneg _) (le_rfl (a := (1 + κ) / 2))
          (by linarith [hκ.2]) hx (by simpa only [ofReal_norm] using (hJ i y).2.trans hXY))
    refine ⟨(norm_sub_le _ _).trans ((add_le_add (hDy 0 1) (hDy 1 0)).trans_eq ?_), ?_⟩
    · ring
    · exact hvy.trans_eq (by ring)
  · have hEq : (fun x => ENNReal.ofReal ((Y x).toReal ^ (2 : ℕ))) =ᵐ[P]
        (fun x => ‖Y x‖ₑ ^ (2 : ℝ)) := by
      filter_upwards [hFin] with x hx
      change ENNReal.ofReal ((Y x).toReal ^ (2 : ℕ)) = (Y x) ^ (2 : ℝ)
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx, ENNReal.rpow_two]
    rw [← eLpNorm_ofReal (fun x => (Y x).toReal ^ (2 : ℕ))
      (ae_of_all _ fun _ => sq_nonneg _)]
    change eLpNorm (fun x => ENNReal.ofReal ((Y x).toReal ^ (2 : ℕ))) _ _ ≤ _
    rw [eLpNorm_congr_ae hEq,
      eLpNorm_enorm_rpow Y hY.aestronglyMeasurable (by norm_num),
      ← ENNReal.ofReal_mul (zero_le_one.trans hp), mul_comm p]
    exact (ENNReal.rpow_le_rpow hNorm (by norm_num)).trans_eq (by
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity)])

private theorem curvature_test_memLp (S : YMHSetting n 𝔤 V) {A : Torus2 → Conn}
    (hA : ContDiff ℝ 2 (A ∘ torusProj)) :
    MemLp (covDivCurvature S A) 2 volume ∧
      ENNReal.ofReal (Real.sqrt (∫ y, ‖covDivCurvature S A y‖ ^ 2)) =
        eLpNorm (covDivCurvature S A) 2 volume := by
  let f := covDivCurvature S A
  let F y := curvature S A y 0 1
  have hF : ContDiff ℝ 1 (F ∘ torusProj) := contDiff_curvature S hA 0 1
  have hf : Continuous f := by
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.continuous.comp
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun y => covDivCurvature S A y 0)
      simp_rw [covDivCurvature_apply_zero]
      exact continuous_covD_bracket S (hA.of_le (by norm_num)) hF 1
    · change Continuous (fun y => covDivCurvature S A y 1)
      simp_rw [covDivCurvature_apply_one]
      exact (continuous_covD_bracket S (hA.of_le (by norm_num)) hF 0).neg
  have hInt : Integrable (fun y => ‖f y‖ ^ 2) volume :=
    (hf.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨hf.memLp_of_hasCompactSupport (.of_compactSpace _), ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,
    Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ => sq_nonneg _)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem fixed_second_centered (S : YMHSetting n 𝔤 V) :
    ∃ D > (0 : ℝ), ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise},
      IsCylindricalWiener 𝓕 P W → ∀ {ϰ T C₀ a γ₀ p K M L N g : ℝ},
      kappaOf ϰ ∈ Ioc 0 (1 / 16) → deltaLossOf ϰ ∈ Icc 0 (kappaOf ϰ) →
      T ∈ Ioc 0 (1 / 128) → 8 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ →
      2 ≤ p → 0 ≤ K → 0 ≤ M → 0 ≤ L → 0 ≤ N → 3 * kappaOf ϰ ≤ g →
      ∀ {z : Split 𝔤 V} {d : Prepared S}, IsPrepared S ϰ T.toNNReal z d →
      PreparedSlabBounds S C₀ ϰ a γ₀ T z d → ∀ {χ ρ : ℝ → ℝ},
      χ ∈ dyadicCutoffClass → ρ ∈ mollifierClass →
      (∀ y, ‖d.C T y‖ ≤ K * T ^ (-1 / 2 + g)) →
      (∀ y, ‖curvature S (d.B T + d.C T) y 0 1‖ ≤ M * T ^ (-5 / 4 : ℝ)) →
      eLpNorm (covDivCurvature S (d.B T + d.C T)) 2 volume ≤
        ENNReal.ofReal (L * T ^ (-3 / 2 + 3 * kappaOf ϰ)) →
      ∀ v : Ω → C(Torus2, Conn), Measurable[mΩ, borel C(Torus2, Conn)] v →
      (∀ᵐ x ∂P, ∃ U Z U₁, ModWindowData S ϰ T (T / 2) χ ρ d (W x) U Z U₁ (v x)) →
      ∀ {X : Ω → ℝ≥0∞}, AEMeasurable X P →
      eLpNorm (fun x => ENNReal.ofReal (T ^ (-(kappaOf ϰ / 5))) * X x)
        (ENNReal.ofReal (2 * p)) P ≤ ENNReal.ofReal (N * Real.sqrt (2 * p)) →
      (∀ᵐ x ∂P, ∀ (i : Fin 2) (y : Torus2),
        ENNReal.ofReal ((T / 2) ^ (kappaOf ϰ / 2)) * ‖v x y‖ₑ ≤ X x ∧
        ENNReal.ofReal ((T / 2) ^ ((1 + kappaOf ϰ) / 2)) *
          ‖covDOneForm S.bracket (d.B T) i (v x) y‖ₑ ≤ X x) →
      let f x := transferAddedTerms S (d.B T + d.C T) (v x)
      let B := 4 * ‖S.bracket.toContinuousBilinearMap‖ * K
      let C := 2 * (D * p * M) + 4 * (Real.sqrt (p + 2) * L) + D * p +
        2 * (8 * B + B ^ 2) * (vol).toReal * (N * Real.sqrt (2 * p)) ^ 2
      Integrable f P ∧ eLpNorm (fun x => f x - ∫ y, f y ∂P) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (C * T ^ (-1 + 2 * kappaOf ϰ)) := by
  obtain ⟨D, hD, hFixed⟩ := secondFluctuation_fixedWindowMoments S
  refine ⟨D, hD, ?_⟩
  intro Ω mΩ P hProb 𝓕 W hW ϰ T C₀ a γ₀ p K M L N g hκ hα hT hC₀ hp hK hM hL hN hg
    z d hPrep hSlab χ ρ hχ hρ hCSize hFSize hDeriv v hv hWin X hX hNorm hJet f B C
  borelize Conn C(Torus2, Conn)
  let κ := kappaOf ϰ
  let α := deltaLossOf ϰ
  let B₀ := d.B T
  let C₀' := d.C T
  let A := B₀ + C₀'
  let F y := curvature S A y 0 1
  let e := -1 + 2 * κ
  have hT₁ : T ∈ Ioc (0 : ℝ) 1 := ⟨hT.1, hT.2.trans (by norm_num)⟩
  have hT₀ : 0 ≤ T := hT.1.le
  have hp₀ : 0 ≤ p := by linarith
  have hS (q : ℝ) : 0 ≤ T ^ q := Real.rpow_nonneg hT₀ _
  have hMono {q : ℝ} (h : e ≤ q) := Real.rpow_le_rpow_of_exponent_ge hT.1 hT₁.2 h
  have hSmooth : ContDiff ℝ (⊤ : ℕ∞) (B₀ ∘ torusProj) ∧
      ContDiff ℝ (⊤ : ℕ∞) (C₀' ∘ torusProj) := by
    obtain ⟨_, _, _, _, _, _, _, _, hFlow, _, _, _, hSol, _⟩ := hPrep
    rw [Real.coe_toNNReal _ hT.1.le] at hFlow hSol
    exact ⟨contDiff_torusLift_slice hFlow.1.2.1.1 ⟨hT.1, le_rfl⟩,
      contDiff_torusLift_slice hSol.2.1.1 ⟨hT.1, le_rfl⟩⟩
  have hAs : ContDiff ℝ 2 (A ∘ torusProj) := (hSmooth.1.add hSmooth.2).of_le (by simp)
  have hF : Continuous F := continuous_curvature_zero_one S (hAs.of_le (by simp))
  have hVs : ∀ᵐ x ∂P, ContDiff ℝ 1 (⇑(v x) ∘ torusProj) := by
    filter_upwards [hWin] with x ⟨_, _, _, h⟩
    exact forecast_transfer_smooth_internal h (half_pos hT.1) (half_lt_self hT.1)
  let J x := ∫ y, inner ℝ (F y) (S.bracket (v x y 0) (v x y 1))
  let Q x := ∫ y, ‖covariantCurl S B₀ (v x) y‖ ^ 2
  let Y x := 2 * ∫ y, inner ℝ (F y) (covariantCurl S A (v x) y)
  let R x := (∫ y, ‖covariantCurl S A (v x) y‖ ^ 2) - Q x
  let ctr (f : Ω → ℝ) x := f x - ∫ y, f y ∂P
  obtain ⟨hJ, hQ, hJb, hQb, hTest⟩ := hFixed hW hκ.1 (hκ.2.trans_lt (by norm_num)) hT
    hC₀ hp (mul_nonneg hM (hS _)) hPrep hSlab hχ hρ hF hFSize v hv hWin
  obtain ⟨hψ, hψSq⟩ := curvature_test_memLp S hAs
  have hSqrt := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL (hS _))).mp
    (hψSq.le.trans hDeriv)
  have hLM : 0 ≤ Real.sqrt (p + 2) * L := by positivity
  have hLin := (hTest hψ).2.trans (ENNReal.ofReal_le_ofReal (calc
    _ ≤ Real.sqrt (p + 2) * T ^ (1 / 2 - α) * (L * T ^ (-3 / 2 + 3 * κ)) :=
      mul_le_mul_of_nonneg_left hSqrt (by positivity)
    _ = (Real.sqrt (p + 2) * L) * T ^ (-1 + 3 * κ - α) := by
      rw [show -1 + 3 * κ - α = (1 / 2 - α) + (-3 / 2 + 3 * κ) by ring,
        Real.rpow_add hT.1 (1 / 2 - α) (-3 / 2 + 3 * κ)]
      ac_rfl
    _ ≤ (Real.sqrt (p + 2) * L) * T ^ e := mul_le_mul_of_nonneg_left
      (hMono (by dsimp only [e]; linarith [hα.2])) hLM))
  obtain ⟨hY, hYb⟩ := secondFluctuation_linearRow S hAs hVs (by linarith)
    (mul_nonneg hLM (hS _)) (hTest hψ).1 hLin
  have hvJoint : Measurable (Function.uncurry (fun x : Ω => ⇑(v x))) :=
    continuous_eval.measurable.comp ((hv.comp measurable_fst).prodMk measurable_snd)
  have hAJ : Measurable (Function.uncurry (fun _ : Ω => A)) :=
    (continuous_of_continuous_comp_torusProj hAs.continuous).measurable.comp measurable_snd
  obtain ⟨_, Q', _, hQ'm, hQ'e⟩ := measurable_second_rows S hAJ hvJoint
  have hRm : AEStronglyMeasurable R P := by
    refine (hQ'm.aestronglyMeasurable.sub hQ.aestronglyMeasurable).congr ?_
    filter_upwards [hVs] with x hx
    exact congrArg (· - Q x) (hQ'e x (hAs.of_le (by simp)) hx).2
  obtain ⟨Z, hZ, hZb⟩ := moment_jet_majorant hT₁
    ⟨hκ.1.le, hκ.2.trans (by norm_num)⟩ (by linarith) hN hX hNorm hJet
  let U := (N * Real.sqrt (2 * p)) ^ 2
  obtain ⟨hR, hRb⟩ := secondFluctuation_curlCorrection S
    (hSmooth.1.of_le (by simp)) (hSmooth.2.of_le (by simp)) hVs
    (mul_nonneg hK (hS _)) (mul_nonneg (by norm_num) (hS _))
    (mul_nonneg (by norm_num) (hS _)) (by linarith) (sq_nonneg _) hCSize hZ hZb hRm
  have hB₀ : 0 ≤ B := by dsimp only [B]; positivity
  have hQb' : eLpNorm (ctr Q) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (D * p * T ^ e) :=
    hQb.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (hMono (by dsimp only [e]; linarith [hκ.2, hα.2])) (by positivity)))
  have hJb' : eLpNorm (ctr J) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal ((D * p * M) * T ^ e) := hJb.trans (ENNReal.ofReal_le_ofReal (calc
    _ = (D * p * M) * T ^ (-3 / 4 - α) := by
      rw [show -3 / 4 - α = -5 / 4 + (1 / 2 - α) by ring, Real.rpow_add hT.1]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hMono (by dsimp only [e]; linarith [hκ.2, hα.2]))
      (by positivity)))
  have hRb' : eLpNorm (ctr R) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal ((2 * (8 * B + B ^ 2) * (vol).toReal * U) * T ^ e) := by
    refine hRb.trans (ENNReal.ofReal_le_ofReal ?_)
    change 2 * (2 * (4 * T ^ (-((1 + κ) / 2))) * _ + _ ^ 2) * (vol).toReal * U ≤ _
    have hK' : 2 * ‖S.bracket.toContinuousBilinearMap‖ * (K * T ^ (-1 / 2 + g)) *
        (2 * T ^ (-(κ / 2))) = B * T ^ (-1 / 2 + g - κ / 2) := by
      rw [show -1 / 2 + g - κ / 2 = (-1 / 2 + g) + -(κ / 2) by ring,
        Real.rpow_add hT.1 (-1 / 2 + g) (-(κ / 2))]
      dsimp only [B]; ring
    rw [hK']
    have hMixed : T ^ (-((1 + κ) / 2)) * T ^ (-1 / 2 + g - κ / 2) ≤ T ^ e := by
      rw [← Real.rpow_add hT.1]
      exact hMono (by dsimp only [e]; linarith)
    have hSq : (T ^ (-1 / 2 + g - κ / 2)) ^ 2 ≤ T ^ e := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT₀]
      exact hMono (by dsimp only [e]; push_cast; linarith [hκ.1])
    calc
      _ = (2 * (vol).toReal * U) * (8 * B *
          (T ^ (-((1 + κ) / 2)) * T ^ (-1 / 2 + g - κ / 2)) +
            B ^ 2 * (T ^ (-1 / 2 + g - κ / 2)) ^ 2) := by ring
      _ ≤ (2 * (vol).toReal * U) * (8 * B * T ^ e + B ^ 2 * T ^ e) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hMixed (by positivity))
          (mul_le_mul_of_nonneg_left hSq (sq_nonneg _))) (by dsimp only [U]; positivity)
      _ = _ := by ring
  have hEq : f = (2 : ℝ) • J + Y + Q + R := by
    ext x
    simp only [f, J, Q, Y, R, B₀, A, F, C₀', transferAddedTerms, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [hEq]
  have h2J : Integrable ((2 : ℝ) • J) P := hJ.smul 2
  change Integrable Y P at hY
  change Integrable Q P at hQ
  change Integrable R P at hR
  refine ⟨((h2J.add hY).add hQ).add hR, ?_⟩
  have hCtr : ctr ((2 : ℝ) • J + Y + Q + R) = (2 : ℝ) • ctr J + ctr Y + ctr Q + ctr R := by
    ext x
    dsimp only [ctr]
    rw [integral_add' ((h2J.add hY).add hQ) hR, integral_add' (h2J.add hY) hQ,
      integral_add' h2J hY]
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [integral_smul]
    simp only [smul_eq_mul]
    ring
  change eLpNorm (ctr _) _ _ ≤ _
  rw [hCtr]
  have hp' : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h2Jb : eLpNorm ((2 : ℝ) • ctr J) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (2 * ((D * p * M) * T ^ e)) := by
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by norm_num),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_right hJb' _
  refine (eLpNorm_add_le hp').trans (add_le_add ((eLpNorm_add_le hp').trans
    (add_le_add ((eLpNorm_add_le hp').trans (add_le_add h2Jb hYb)) hQb')) hRb' |>.trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by dsimp only [U]; positivity)]
  congr 1
  dsimp only [C, U]
  ring

private theorem incoming_second_centered {Ω : Type uLaw} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {W : Ω → ℝ → TestDual Noise} {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients}
    {χ ρ : ℝ → ℝ} {b₀ : RestartState S ϰ a ε δ γ₀} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}
    (hW : IsCylindricalWiener 𝓕 P W) (hRun : RunData D k χ ρ P 𝓕 W b₀ R)
    {C₀ Krough : ℝ} {E : Set (Input S ϰ a ε δ γ₀)}
    (hOrd : OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E) (hε : 0 < ε)
    {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    (hFixed : ∀ b : RestartState S ϰ a ε δ γ₀,
      let T : ℝ := stateCap S ϰ a ε δ γ₀ b
      let d := D.base.plan b
      plannedHalf D k b ≠ 0 → ∀ (v : Ω → C(Torus2, Conn)),
      Measurable[mΩ, borel C(Torus2, Conn)] v →
      (∀ᵐ x ∂P, ∃ U Z U₁, ModWindowData S ϰ T (T / 2) χ ρ d (W x) U Z U₁ (v x)) →
      let f x := transferAddedTerms S (d.B T + d.C T) (v x)
      Integrable f P ∧ eLpNorm (fun x => f x - ∫ y, f y ∂P) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (C * T ^ (-1 + 2 * kappaOf ϰ)))
    {v : (RestartState S ϰ a ε δ γ₀ × ℝ≥0) × TestedWienerPath Noise → C(Torus2, Conn)}
    (hv : Measurable[_, borel C(Torus2, Conn)] v)
    (hSections : ∀ (b : RestartState S ϰ a ε δ γ₀) (s : ℝ≥0),
      let T := stateCap S ϰ a ε δ γ₀ b
      ∀ᵐ x ∂P, ∃ U Z U₁, ModWindowData S ϰ T (min s (T / 2) : ℝ≥0) χ ρ (D.base.plan b)
        (W x) U Z U₁ (v ((b, s), testedWienerPath W x)))
    (hDiag : ∀ m : ℕ, (fun x => D.transfer (R.runInput W m x)) =ᵐ[P]
      fun x => v ((R.state m x, plannedHalf D k (R.state m x)),
        testedWienerPath (shiftNoise W (R.t m)) x)) :
    ∀ m : ℕ, let Y := R.second D k W (m + 1)
      condLExp (R.G m) P (absMomentIntegrand p (Y - signedMean P (R.G m) Y)) ≤ᵐ[P]
        fun x => ENNReal.ofReal (C ^ p * R.T (m + 1) x ^ (p * (-1 + 2 * kappaOf ϰ))) := by
  classical
  borelize Conn C(Torus2, Conn)
  let State := RestartState S ϰ a ε δ γ₀
  let T := stateCap S ϰ a ε δ γ₀
  let X := (State × ℝ≥0) × TestedWienerPath Noise
  let A (b : State) := (D.base.plan b).B (T b) + (D.base.plan b).C (T b)
  have hPrep (b : State) : IsPrepared S ϰ (T b) b.val.1 (D.base.plan b) :=
    (hOrd.2.2.2.1 b).1.1
  have hT : Measurable T := ordinaryRestart_measurableCap_internal hOrd.1 hPrep
  have hPos (b : State) : 0 < (T b : ℝ) := (ordinaryRestart_preparedCap_range_internal
    (show ε ∈ Ioc 0 ε from ⟨hε, le_rfl⟩) b (hPrep b)).1
  have hAS (b : State) : ContDiff ℝ 1 (A b ∘ torusProj) := by
    obtain ⟨_, _, _, _, _, _, _, _, hFlow, _, _, _, hSol, _⟩ := hPrep b
    have ht : (T b : ℝ) ∈ Ioc 0 (T b : ℝ) := ⟨hPos b, le_rfl⟩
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
  obtain ⟨K, _, hK, _, hKval⟩ := measurable_second_rows S hAM hvM
  let J (x : X) := if x.1.2 = 0 then 0 else K x
  have hJ : Measurable J :=
    Measurable.ite (measurableSet_eq_fun measurable_fst.snd measurable_const) measurable_const hK
  intro m Y
  let θ (x : Ω) := (R.state m x, plannedHalf D k (R.state m x))
  have hθ : Measurable[R.G m] θ := ((hRun.2.2.2.1 m).1).prodMk (hRun.2.2.2.1 m).2.2.1
  have hEq : Y =ᵐ[P] fun x => J (θ x, testedWienerPath (shiftNoise W (R.t m)) x) := by
    filter_upwards [hDiag m, hRun.2.2.2.2 m] with x hd hx
    let b := R.state m x
    let s := plannedHalf D k b
    let i : X := (θ x, testedWienerPath (shiftNoise W (R.t m)) x)
    by_cases hs : s = 0
    · simp [Y, ModifiedRun.second, ModifiedRun.active, J, θ, b, s, hs]
    · have hHalf : (s : ℝ) = (T b : ℝ) / 2 := by
        have hs' : s = T b / 2 := (active_half hs).1
        rw [hs', NNReal.coe_div, NNReal.coe_two]
      have hvs : ContDiff ℝ 1 (⇑(v i) ∘ torusProj) := by
        rw [show v i = D.transfer (R.runInput W m x) from hd.symm]
        exact forecast_transfer_smooth_internal hx.2.2.2.2.2.1
          (show 0 < (s : ℝ) from hHalf ▸ half_pos (hPos b))
          (show (s : ℝ) < T b from hHalf ▸ half_lt_self (hPos b))
      have hActive : x ∈ R.active D k (m + 1) := hs
      simp only [Y, ModifiedRun.second, ite_eq_left hActive]
      change transferAddedTerms S (A b) (D.transfer (R.runInput W m x)) = J i
      rw [hd]
      exact (hKval _ (hAS b) hvs).1.symm.trans (ite_eq_right hs).symm
  let N := testedWienerPath W
  let ν := P.map N
  have hN : Measurable N := hW.measurable_testedWienerPath
  have hSection (x : Ω) :
      let j y := J (θ x, y)
      Integrable j ν ∧
      (∫⁻ y, ENNReal.ofReal |j y - ∫ z, j z ∂ν| ^ p ∂ν) ≤
        ENNReal.ofReal (C ^ p * R.T (m + 1) x ^ (p * (-1 + 2 * kappaOf ϰ))) := by
    intro j
    have hj : Measurable j := hJ.comp (measurable_const.prodMk measurable_id)
    let b := R.state m x
    let s := plannedHalf D k b
    by_cases hs : s = 0
    · have hj₀ : j = 0 := funext fun _ => ite_eq_left hs
      simp [hj₀, ENNReal.zero_rpow_of_pos hp]
    let v₀ y := v ((b, s), N y)
    have hv₀ : Measurable v₀ := hv.comp (measurable_const.prodMk hN)
    have hDelay : ((min s (T b / 2) : ℝ≥0) : ℝ) = (T b : ℝ) / 2 := by
      have hs' : s = T b / 2 := (active_half hs).1
      rw [hs', min_self, NNReal.coe_div, NNReal.coe_two]
    have hAt : ∀ᵐ y ∂P, ∃ U Z U₁,
        ModWindowData S ϰ (T b) ((T b : ℝ) / 2) χ ρ (D.base.plan b) (W y) U Z U₁ (v₀ y) := by
      have h := hSections b s
      change ∀ᵐ y ∂P, ∃ U Z U₁, ModWindowData S ϰ (T b) (min s (T b / 2) : ℝ≥0)
        χ ρ (D.base.plan b) (W y) U Z U₁ (v₀ y) at h
      rwa [hDelay] at h
    let f y := transferAddedTerms S (A b) (v₀ y)
    have hVal : (fun y => j (N y)) =ᵐ[P] f := by
      filter_upwards [hAt] with y ⟨_, _, _, hWin⟩
      change (if s = 0 then 0 else K ((b, s), N y)) = _
      rw [ite_eq_right hs]
      exact (hKval _ (hAS b) (forecast_transfer_smooth_internal hWin
        (half_pos (hPos b)) (half_lt_self (hPos b)))).1
    obtain ⟨hf, hb⟩ := hFixed b hs v₀ hv₀ hAt
    refine ⟨(integrable_map_measure hj.aestronglyMeasurable hN.aemeasurable).2
      (hf.congr hVal.symm), ?_⟩
    have hInt : (∫ z, j z ∂ν) = ∫ z, f z ∂P :=
      (integral_map hN.aemeasurable hj.aestronglyMeasurable).trans (integral_congr_ae hVal)
    have hg : Measurable (fun y => ENNReal.ofReal |j y - ∫ z, f z ∂P| ^ p) :=
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
        (hj.sub measurable_const))).pow_const _
    rw [hInt, lintegral_map hg hN]
    have hf' : AEStronglyMeasurable (fun y => f y - ∫ z, f z ∂P) P :=
      hf.aestronglyMeasurable.sub aestronglyMeasurable_const
    calc
      _ = ∫⁻ y, ENNReal.ofReal |f y - ∫ z, f z ∂P| ^ p ∂P :=
        lintegral_congr_ae (hVal.mono fun _ h => congrArg
          (fun z : ℝ => ENNReal.ofReal |z - ∫ w, f w ∂P| ^ p) h)
      _ = eLpNorm (fun y => f y - ∫ z, f z ∂P) (ENNReal.ofReal p) P ^ p := by
        rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hf',
          ENNReal.toReal_ofReal hp.le, ← lintegral_rpow_enorm_eq_rpow_eLpNorm' hp]
        simp only [Real.enorm_eq_ofReal_abs]
      _ ≤ ENNReal.ofReal (C * (T b : ℝ) ^ (-1 + 2 * kappaOf ϰ)) ^ p :=
        ENNReal.rpow_le_rpow hb hp.le
      _ = _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
          Real.mul_rpow hC (Real.rpow_nonneg (hPos b).le _),
          ← Real.rpow_mul (hPos b).le, mul_comm (-1 + 2 * kappaOf ϰ) p]
        rfl
  exact (secondFluctuation_incomingCentered hW hRun m p hθ hJ hEq
    (ae_of_all P fun x => (hSection x).1)).le.trans (ae_of_all P fun x => (hSection x).2)

/-- Internal (#98; TeX L15239–15300). The completed second-group fluctuations and
the strict-subcap-centered positive excess have uniform conditional moments. -/
theorem secondFluctuationGoal_internal_thm (S : YMHSetting n 𝔤 V) :
    secondFluctuationGoal.{uLaw, _, _} S := by
  classical
  have hE := unrestrictedForecastGoal_internal_thm.{uLaw, _, _} S
  have hRare := modifiedRareGoal_internal_thm.{uLaw, _, _} S
  have hF := rareErrorsGoal_internal_thm.{uLaw, _, _} S
  unfold unrestrictedForecastGoal at hE
  unfold modifiedRareGoal at hRare
  unfold rareErrorsGoal at hF
  have hRows := rareErrors_forModifiedRuns_prod hE (rareErrors_forModifiedRuns_prod hRare hF)
  obtain ⟨D₀, hD₀, hFixed⟩ := fixed_second_centered S
  unfold secondFluctuationGoal ForModifiedRuns
  intro χ hχ
  specialize hRows χ hχ
  filter_upwards [hRows, secondFluctuation_preparedCarrier S,
    forecastCarrier_quarterBounds_internal S,
    midpointTransfer_weightedJet_moments_internal.{uLaw} S,
    eventually_ge_atTop (8 * ‖S.bracket.toContinuousBilinearMap‖)]
    with C₀ hRows hCarrier hCurv hJet hC₀
  have hC₀' : 0 ≤ C₀ := (by positivity : 0 ≤ 8 * ‖S.bracket.toContinuousBilinearMap‖).trans hC₀
  filter_upwards [hRows, eventually_iterationParameterBounds_internal,
    eventually_forecastMoment_parameters_internal] with γ₀ hRows hParam hReg
  filter_upwards [hRows, hParam] with γ₁ hRows hParam
  filter_upwards [hRows, hParam] with a hRows hParam
  filter_upwards [hRows, hParam, hReg, hCarrier, hCurv, hJet,
    exists_forecastTransfer_kernel_internal.{uLaw} S χ hχ,
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16)]
    with ϰ hRows hParam hReg hCarrier hCurv hJet hKernel hϰ
  have hϰ₁ : ϰ ≤ 1 := hϰ.2.le.trans (by norm_num)
  have hκ : kappaOf ϰ ∈ Ioc 0 (1 / 16) := ⟨hParam.kappa_pos,
    (pow_le_of_le_one hϰ.1.le hϰ₁ (by decide : (64 : ℕ) ≠ 0)).trans hϰ.2.le⟩
  have hα : deltaLossOf ϰ ∈ Icc 0 (kappaOf ϰ) := by
    refine ⟨pow_nonneg hϰ.1.le _, ?_⟩
    exact pow_le_pow_of_le_one hϰ.1.le hϰ₁ (by decide : (64 : ℕ) ≤ 256)
  have hα₄ : deltaLossOf ϰ ∈ Icc 0 (1 / 4) := ⟨hα.1,
    hα.2.trans (hκ.2.trans (by norm_num))⟩
  have hκ₂ : kappaOf ϰ ≤ 1 / 2 := hκ.2.trans (by norm_num)
  have hLambda : 0 < lambda1Of ϰ := pow_pos hϰ.1 _
  let g := (γ₀ - 2) / 50 - 2 * a - 2 / rOf ϰ
  have hg : 3 * kappaOf ϰ ≤ g := by
    dsimp only [g]
    rw [show 2 / rOf ϰ = 2 * (1 / rOf ϰ) by ring]
    linarith only [hParam.regular_smallness_gain, hParam.kappa_le_a, hParam.a_pos,
      hParam.gammaOne_gt]
  choose q hq hpq hqκ using fun p : ℕ => secondFluctuation_order p hκ.1
  obtain ⟨c₄max, cᵣmax, hc₄max, hcᵣmax, hRows⟩ := hRows
  obtain ⟨eM, heM, M, hM, hCurv⟩ := hCurv hReg.1 hReg.2.1 hReg.2.2 hα₄
  obtain ⟨eJ, heJ, N, hN, hJet⟩ := hJet
  obtain ⟨eW, heW, hKernel⟩ := hKernel
  refine ⟨c₄max, cᵣmax, hc₄max, hcᵣmax, ?_⟩
  intro c₄ hc₄ cᵣ hcᵣ Krough hKrough
  obtain ⟨eD, heD, K₁, hK₁, K₂, hK₂, hCarrier⟩ := hCarrier hParam hKrough
  obtain ⟨Kmin, hKmin, hRows⟩ := hRows c₄ hc₄ cᵣ hcᵣ Krough hKrough
  refine ⟨Kmin, hKmin, fun Kmid hKmid => ?_⟩
  obtain ⟨eR, heR, hRows⟩ := hRows Kmid hKmid
  let e := min eR (min eD (min eM (min eJ eW)))
  have he : e ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)) :=
    ⟨lt_min heR.1 (lt_min heD.1 (lt_min heM (lt_min heJ.1 heW.1))),
      (min_le_left _ _).trans heR.2⟩
  refine ⟨e, he, fun ε hε => ?_⟩
  have hεR : ε ∈ Ioc 0 eR := Ioc_subset_Ioc_right (min_le_left _ _) hε
  have hε' := hε.2.trans (min_le_right _ _)
  have hεD : ε ∈ Ioc 0 eD := ⟨hε.1, hε'.trans (min_le_left _ _)⟩
  have hε'' := hε'.trans (min_le_right _ _)
  have hεM : ε ≤ eM := hε''.trans (min_le_left _ _)
  have hε''' := hε''.trans (min_le_right _ _)
  have hεJ : ε ∈ Ioc 0 eJ := ⟨hε.1, hε'''.trans (min_le_left _ _)⟩
  have hεW : ε ∈ Ioc 0 eW := ⟨hε.1, hε'''.trans (min_le_right _ _)⟩
  obtain ⟨Cmin, hCmin, hRows⟩ := hRows ε hεR
  refine ⟨Cmin, hCmin, fun Cchange hChange => ?_⟩
  let k : Coefficients := ⟨γ₁, c₄, cᵣ, Kmid, Cchange⟩
  have hChange₀ : 0 ≤ k.Cchange := hCmin.le.trans hChange
  let L := 2 * K₂ * Real.sqrt (16 * Cchange + 1) + K₂ +
    K₂ * ((vol ^ (1 / 2 : ℝ)).toReal + K₂ * (vol ^ (1 / 4 - (rOf ϰ)⁻¹)).toReal ^ (γ₁ / 2))
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  let B := 4 * ‖S.bracket.toContinuousBilinearMap‖ * K₁
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let order (p : ℕ) : ℝ := max 2 (p : ℝ)
  let Cp (p : ℕ) := 2 * (D₀ * order p * M) + 4 * (Real.sqrt (order p + 2) * L) +
    D₀ * order p + 2 * (8 * B + B ^ 2) * (vol).toReal * (N * Real.sqrt (2 * order p)) ^ 2
  have hCp (p : ℕ) : 0 < Cp p := by
    have hOrder : 0 < order p := zero_lt_two.trans_le (le_max_left _ _)
    dsimp only [Cp]
    positivity
  let Ccenter (p : ℕ) := Cp p ^ (p : ℝ)
  obtain ⟨δ₀, hδ₀, ⟨Crude, ⟨c, C⟩, Rare⟩, hRows⟩ := hRows Cchange hChange
  refine ⟨δ₀, hδ₀, ?_⟩
  by_cases hc : 0 < c
  swap
  · refine ⟨fun _ _ => 1, ?_⟩
    intro ρ hρ δ hδ D E hOrd Ω mΩ P hP 𝓕 hRC W hW hNull L₀ hL₀ z₀ hz₀ hA₀ hH₀ R hRun
    have hRare := (hRows ρ hρ δ hδ D E hOrd P 𝓕 W hW hNull L₀ hL₀ z₀ hz₀ hA₀ hH₀ R hRun).2.1
    exact (hc hRare.1).elim
  choose K hK hPow using fun p : ℕ =>
    secondFluctuation_shortening_power hc hLambda (show 0 ≤ 4 * (p : ℝ) by positivity)
  let Dp (δ : ℝ) (p : ℕ) := Crude δ p + C * K p
  let Ccomp (δ : ℝ) (p : ℕ) :=
    (2 : ℝ) ^ (p : ℝ) * (Ccenter p + (2 : ℝ) ^ (p : ℝ) * (Dp δ p + Dp δ p))
  refine ⟨fun δ p => Ccomp δ p + (Ccomp δ (q p) + (Crude δ p) ^ (1 / 2 : ℝ) * Rare δ 1 (2 * p)), ?_⟩
  intro ρ hρ δ hδ D E hOrd Ω mΩ P hP 𝓕 hRC W hW hNull L₀ hL₀ z₀ hz₀ hA₀ hH₀ R hRun
  obtain ⟨hE, hRare, hF⟩ := hRows ρ hρ δ hδ D E hOrd P 𝓕 W hW hNull
    L₀ hL₀ z₀ hz₀ hA₀ hH₀ R hRun
  obtain ⟨v, hv, hWin⟩ := hKernel ρ hρ hεW hOrd
  obtain ⟨hSections, hDiag⟩ := hWin hW
  refine secondFluctuationAt_of_unmaskedCentered hRun.1 hκ₂ q hq hpq hqκ K hK hPow
    hE hRare hF (Centered := Ccenter) fun p hp => ?_
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp
  refine ⟨Real.rpow_pos_of_pos (hCp p) _, ?_⟩
  refine incoming_second_centered hW hRun.1 hOrd hε.1 hp₀ (hCp p).le ?_ hv hSections
    (hDiag hRun.1)
  intro b T d hActive u hu hAt f
  let t := stateCap S ϰ a ε δ γ₀ b
  have hData := hOrd.2.2.2.1 b
  have hCap : IsCapPreparation S C₀ ϰ t b.val.1 d (D.base.continuation b) := hData.1
  have hSlab : PreparedSlabBounds S C₀ ϰ a γ₀ T b.val.1 d := hData.2.1
  have htε : T ∈ Ioc 0 ε := ordinaryRestart_preparedCap_range_internal
    (show ε ∈ Ioc 0 ε from ⟨hε.1, le_rfl⟩) b hCap.1
  have htD : T ∈ Ioc 0 eD := Ioc_subset_Ioc_right hεD.2 htε
  have ht : T ∈ Ioc 0 (1 / 128) := Ioc_subset_Ioc_right heD.2 htD
  have ht₁ : T ∈ Ioc 0 1 := Ioc_subset_Ioc_right (by norm_num) ht
  have hPrep : IsPrepared S ϰ T.toNNReal b.val.1 d := by
    change IsPrepared S ϰ (t : ℝ).toNNReal b.val.1 d
    rw [Real.toNNReal_coe]
    exact hCap.1
  obtain ⟨hCSize, hDerivative⟩ := hCarrier htD hPrep hSlab hData.2.2.1
  have hCS (y : Torus2) : ‖d.C T y‖ ≤ K₁ * T ^ (-1 / 2 + g) := by
    have hExp : -1 / 2 + g = -(1 / 2) + (γ₀ - 2) / 50 - 2 * a - 2 / rOf ϰ := by
      dsimp only [g]
      ring
    rw [hExp]
    exact hCSize y
  have hSmooth : IsSmoothYMFlowFrom S b.val.1.Aplus d.Bplus := by
    obtain ⟨_, _, _, _, hs, _⟩ := hCap.1
    exact hs
  have hUB := active_derivative_scale hC₀' hK₂ hParam hChange₀ hc₄.1.le hcᵣ.1.le
    b hActive ht₁ hSmooth hSlab hDerivative
  have hFSize := (hCurv ht.1 ht₁.2 (htε.2.trans hεM) hCap.1 hSlab).2
  obtain ⟨X, hX, hNorm, hJetAt⟩ := hJet hW (Ioc_subset_Ioc_right hεJ.2 htε) hχ hρ
    hCap.1 hCap.2.1 hCap.2.2.1 hCap.2.2.2
  have hJet' : ∀ᵐ x ∂P, ∀ (i : Fin 2) (y : Torus2),
      ENNReal.ofReal ((T / 2) ^ (kappaOf ϰ / 2)) * ‖u x y‖ₑ ≤ X x ∧
      ENNReal.ofReal ((T / 2) ^ ((1 + kappaOf ϰ) / 2)) *
        ‖covDOneForm S.bracket (d.B T) i (u x) y‖ₑ ≤ X x := by
    filter_upwards [hJetAt, hAt] with x hx ⟨_, _, _, hWin⟩ i y
    obtain ⟨_, transfer, hTransfer, hEnd⟩ := hWin.2.2 (half_pos ht.1)
    rw [← hEnd]
    exact hx hWin.1 hTransfer i y
  have hOrder : (2 : ℝ) ≤ order p := le_max_left _ _
  obtain ⟨hf, hb⟩ := hFixed hW hκ hα ht hC₀ hOrder hK₁.le hM.le hL hN.le hg hPrep hSlab
    hχ hρ hCS hFSize hUB u hu hAt hX (hNorm (2 * order p) (by linarith)) hJet'
  refine ⟨hf, (eLpNorm_le_eLpNorm_of_exponent_le
    (ENNReal.ofReal_le_ofReal (le_max_right 2 (p : ℝ)))).trans hb⟩

end YangMillsGlobal.Modified
