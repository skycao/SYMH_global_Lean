/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.ModifiedContracts
public import YangMillsGlobal.Frozen.Section5.DeterministicIterationCurvatureDerivativeBound

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import YangMillsGlobal.Global.InitialClassHorizon
import YangMillsGlobal.Global.AdmissibleRestartSmallness
import YangMillsGlobal.Global.AdmissibleRestartHiggs
import YangMillsGlobal.Global.ModifiedForecastMomentsTwo
import YangMillsGlobal.Global.ModifiedRareErrorsTwo
import YangMillsGlobal.Global.OrdinaryCertificate
import YangMillsGlobal.Global.OrdinaryForecastMajorantFour
import YangMillsGlobal.Global.OrdinaryRoughJumpThree
import YangMillsGlobal.Deterministic.SystemRestriction
import YangMillsGlobal.Deterministic.IterationBackground
import YangMillsGlobal.Deterministic.IterationCurvatureDerivative
import YangMillsGlobal.Deterministic.IterationSystemBounds
import YangMillsGlobal.Frozen.Initial.ExistsUniqueSmoothYMFlowFrom
import YangMillsGlobal.Frozen.Section5.DeterministicSystemUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Heat.RoughStartScalarLp
import YangMillsGlobal.Stochastic.CylindricalKernelInitialRegulator
import YangMillsGlobal.Stochastic.JumpCurlDiv
import YangMillsGlobal.Stochastic.JumpCurlSplit
import YangMillsGlobal.Stochastic.JumpFluctuationMoments
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.Stochastic.WindowFieldChaos
import YangMillsGlobal.YMFlow.GlobalSmooth
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.CovariantIntegral
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import YangMillsGlobal.YMFlow.SmoothUniqueness
import YangMillsGlobal.YMFlow.TorusCalculus
import YangMillsGlobal.Probability.CondLExp
import YangMillsGlobal.Probability.CondLExpRpow
import YangMillsGlobal.Prelim.GeometricIdentities

/-! # Second-group fluctuations in the modified iteration (§11.3) -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Modified

section ConditionalMoments

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G H : MeasurableSpace Ω}

local notation "mean" => @signedMean Ω mΩ P H

omit [IsProbabilityMeasure P] in
private theorem absMoment_measurable {f : Ω → ℝ} (hf : AEMeasurable f P) (p : ℝ) :
    AEMeasurable (absMomentIntegrand p f) P :=
  (ENNReal.measurable_ofReal.comp_aemeasurable (continuous_abs.measurable.comp_aemeasurable
    hf)).pow_const _

omit mΩ [IsProbabilityMeasure P] in
private theorem absMoment_indicator {A : Set Ω} {p : ℝ} (hp : 0 < p) (f : Ω → ℝ) :
    absMomentIntegrand p (A.indicator f) = A.indicator (absMomentIntegrand p f) := by
  ext x
  by_cases hx : x ∈ A <;> simp [absMomentIntegrand, hx, ENNReal.zero_rpow_of_pos hp]

omit mΩ [IsProbabilityMeasure P] in
private theorem indicator_le (A : Set Ω) (f : Ω → ℝ≥0∞) : A.indicator f ≤ f := by
  intro x
  by_cases hx : x ∈ A <;> simp [hx]

omit [IsProbabilityMeasure P] in
private theorem condLExp_add_upper {f g U u v : Ω → ℝ≥0∞} (hf : AEMeasurable f P)
    (hU : U ≤ᵐ[P] f + g) (hu : condLExp H P f ≤ᵐ[P] u) (hv : condLExp H P g ≤ᵐ[P] v) :
    condLExp H P U ≤ᵐ[P] u + v := by
  filter_upwards [condLExp_mono (mΩ := H) hU, condLExp_add_left (mΩ := H) g hf, hu, hv]
    with x hx hAdd hux hvx
  exact (hx.trans_eq hAdd).trans (add_le_add hux hvx)

private theorem tower_upper (hGH : G ≤ H) (hH : H ≤ mΩ) {f b : Ω → ℝ≥0∞}
    (hf : condLExp H P f ≤ᵐ[P] b) : condLExp G P f ≤ᵐ[P] condLExp G P b := by
  have : IsFiniteMeasure (P.trim (hGH.trans hH)) := isFiniteMeasure_trim (hGH.trans hH)
  have : IsFiniteMeasure (P.trim hH) := isFiniteMeasure_trim hH
  exact (condLExp_condLExp_of_le hGH hH f).symm.le.trans (condLExp_mono hf)

private theorem condMoment_root (hH : H ≤ mΩ) {f : Ω → ℝ}
    (hf : AEMeasurable f P) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    condLExp H P (absMomentIntegrand p f) ≤ᵐ[P]
      fun x => condLExp H P (absMomentIntegrand q f) x ^ (p / q) := by
  have : IsFiniteMeasure (P.trim hH) := isFiniteMeasure_trim hH
  have hq := hp.trans_le hpq
  have h := @condLExp_rpow_le Ω mΩ H P hH _ (p / q) (div_pos hp hq)
    (div_le_one_of_le₀ hpq hq.le) _ (absMoment_measurable (mΩ := mΩ) hf q)
  have he : (fun ω => absMomentIntegrand q f ω ^ (p / q)) = absMomentIntegrand p f := by
    ext ω
    simp only [absMomentIntegrand, ← ENNReal.rpow_mul, show q * (p / q) = p by field_simp]
  rwa [he] at h

private theorem finiteParts (hH : H ≤ mΩ) {f : Ω → ℝ} (hf : AEMeasurable f P)
    (hfin : ∀ᵐ x ∂P, condLExp H P (absMomentIntegrand 1 f) x < ⊤) :
    @FiniteConditionalParts Ω mΩ P H f := by
  have : IsFiniteMeasure (P.trim hH) := isFiniteMeasure_trim hH
  have h (g : ℝ → ℝ) (hg : ∀ x, g x ≤ |x|) :
      (fun x => ENNReal.ofReal (g (f x))) ≤ absMomentIntegrand 1 f := by
    intro x
    simpa only [absMomentIntegrand, ENNReal.rpow_one] using ENNReal.ofReal_le_ofReal (hg (f x))
  refine ⟨hf, ⟨hH, inferInstance⟩, ?_⟩
  filter_upwards [hfin, condLExp_mono (mΩ := H) (ae_of_all P (h id le_abs_self)),
    condLExp_mono (mΩ := H) (ae_of_all P (h Neg.neg neg_le_abs))] with x hx hp hn
  exact ⟨hp.trans_lt hx, hn.trans_lt hx⟩

private theorem condLExp_indicator (hH : H ≤ mΩ) {A : Set Ω} (hA : MeasurableSet[H] A)
    {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) :
    condLExp H P (A.indicator f) =ᵐ[P] A.indicator (condLExp H P f) := by
  have : IsFiniteMeasure (P.trim hH) := isFiniteMeasure_trim hH
  have hOne : Measurable[H] (A.indicator (1 : Ω → ℝ≥0∞)) := measurable_const.indicator hA
  have h := condLExp_mul_of_measurable_left hH hOne hf
  simpa only [← indicator_mul_left, Pi.one_apply, one_mul] using h

private theorem signedMean_indicator (hH : H ≤ mΩ) {A : Set Ω} (hA : MeasurableSet[H] A)
    {f : Ω → ℝ} (hf : AEMeasurable f P) :
    mean (A.indicator f) =ᵐ[P] A.indicator (mean f) := by
  have he (g : ℝ → ℝ≥0∞) (hg : g 0 = 0) : g ∘ A.indicator f = A.indicator (g ∘ f) := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx, hg]
  have hp := condLExp_indicator (mΩ := mΩ) hH hA (ENNReal.measurable_ofReal.comp_aemeasurable hf)
  have hn := condLExp_indicator (mΩ := mΩ) hH hA
    (f := (fun v : ℝ => ENNReal.ofReal (-v)) ∘ f) (by
      exact (ENNReal.measurable_ofReal.comp measurable_neg).comp_aemeasurable hf)
  rw [← he ENNReal.ofReal ENNReal.ofReal_zero] at hp
  rw [← he (fun v : ℝ => ENNReal.ofReal (-v)) (by simp)] at hn
  filter_upwards [hp, hn] with x hp hn
  unfold signedMean
  rw [show (condLExp H P (fun y => ENNReal.ofReal (A.indicator f y))) x = _ from hp,
    show (condLExp H P (fun y => ENNReal.ofReal (-A.indicator f y))) x = _ from hn]
  by_cases hx : x ∈ A <;> simp [hx, Function.comp_def]

private theorem condPositiveExcess (hH : H ≤ mΩ) {T Z : Ω → ℝ}
    (hT : Measurable[H, borel ℝ] T) (hRange : ∀ᵐ x ∂P, T x ∈ Ioc 0 1) (hZ : AEMeasurable Z P)
    {κ C : ℝ} (hC : 0 ≤ C) {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (hq : (p : ℝ) * (1 - κ) ≤ q * κ)
    (hMoment : condLExp H P (absMomentIntegrand q Z) ≤ᵐ[P] fun x =>
      ENNReal.ofReal (C * T x ^ ((q : ℝ) * (-1 + 2 * κ)))) :
    @condMoment Ω mΩ P H p (fun x => Z x - T x ^ (-1 + κ)) ≤ᵐ[P]
      fun _ => ENNReal.ofReal C := by
  have : IsFiniteMeasure (P.trim hH) := isFiniteMeasure_trim hH
  let b x := T x ^ (-1 + κ)
  let w x := ENNReal.ofReal (b x ^ ((p : ℝ) - q))
  have hw : Measurable[H] w := ENNReal.measurable_ofReal.comp ((hT.pow_const _).pow_const _)
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp
  have hpq' : (p : ℝ) ≤ q := by exact_mod_cast hpq
  have hPoint : (fun x => ENNReal.ofReal (Z x - b x) ^ (p : ℝ)) ≤ᵐ[P]
      fun x => w x * absMomentIntegrand q Z x := by
    filter_upwards [hRange] with x hx
    have hb : 0 < b x := Real.rpow_pos_of_pos hx.1 _
    by_cases hz : b x < Z x
    · have hz₀ : 0 < Z x := hb.trans hz
      dsimp only [w]
      rw [absMomentIntegrand, abs_of_pos hz₀, ENNReal.ofReal_rpow_of_pos (sub_pos.mpr hz),
        ENNReal.ofReal_rpow_of_pos hz₀, ← ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ Z x ^ (p : ℝ) := Real.rpow_le_rpow (sub_nonneg.mpr hz.le)
          (sub_le_self _ hb.le) hp₀.le
        _ = Z x ^ ((p : ℝ) - q) * Z x ^ (q : ℝ) := by rw [← Real.rpow_add hz₀]; ring_nf
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hb hz.le (sub_nonpos.mpr hpq')) (Real.rpow_nonneg hz₀.le _)
    · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (le_of_not_gt hz)),
        ENNReal.zero_rpow_of_pos hp₀]
      exact zero_le
  filter_upwards [condLExp_mono (mΩ := H) hPoint,
    condLExp_mul_of_measurable_left hH hw (absMoment_measurable (mΩ := mΩ) hZ q), hMoment, hRange]
    with x hle hMul hMom hx
  refine (hle.trans_eq hMul).trans ((mul_le_mul_right hMom _).trans ?_)
  dsimp only [w, b]
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg hx.1.le _) _),
    ← Real.rpow_mul hx.1.le, mul_left_comm, ← Real.rpow_add hx.1]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hC
    (Real.rpow_le_one hx.1.le hx.2 (by nlinarith only [hq])))

/-- Internal (#98; TeX L15295–15300). Choose the order for the positive excess. -/
theorem secondFluctuation_order (p : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ q : ℕ, 0 < q ∧ p ≤ q ∧ (p : ℝ) * (1 - κ) ≤ q * κ := by
  obtain ⟨q, hq⟩ := exists_nat_ge ((p : ℝ) * (1 - κ) / κ)
  refine ⟨max (max 1 p) q, zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _)),
    (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  exact ((div_le_iff₀ hκ).mp hq).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right (max 1 p) q) hκ.le)

private theorem capMoment_root (hH : H ≤ mΩ) {T f : Ω → ℝ} (hf : AEMeasurable f P)
    {p C : ℝ} (hp : 0 < p) (hC : 0 < C) (hT : ∀ᵐ x ∂P, 0 < T x)
    (hBound : condLExp H P (absMomentIntegrand (2 * p) f) ≤ᵐ[P] fun x =>
      ENNReal.ofReal (C * T x ^ (-4 * p))) :
    condLExp H P (absMomentIntegrand p f) ≤ᵐ[P] fun x =>
      ENNReal.ofReal (C ^ (1 / 2 : ℝ) * T x ^ (-2 * p)) := by
  filter_upwards [condMoment_root (mΩ := mΩ) hH hf hp (show p ≤ 2 * p by linarith),
    hT, hBound] with x hRoot ht hBound
  have he : p / (2 * p) = 1 / 2 := by field_simp
  rw [he] at hRoot
  refine hRoot.trans ((ENNReal.rpow_le_rpow hBound (by norm_num)).trans_eq ?_)
  rw [ENNReal.ofReal_rpow_of_pos (mul_pos hC (Real.rpow_pos_of_pos ht _)),
    Real.mul_rpow hC.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le]
  congr 3
  ring

omit [IsProbabilityMeasure P] in
private theorem condMoment_sub (h : ℝ) (hp : 0 ≤ h) {f g : Ω → ℝ}
    (hf : AEMeasurable f P) {A B : Ω → ℝ≥0∞}
    (hA : condLExp H P (absMomentIntegrand h f) ≤ᵐ[P] A)
    (hB : condLExp H P (absMomentIntegrand h g) ≤ᵐ[P] B) :
    condLExp H P (absMomentIntegrand h (f - g)) ≤ᵐ[P] fun x => (2 : ℝ≥0∞) ^ h * (A x + B x) := by
  let c := (2 : ℝ≥0∞) ^ h
  let F := absMomentIntegrand h f
  let G := absMomentIntegrand h g
  have hP : absMomentIntegrand h (f - g) ≤ᵐ[P] c • (F + G) := ae_of_all P fun x => by
    dsimp only [absMomentIntegrand, Pi.sub_apply, c, F, G, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (abs_sub _ _)) hp).trans ?_
    rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hp
  have hSum := condLExp_add_upper (mΩ := mΩ) (H := H) (f := F) (g := G)
    (absMoment_measurable (mΩ := mΩ) hf h) (EventuallyLE.rfl) hA hB
  filter_upwards [condLExp_mono (mΩ := H) hP, condLExp_smul' (mΩ := H) (P := P) (F + G) (c := c)
    (ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofNat_ne_top), hSum] with x hx hs hSum
  exact (hx.trans_eq hs).trans (mul_le_mul_right hSum _)

private theorem signedMean_moment (hH : H ≤ mΩ) {f : Ω → ℝ} (hf : AEMeasurable f P)
    {p : ℝ} (hp : 1 ≤ p) (hFin : ∀ᵐ x ∂P, condLExp H P (absMomentIntegrand 1 f) x < ⊤) :
    absMomentIntegrand p (mean f) ≤ᵐ[P] condLExp H P (absMomentIntegrand p f) := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hPos : condLExp H P (fun x => ENNReal.ofReal (f x)) ≤ᵐ[P]
      condLExp H P (absMomentIntegrand 1 f) := condLExp_mono (ae_of_all _ fun x => by
        simpa [absMomentIntegrand] using ENNReal.ofReal_le_ofReal (le_abs_self (f x)))
  have hNeg : condLExp H P (fun x => ENNReal.ofReal (-f x)) ≤ᵐ[P]
      condLExp H P (absMomentIntegrand 1 f) := condLExp_mono (ae_of_all _ fun x => by
        simpa [absMomentIntegrand] using ENNReal.ofReal_le_ofReal (neg_le_abs (f x)))
  filter_upwards [hPos, hNeg, hFin, condMoment_root (mΩ := mΩ) hH hf zero_lt_one hp]
    with x hPos hNeg hxFin hRoot
  have hAbs : |mean f x| ≤ (condLExp H P (absMomentIntegrand 1 f) x).toReal := by
    unfold signedMean
    rw [abs_le]
    constructor <;> linarith [ENNReal.toReal_mono hxFin.ne hPos, ENNReal.toReal_mono hxFin.ne hNeg,
      ENNReal.toReal_nonneg (a := condLExp H P (fun x => ENNReal.ofReal (f x)) x),
      ENNReal.toReal_nonneg (a := condLExp H P (fun x => ENNReal.ofReal (-f x)) x)]
  have h := (ENNReal.ofReal_le_ofReal hAbs).trans ((ENNReal.ofReal_toReal hxFin.ne).le.trans hRoot)
  simpa only [absMomentIntegrand, ← ENNReal.rpow_mul, one_div,
    inv_mul_cancel₀ hp₀.ne', ENNReal.rpow_one] using ENNReal.rpow_le_rpow h hp₀.le

private theorem signedMean_split (hH : H ≤ mΩ) {A : Set Ω} (hA : MeasurableSet[mΩ] A)
    {f : Ω → ℝ} (hf : AEMeasurable f P)
    (hFin : ∀ᵐ x ∂P, condLExp H P (absMomentIntegrand 1 f) x < ⊤) :
    mean f =ᵐ[P] mean (A.indicator f) + mean (Aᶜ.indicator f) := by
  let F := A.indicator f
  let V := Aᶜ.indicator f
  have hF := hf.indicator hA
  have hV := hf.indicator hA.compl
  have hFfin : ∀ᵐ x ∂P, condLExp H P (absMomentIntegrand 1 F) x < ⊤ := by
    have h := condLExp_mono (mΩ := H) (ae_of_all P (indicator_le A (absMomentIntegrand 1 f)))
    rw [← absMoment_indicator zero_lt_one] at h
    filter_upwards [h, hFin] with x hx hfin using hx.trans_lt hfin
  have hVfin : ∀ᵐ x ∂P, condLExp H P (absMomentIntegrand 1 V) x < ⊤ := by
    have h := condLExp_mono (mΩ := H) (ae_of_all P (indicator_le Aᶜ (absMomentIntegrand 1 f)))
    rw [← absMoment_indicator zero_lt_one] at h
    filter_upwards [h, hFin] with x hx hfin using hx.trans_lt hfin
  have hAdd (g : ℝ → ℝ≥0∞) (hg : Measurable g) (hzero : g 0 = 0) :
      condLExp H P (g ∘ f) =ᵐ[P] condLExp H P (g ∘ F) + condLExp H P (g ∘ V) := by
    have heq : g ∘ f = g ∘ F + g ∘ V := by
      ext x
      by_cases hx : x ∈ A <;> simp [F, V, hx, hzero]
    rw [heq]
    exact condLExp_add_left _ (hg.comp_aemeasurable hF)
  have hPos := hAdd ENNReal.ofReal ENNReal.measurable_ofReal ENNReal.ofReal_zero
  have hNeg := hAdd (fun x => ENNReal.ofReal (-x)) (ENNReal.measurable_ofReal.comp measurable_neg)
    (by simp)
  filter_upwards [(finiteParts (mΩ := mΩ) hH hF hFfin).2.2,
    (finiteParts (mΩ := mΩ) hH hV hVfin).2.2, hPos, hNeg] with x hF hV hPos hNeg
  simp only [Function.comp_def, Pi.add_apply, F, V] at hPos hNeg
  simp only [signedMean, Pi.add_apply, hPos, hNeg, ENNReal.toReal_add hF.1.ne hV.1.ne,
    ENNReal.toReal_add hF.2.ne hV.2.ne]
  ring

/-- Internal (#98; TeX L15254–15264). The shortening tail absorbs inverse powers. -/
theorem secondFluctuation_shortening_power {c ℓ p : ℝ} (hc : 0 < c) (hℓ : 0 < ℓ) (hp : 0 ≤ p) :
    ∃ M > (0 : ℝ), ∀ T > (0 : ℝ), T ^ (-p) * Real.exp (-c * T ^ (-ℓ)) ≤ M := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p / ℓ) c hc
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventually (Iio_mem_nhds zero_lt_one))
  refine ⟨max 1 ((max N 1) ^ (p / ℓ)), zero_lt_one.trans_le (le_max_left _ _), fun T hT => ?_⟩
  have heq : (T ^ (-ℓ)) ^ (p / ℓ) = T ^ (-p) := by
    rw [← Real.rpow_mul hT.le, show -ℓ * (p / ℓ) = -p by field_simp]
  rw [← heq]
  by_cases hlarge : N ≤ T ^ (-ℓ)
  · exact (hN _ hlarge).le.trans (le_max_left _ _)
  · have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hT.le _)
      ((le_of_not_ge hlarge).trans (le_max_left N 1)) (div_nonneg hp hℓ.le)
    have hexp : Real.exp (-c * T ^ (-ℓ)) ≤ 1 := by
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
        (Real.rpow_nonneg hT.le _))
    exact (mul_le_of_le_one_right (by positivity) hexp).trans (hpow.trans (le_max_right _ _))

private theorem shorteningMoment (hH : H ≤ mΩ) {A : Set Ω} (hA : MeasurableSet[mΩ] A)
    {T Y : Ω → ℝ} (hT : Measurable[H, borel ℝ] T) (hTpos : ∀ᵐ x ∂P, 0 < T x)
    (hY : AEMeasurable Y P) {c ℓ p M N K : ℝ} (hp : 0 < p) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hPow : ∀ t > (0 : ℝ), t ^ (-(4 * p)) * Real.exp (-c * t ^ (-ℓ)) ≤ K)
    (hCrude : condLExp H P (absMomentIntegrand (2 * p) Y) ≤ᵐ[P]
      fun x => ENNReal.ofReal (M * T x ^ (-(4 * p))))
    (hTail : condLExp H P (A.indicator (1 : Ω → ℝ≥0∞)) ≤ᵐ[P]
      fun x => ENNReal.ofReal (N * Real.exp (-c * T x ^ (-ℓ)))) :
    condLExp H P (absMomentIntegrand p (A.indicator Y)) ≤ᵐ[P]
      fun _ => ENNReal.ofReal (M + N * K) := by
  have : IsFiniteMeasure (P.trim hH) := isFiniteMeasure_trim hH
  let b (x : Ω) := ENNReal.ofReal (T x ^ (-(4 * p)))
  let U := absMomentIntegrand p Y
  let V := absMomentIntegrand (2 * p) Y
  let F (x : Ω) := (b x)⁻¹ * V x
  let G (x : Ω) := b x * A.indicator (1 : Ω → ℝ≥0∞) x
  have hb : Measurable[H] b := ENNReal.measurable_ofReal.comp (hT.pow_const _)
  have hVm : AEMeasurable V P := absMoment_measurable (mΩ := mΩ) hY _
  have hFm : AEMeasurable F P := ((hb.inv.mono hH le_rfl).aemeasurable.mul hVm)
  have hGm : AEMeasurable (A.indicator (1 : Ω → ℝ≥0∞)) P :=
    (measurable_const.indicator hA).aemeasurable
  have hPoint : A.indicator U ≤ᵐ[P] F + G := by
    filter_upwards [hTpos] with x ht
    by_cases ha : x ∈ A
    · have hG : G x = b x := by simp [G, ha]
      rw [Pi.add_apply, indicator_of_mem ha, hG]
      by_cases hx : U x ≤ b x
      · exact hx.trans le_add_self
      · have hb₀ : b x ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ht _))
        have hj : b x * U x ≤ U x ^ (2 : ℕ) := by
          rw [pow_two]
          exact mul_le_mul_left (le_of_not_ge hx) _
        have hs : U x ^ (2 : ℕ) = V x := by
          dsimp only [U, V, absMomentIntegrand]
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat, mul_comm p]
        rw [hs] at hj
        have hmul := mul_le_mul_right hj (b x)⁻¹
        rw [← mul_assoc, ENNReal.inv_mul_cancel hb₀ ENNReal.ofReal_ne_top, one_mul] at hmul
        exact hmul.trans le_self_add
    · rw [indicator_of_notMem ha]
      exact zero_le
  have hF : condLExp H P F ≤ᵐ[P] fun _ => ENNReal.ofReal M := by
    filter_upwards [hTpos, condLExp_mul_of_measurable_left hH hb.inv hVm, hCrude] with x ht he hx
    have hb₀ : b x ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ht _))
    refine (le_of_eq he).trans ((mul_le_mul_right hx _).trans_eq ?_)
    change (b x)⁻¹ * ENNReal.ofReal (M * T x ^ (-(4 * p))) = _
    rw [ENNReal.ofReal_mul hM, show ENNReal.ofReal (T x ^ (-(4 * p))) = b x from rfl,
      mul_left_comm, ENNReal.inv_mul_cancel hb₀ ENNReal.ofReal_ne_top, mul_one]
  have hG : condLExp H P G ≤ᵐ[P] fun _ => ENNReal.ofReal (N * K) := by
    filter_upwards [hTpos, condLExp_mul_of_measurable_left hH hb hGm, hTail] with x ht he hx
    refine (le_of_eq he).trans ((mul_le_mul_right hx _).trans ?_)
    dsimp only [b]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), mul_left_comm]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hPow (T x) ht) hN)
  rw [absMoment_indicator hp]
  exact (condLExp_add_upper (mΩ := mΩ) hFm hPoint hF hG).trans_eq
    (Eventually.of_forall fun _ => (ENNReal.ofReal_add hM (mul_nonneg hN
      ((mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1) _) (Real.exp_nonneg _)).trans
        (hPow 1 zero_lt_one)))).symm)

private theorem completedCentered (hH : H ≤ mΩ) {A B : Set Ω}
    (hA : MeasurableSet[mΩ] A) (hB : MeasurableSet[H] B)
    {Y T : Ω → ℝ} (hY : AEMeasurable Y P) (hSupport : B.indicator Y = Y)
    (hRange : ∀ᵐ x ∂P, T x ∈ Ioc 0 1)
    (hFin : ∀ᵐ x ∂P, condLExp H P (absMomentIntegrand 1 Y) x < ⊤)
    {p κ C D : ℝ} (hp : 1 ≤ p) (hκ : κ ≤ 1 / 2) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hRaw : condLExp H P (absMomentIntegrand p (Y - mean Y)) ≤ᵐ[P]
      fun x => ENNReal.ofReal (C * T x ^ (p * (-1 + 2 * κ))))
    (hErr : condLExp H P (absMomentIntegrand p (Aᶜ.indicator Y)) ≤ᵐ[P] fun _ => ENNReal.ofReal D) :
    let F := A.indicator Y
    condLExp H P (absMomentIntegrand p (F - mean F)) ≤ᵐ[P]
      B.indicator (fun x => ENNReal.ofReal
        ((2 : ℝ) ^ p * (C + (2 : ℝ) ^ p * (D + D)) * T x ^ (p * (-1 + 2 * κ)))) := by
  intro F
  have : IsFiniteMeasure (P.trim hH) := isFiniteMeasure_trim hH
  let V := Aᶜ.indicator Y
  let Yc := Y - mean Y
  let Vc := V - mean V
  have hV : AEMeasurable V P := hY.indicator hA.compl
  have hYc : AEMeasurable Yc P := hY.sub (((measurable_condLExp' H P _).ennreal_toReal).sub
    ((measurable_condLExp' H P _).ennreal_toReal)).aemeasurable
  have hFinV : ∀ᵐ x ∂P, condLExp H P (absMomentIntegrand 1 V) x < ⊤ := by
    have h := condLExp_mono (mΩ := H) (ae_of_all P (indicator_le Aᶜ (absMomentIntegrand 1 Y)))
    rw [← absMoment_indicator zero_lt_one] at h
    filter_upwards [h, hFin] with x hx hf using hx.trans_lt hf
  have hMeanV : condLExp H P (absMomentIntegrand p (mean V)) ≤ᵐ[P] fun _ => ENNReal.ofReal D := by
    refine (condLExp_mono (mΩ := H) (signedMean_moment (mΩ := mΩ) hH hV hp hFinV)).trans ?_
    rw [condLExp_eq_self hH P (measurable_condLExp H P _)]
    exact hErr
  have hVc := condMoment_sub (mΩ := mΩ) p (zero_le_one.trans hp) hV hErr hMeanV
  have hEq : F - mean F =ᵐ[P] Yc - Vc := by
    filter_upwards [signedMean_split (mΩ := mΩ) hH hA hY hFin] with x hx
    change F x - mean F x = Y x - mean Y x - (V x - mean V x)
    rw [show mean Y x = mean F x + mean V x from hx]
    have hdec : Y x = F x + V x := by
      by_cases hx : x ∈ A <;> simp [F, V, hx]
    linarith only [hdec]
  have hTotal := (condLExp_congr_ae (mΩ := H) (hEq.mono fun _ hx => congrArg
      (fun t : ℝ => ENNReal.ofReal |t| ^ p) hx)).le.trans
    (condMoment_sub (mΩ := mΩ) p (zero_le_one.trans hp) hYc hRaw hVc)
  have hFS : B.indicator F = F := by
    dsimp only [F]
    rw [indicator_indicator, inter_comm, ← indicator_indicator, hSupport]
  have hCenterSupport : B.indicator (F - mean F) =ᵐ[P] F - mean F := by
    have hm := signedMean_indicator (mΩ := mΩ) hH hB (hY.indicator hA)
    change mean (B.indicator F) =ᵐ[P] B.indicator (mean F) at hm
    rw [hFS] at hm
    filter_upwards [hm] with x hx
    by_cases hb : x ∈ B
    · rw [indicator_of_mem hb]
    · have hF : F x = 0 := (congrFun hFS x).symm.trans (indicator_of_notMem hb F)
      rw [indicator_of_notMem hb, Pi.sub_apply, hF, hx, indicator_of_notMem hb, sub_zero]
  have hFc : AEMeasurable (F - mean F) P := (hY.indicator hA).sub
    (((measurable_condLExp' H P _).ennreal_toReal).sub
      ((measurable_condLExp' H P _).ennreal_toReal)).aemeasurable
  have hMask := condLExp_indicator (mΩ := mΩ) hH hB (absMoment_measurable (mΩ := mΩ) hFc p)
  rw [← absMoment_indicator (zero_lt_one.trans_le hp)] at hMask
  have hInner := condLExp_congr_ae (mΩ := H) (hCenterSupport.mono fun _ hx => congrArg
    (fun t : ℝ => ENNReal.ofReal |t| ^ p) hx)
  filter_upwards [hMask, hInner, hTotal, hRange] with x hMask hInner hTotal hx
  by_cases hAct : x ∈ B
  · rw [indicator_of_mem hAct]
    refine hTotal.trans ?_
    have hCw : 0 ≤ C * T x ^ (p * (-1 + 2 * κ)) := mul_nonneg hC (Real.rpow_nonneg hx.1.le _)
    rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_add hD hD, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
      ← ENNReal.ofReal_add hCw (by positivity),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
    have hw : 1 ≤ T x ^ (p * (-1 + 2 * κ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx.1 hx.2 (mul_nonpos_of_nonneg_of_nonpos
        (zero_le_one.trans hp) (by linarith))
    apply ENNReal.ofReal_le_ofReal
    have hD' : (2 : ℝ) ^ p * (D + D) ≤
        (2 : ℝ) ^ p * (D + D) * T x ^ (p * (-1 + 2 * κ)) :=
      le_mul_of_one_le_right (by positivity) hw
    calc
      _ ≤ (2 : ℝ) ^ p * (C * T x ^ (p * (-1 + 2 * κ)) +
          (2 : ℝ) ^ p * (D + D) * T x ^ (p * (-1 + 2 * κ))) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hD') (by positivity)
      _ = (2 : ℝ) ^ p * (C + (2 : ℝ) ^ p * (D + D)) * T x ^ (p * (-1 + 2 * κ)) := by ring
  · change condLExp H P (fun x => ENNReal.ofReal |(F - mean F) x| ^ p) x ≤ _
    rw [← hInner, show (fun x => ENNReal.ofReal |B.indicator (F - mean F) x| ^ p) =
      absMomentIntegrand p (B.indicator (F - mean F)) from rfl, hMask,
      indicator_of_notMem hAct, indicator_of_notMem hAct]

private theorem completedExcess (hGH : G ≤ H) (hH : H ≤ mΩ)
    {T F : Ω → ℝ} (hT : Measurable[H, borel ℝ] T) (hRange : ∀ᵐ x ∂P, T x ∈ Ioc 0 1)
    (hF : AEMeasurable F P) {I : Set Ω} (hI : MeasurableSet[H] I)
    {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) {κ Cp Cq Cr : ℝ}
    (hq : (p : ℝ) * (1 - κ) ≤ q * κ) (hCp : 0 < Cp) (hCq : 0 ≤ Cq) (hCr : 0 ≤ Cr)
    (hCrude : condLExp H P (absMomentIntegrand (2 * (p : ℝ)) F) ≤ᵐ[P] fun x =>
      ENNReal.ofReal (Cp * T x ^ (-4 * (p : ℝ))))
    (hCentered : condLExp H P (absMomentIntegrand q (F - mean F)) ≤ᵐ[P] fun x =>
      ENNReal.ofReal (Cq * T x ^ ((q : ℝ) * (-1 + 2 * κ))))
    (hInteger : condLExp G P (I.indicator (fun x => ENNReal.ofReal (T x ^ (-2 * (p : ℝ))))) ≤ᵐ[P]
      fun _ => ENNReal.ofReal Cr) :
    @condMoment Ω mΩ P G p (fun x => F x - mean (Iᶜ.indicator F) x - T x ^ (-1 + κ)) ≤ᵐ[P]
      fun _ => ENNReal.ofReal (Cq + Cp ^ (1 / 2 : ℝ) * Cr) := by
  have : IsFiniteMeasure (P.trim hH) := isFiniteMeasure_trim hH
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp
  let Z := F - mean F
  let tail (x : Ω) := ENNReal.ofReal (Z x - T x ^ (-1 + κ)) ^ (p : ℝ)
  let f := absMomentIntegrand (p : ℝ) F
  let w (x : Ω) := ENNReal.ofReal (T x ^ (-2 * (p : ℝ)))
  let M := ENNReal.ofReal (Cp ^ (1 / 2 : ℝ))
  have hZ : AEMeasurable Z P := hF.sub (((measurable_condLExp' H P _).ennreal_toReal).sub
    ((measurable_condLExp' H P _).ennreal_toReal)).aemeasurable
  have hta : AEMeasurable tail P := (ENNReal.measurable_ofReal.comp_aemeasurable
    (hZ.sub (((hT.mono hH le_rfl).pow_const _).aemeasurable))).pow_const _
  have hfa : AEMeasurable f P := absMoment_measurable (mΩ := mΩ) hF _
  have hTail : condLExp G P tail ≤ᵐ[P] fun _ => ENNReal.ofReal Cq := by
    simpa only [condLExp_const (hGH.trans hH) P] using tower_upper (mΩ := mΩ) hGH hH
      (condPositiveExcess (mΩ := mΩ) hH hT hRange hZ hCq hp hpq hq hCentered)
  have hCap := capMoment_root (mΩ := mΩ) hH hF hp₀ hCp (hRange.mono fun _ h => h.1) hCrude
  have hb : condLExp H P (I.indicator f) ≤ᵐ[P] M • I.indicator w := by
    filter_upwards [condLExp_indicator (mΩ := mΩ) hH hI hfa, hCap] with x hi hx
    by_cases hmem : x ∈ I
    · simpa only [hi, Pi.smul_apply, smul_eq_mul, indicator_of_mem hmem, M, w,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hCp.le _)] using hx
    · simp [hi, hmem]
  have hCapTower : condLExp G P (I.indicator f) ≤ᵐ[P] fun _ =>
      ENNReal.ofReal (Cp ^ (1 / 2 : ℝ) * Cr) := by
    filter_upwards [tower_upper (mΩ := mΩ) hGH hH hb, hInteger,
      condLExp_smul' (mΩ := G) (P := P) (I.indicator w) (c := M) ENNReal.ofReal_ne_top]
      with x hx hi hm
    exact (hx.trans_eq hm).trans ((mul_le_mul_right hi M).trans_eq
      (ENNReal.ofReal_mul (Real.rpow_nonneg hCp.le _)).symm)
  have hPoint : (fun x => ENNReal.ofReal (F x - mean (Iᶜ.indicator F) x - T x ^ (-1 + κ)) ^
      (p : ℝ)) ≤ᵐ[P] tail + I.indicator f := by
    filter_upwards [signedMean_indicator (mΩ := mΩ) hH hI.compl hF, hRange] with x hx ht
    change ENNReal.ofReal (F x - mean (Iᶜ.indicator F) x - T x ^ (-1 + κ)) ^ (p : ℝ) ≤
      tail x + I.indicator f x
    rw [hx]
    by_cases hmem : x ∈ I
    · rw [indicator_of_notMem (show x ∉ Iᶜ from not_not_intro hmem), sub_zero,
        indicator_of_mem hmem]
      exact (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ((sub_le_self _
        (Real.rpow_nonneg ht.1.le _)).trans (le_abs_self _))) hp₀.le).trans le_add_self
    · rw [indicator_of_mem (show x ∈ Iᶜ from hmem), indicator_of_notMem hmem, add_zero]
      exact le_rfl
  exact (condLExp_add_upper (mΩ := mΩ) hta hPoint hTail hCapTower).trans_eq
    (Eventually.of_forall fun _ =>
      (ENNReal.ofReal_add hCq (mul_nonneg (Real.rpow_nonneg hCp.le _) hCr)).symm)

end ConditionalMoments

section Run

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ} {Ω : Type uLaw} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}
  {χ ρ : ℝ → ℝ} {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)} {b₀ : RestartState S ϰ a ε δ γ₀}

private theorem measurable_level :
    Measurable (fun b : RestartState S ϰ a ε δ γ₀ => b.val.2) := by
  let : MeasurableSpace (OneFormVal 𝔤) := borel _
  let : MeasurableSpace V := borel _
  let coords (b : RestartState S ϰ a ε δ γ₀) :=
    (b.val.2, b.val.1.Aplus, b.val.1.Hplus,
      (fun φ : testFunctions => b.val.1.Aminus φ), (fun φ : testFunctions => b.val.1.Hminus φ))
  exact measurable_fst.comp (show Measurable coords from Measurable.of_comap_le le_rfl)

omit [IsProbabilityMeasure P] in
private theorem cap_range (hRun : RunData D k χ ρ P 𝓕 W b₀ R) (j : ℕ) :
    ∀ᵐ x ∂P, R.T (j + 1) x ∈ Ioc 0 1 := by
  filter_upwards [hRun.2.2.2.2 j] with x hx
  have hL : (1 : ℝ) ≤ (R.state j x).val.2 := by
    exact_mod_cast (R.state j x).property.1
  exact ⟨NNReal.coe_pos.mpr (hx.1.trans_le hx.2.1),
    (forecast_stateCap_le_inv_index_internal S (R.state j x)).trans (inv_le_one_of_one_le₀ hL)⟩

omit [IsProbabilityMeasure P] in
private theorem whole_measurable (hRun : RunData D k χ ρ P 𝓕 W b₀ R) (j : ℕ) :
    MeasurableSet[mΩ] (R.whole D W (j + 1)) := measurableSet_eq_fun
  ((hRun.2.2.2.1 j).2.2.2.1.mono (R.G.le (j + 1)) le_rfl)
  ((hRun.2.2.2.1 j).2.1.mono (R.G.le j) le_rfl)

/-- Internal (#98; TeX L15294–15300). Completion-centered estimates imply the
previous-history excess bound by separating the integer-cap event. -/
theorem secondFluctuationAt_of_completedCentered (hRun : RunData D k χ ρ P 𝓕 W b₀ R)
    (q : ℕ → ℕ) (hq : ∀ p, 0 < q p) (hpq : ∀ p, p ≤ q p)
    (hqκ : ∀ p : ℕ, (p : ℝ) * (1 - kappaOf ϰ) ≤ q p * kappaOf ϰ)
    {Crude : ℝ → ℝ} {Rare : ℝ → ℝ → ℝ} {Centered : ℕ → ℝ}
    (hE : UnrestrictedAt D k R P W Crude) (hF : RareErrorsAt D k R P W Rare)
    (hCentered : ∀ p : ℕ, 0 < p → 0 < Centered p ∧ ∀ j : ℕ,
      let F := (R.whole D W (j + 1)).indicator (R.second D k W (j + 1))
      condLExp (R.G j) P (absMomentIntegrand (p : ℝ) (F - signedMean P (R.G j) F)) ≤ᵐ[P]
        (R.active D k (j + 1)).indicator (fun x => ENNReal.ofReal
          (Centered p * R.T (j + 1) x ^ ((p : ℝ) * (-1 + 2 * kappaOf ϰ))))) :
    let Cp (p : ℕ) := Centered p + (Centered (q p) + (Crude p) ^ (1 / 2 : ℝ) * Rare 1 (2 * p))
    SecondFluctuationAt D k R P W Cp := by
  classical
  intro Cp p hp
  have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨hC, hCenter⟩ := hCentered p hp
  obtain ⟨hCq, hCenterq⟩ := hCentered (q p) (hq p)
  obtain ⟨hCrude, hRows⟩ := hE p hp₁
  obtain ⟨hCrude₁, hRows₁⟩ := hE 1 le_rfl
  obtain ⟨hRare, hRareRows⟩ := hF 1 (2 * p) zero_lt_one (by positivity)
  refine ⟨by dsimp only [Cp]; positivity, fun m => ?_⟩
  dsimp only
  let j := m + 1
  let T := R.T (j + 1)
  let I := {x | T x = (R.L j x)⁻¹}
  let A := {x | T x < (R.L j x)⁻¹}
  let Y := R.second D k W (j + 1)
  let F := (R.whole D W (j + 1)).indicator Y
  let Fstrict := (R.whole D W (j + 1) ∩ A).indicator Y
  let G := R.G m
  let H := R.G (mΩ := mΩ) j
  let _ : MeasurableSpace Ω := mΩ
  have hGH : G ≤ H := R.G.mono (Nat.le_succ m)
  have hH : H ≤ mΩ := R.G.le j
  have hT : Measurable[H, borel ℝ] T := (hRun.2.2.2.1 j).2.1.coe_nnreal_real
  have hLevel : Measurable[H, borel ℝ] (R.L j) :=
    (measurable_of_countable (fun z : ℕ => (z : ℝ))).comp
      (measurable_level.comp (hRun.2.2.2.1 j).1)
  have hI : MeasurableSet[H] I := measurableSet_eq_fun hT hLevel.inv
  have hA : A = Iᶜ := by
    ext x
    rcases rareErrors_integer_cap_cases (R := R) j x with hx | hx
    · exact iff_of_false (fun h => hx.not_lt h) (fun h => h hx)
    · exact iff_of_true hx hx.ne
  have hStrict : Fstrict = Iᶜ.indicator F := by
    dsimp only [Fstrict, F]
    rw [hA, indicator_indicator, inter_comm]
  have hY : AEMeasurable Y P := (hRows j).2.1
  have hRange := cap_range hRun j
  have hFm : AEMeasurable F P := hY.indicator (whole_measurable hRun j)
  have hCrudeOf {r C : ℝ} (hr : 0 < r)
      (h : condLExp H P (absMomentIntegrand (2 * r) Y) ≤ᵐ[P]
        (R.active D k (j + 1)).indicator (fun x => ENNReal.ofReal (C * T x ^ (-4 * r)))) :
      condLExp H P (absMomentIntegrand (2 * r) F) ≤ᵐ[P] fun x =>
        ENNReal.ofReal (C * T x ^ (-4 * r)) := by
    rw [show F = (R.whole D W (j + 1)).indicator Y from rfl,
      absMoment_indicator (mul_pos (by norm_num) hr)]
    exact (condLExp_mono (ae_of_all P (indicator_le _ _))).trans
      (h.mono fun x hx => hx.trans (indicator_le _ _ x))
  have hFone := capMoment_root hH hFm (by norm_num : (0 : ℝ) < 1) hCrude₁
    (hRange.mono fun _ hx => hx.1) (hCrudeOf (by norm_num) (hRows₁ j).2.2.2.2.1)
  have hFin : ∀ᵐ x ∂P, condLExp H P (absMomentIntegrand 1 F) x < ⊤ :=
    hFone.mono fun _ hx => hx.trans_lt ENNReal.ofReal_lt_top
  have hFinStrict : ∀ᵐ x ∂P, condLExp H P (absMomentIntegrand 1 Fstrict) x < ⊤ := by
    rw [hStrict, absMoment_indicator zero_lt_one]
    filter_upwards [hFin, condLExp_mono (mΩ := H)
      (ae_of_all P (indicator_le Iᶜ (absMomentIntegrand 1 F)))] with x hx hle
    exact hle.trans_lt hx
  have hFC : 0 ≤ Centered (q p) + (Crude p) ^ (1 / 2 : ℝ) * Rare 1 (2 * p) := by positivity
  have hFsm : AEMeasurable Fstrict P := hStrict.symm ▸ hFm.indicator (hH _ hI.compl)
  refine ⟨finiteParts hH hFm hFin, finiteParts hH hFsm hFinStrict, ?_, ?_⟩
  · filter_upwards [hCenter j] with x hx
    refine hx.trans ?_
    by_cases ha : x ∈ R.active D k (j + 1)
    · rw [indicator_of_mem ha, indicator_of_mem ha]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hFC) (Real.rpow_nonneg (NNReal.coe_nonneg _) _))
    · simp [ha]
  · change @condMoment Ω mΩ P G p (fun x => F x - signedMean P H Fstrict x -
      T x ^ (-1 + kappaOf ϰ)) ≤ᵐ[P] fun _ => ENNReal.ofReal (Cp p)
    rw [hStrict]
    refine (completedExcess hGH hH hT hRange hFm hI hp (hpq p) (hqκ p) hCrude hCq.le hRare.le
      (hCrudeOf hp₀ (hRows j).2.2.2.2.1) ((hCenterq j).mono fun x hx =>
        hx.trans (indicator_le _ _ x)) ((hRareRows m).mono fun _ hx =>
        by simpa only [j, T, I, G, neg_mul] using hx.2.2.1)).trans ?_
    exact ae_of_all P fun _ => ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hC.le)

/-- Internal (#98; TeX L15254–15300). The unrestricted centered second-group moment
implies the completed estimate and the previous-history excess. Uses the crude moment,
the shortening tail and the integer-cap moment at their respective histories. -/
theorem secondFluctuationAt_of_unmaskedCentered (hRun : RunData D k χ ρ P 𝓕 W b₀ R)
    (hκ : kappaOf ϰ ≤ 1 / 2) (q : ℕ → ℕ) (hq : ∀ p, 0 < q p) (hpq : ∀ p, p ≤ q p)
    (hqκ : ∀ p : ℕ, (p : ℝ) * (1 - kappaOf ϰ) ≤ q p * kappaOf ϰ)
    {c C : ℝ} {Crude : ℝ → ℝ} {Rare : ℝ → ℝ → ℝ} {Centered : ℕ → ℝ}
    (K : ℕ → ℝ) (hK : ∀ p, 0 < K p)
    (hPow : ∀ (p : ℕ) (t : ℝ), 0 < t →
      t ^ (-(4 * (p : ℝ))) * Real.exp (-c * t ^ (-lambda1Of ϰ)) ≤ K p)
    (hE : UnrestrictedAt D k R P W Crude) (hRare : RareAt D k R P W c C)
    (hF : RareErrorsAt D k R P W Rare)
    (hCentered : ∀ p : ℕ, 0 < p → 0 < Centered p ∧ ∀ j : ℕ,
      let Y := R.second D k W (j + 1)
      condLExp (R.G j) P (absMomentIntegrand (p : ℝ) (Y - signedMean P (R.G j) Y)) ≤ᵐ[P]
        fun x => ENNReal.ofReal (Centered p * R.T (j + 1) x ^ ((p : ℝ) * (-1 + 2 * kappaOf ϰ)))) :
    let Dp (p : ℕ) := Crude p + C * K p
    let Cp (p : ℕ) := (2 : ℝ) ^ (p : ℝ) * (Centered p + (2 : ℝ) ^ (p : ℝ) * (Dp p + Dp p))
    SecondFluctuationAt D k R P W
      (fun p => Cp p + (Cp (q p) + (Crude p) ^ (1 / 2 : ℝ) * Rare 1 (2 * p))) := by
  classical
  intro Dp Cp
  refine secondFluctuationAt_of_completedCentered hRun q hq hpq hqκ hE hF
    (Centered := Cp) fun p hp => ?_
  have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨hC, hRaw⟩ := hCentered p hp
  obtain ⟨hCrude, hRows⟩ := hE p hp₁
  obtain ⟨hCrude₁, hRows₁⟩ := hE 1 le_rfl
  have hC₀ := hRare.2.1
  have hDp : 0 < Dp p := by dsimp only [Dp]; positivity [hK p]
  refine ⟨by dsimp only [Cp]; positivity, fun j => ?_⟩
  let Y := R.second D k W (j + 1)
  let T := R.T (j + 1)
  let A := R.whole D W (j + 1)
  let B := R.active D k (j + 1)
  let H := R.G j
  let _ : MeasurableSpace Ω := mΩ
  have hH : H ≤ mΩ := R.G.le j
  have hT : Measurable[H, borel ℝ] T := (hRun.2.2.2.1 j).2.1.coe_nnreal_real
  have hRange := cap_range hRun j
  have hPos : ∀ᵐ x ∂P, 0 < T x := hRange.mono fun _ hx => hx.1
  have hA : MeasurableSet[mΩ] A := whole_measurable hRun j
  have hB : MeasurableSet[H] B := (hRun.2.2.2.1 j).2.2.1
    (measurableSet_singleton (0 : ℝ≥0)).compl
  have hY : AEMeasurable Y P := (hRows j).2.1
  have hSupport : B.indicator Y = Y := by
    ext x
    by_cases hx : x ∈ B
    · exact indicator_of_mem hx Y
    · rw [indicator_of_notMem hx]
      exact (ite_eq_right hx).symm
  have hDropMask {F : Ω → ℝ≥0∞} {f : Ω → ℝ≥0∞}
      (h : condLExp H P F ≤ᵐ[P] B.indicator f) : condLExp H P F ≤ᵐ[P] f :=
    h.mono fun x hx => hx.trans (indicator_le B f x)
  have hFin : ∀ᵐ x ∂P, condLExp H P (absMomentIntegrand 1 Y) x < ⊤ := by
    have hRoot := capMoment_root hH hY (by norm_num : (0 : ℝ) < 1) hCrude₁ hPos
      (hDropMask (hRows₁ j).2.2.2.2.1)
    exact hRoot.mono fun _ hx => hx.trans_lt ENNReal.ofReal_lt_top
  have hTail := (hRare.2.2 j).2.2.1
  have hError := shorteningMoment hH hA.compl hT hPos hY hp₀ hCrude.le hC₀.le (hPow p)
    (by simpa only [neg_mul] using hDropMask (hRows j).2.2.2.2.1) hTail
  exact completedCentered hH hA hB hY hSupport hRange hFin hp₁ hκ hC.le hDp.le (hRaw j) hError

end Run

section IncomingKernel

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ} {Ω : Type uLaw} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}
  {χ ρ : ℝ → ℝ} {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)} {b₀ : RestartState S ϰ a ε δ γ₀}

/-- Internal (#98; TeX L15265–15295). Hold the incoming parameters fixed when
centering a measurable row under the restarted tested Wiener law. -/
theorem secondFluctuation_incomingCentered (hW : IsCylindricalWiener 𝓕 P W)
    (hRun : RunData D k χ ρ P 𝓕 W b₀ R) (m : ℕ) (p : ℝ)
    {X : Type*} [MeasurableSpace X] {θ : Ω → X} (hθ : Measurable[R.G m] θ)
    {J : X × TestedWienerPath (NoiseSpace 𝔤 V) → ℝ} (hJ : Measurable J)
    {Y : Ω → ℝ} (hY : Y =ᵐ[P] fun x => J (θ x, testedWienerPath (shiftNoise W (R.t m)) x))
    (hInt : ∀ᵐ x ∂P, Integrable (fun y => J (θ x, y)) (P.map (testedWienerPath W))) :
    let ν := P.map (testedWienerPath W)
    let μ q := ∫ y, J (q, y) ∂ν
    condLExp (R.G m) P (absMomentIntegrand p (Y - signedMean P (R.G m) Y)) =ᵐ[P]
      fun x => ∫⁻ y, ENNReal.ofReal |J (θ x, y) - μ (θ x)| ^ p ∂ν := by
  intro ν μ
  let H := R.G m
  let _ : MeasurableSpace Ω := mΩ
  have hm : Measurable μ := (hJ.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hPos := forecast_condLExp_eq_incoming_integral_internal hW hRun m hθ
    (ENNReal.measurable_ofReal.comp hJ)
  have hNeg := forecast_condLExp_eq_incoming_integral_internal hW hRun m hθ
    (ENNReal.measurable_ofReal.comp hJ.neg)
  have hMean : signedMean P H Y =ᵐ[P] μ ∘ θ := by
    filter_upwards [condLExp_congr_ae (mΩ := H) (hY.mono fun _ h => congrArg ENNReal.ofReal h),
      condLExp_congr_ae (mΩ := H)
        (hY.mono fun _ h => congrArg (fun v : ℝ => ENNReal.ofReal (-v)) h),
      hPos, hNeg, hInt] with x h₁ h₂ hp hn hi
    unfold signedMean
    rw [h₁.trans hp, h₂.trans hn]
    exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi).symm
  let Jc (q : X × TestedWienerPath (NoiseSpace 𝔤 V)) := ENNReal.ofReal |J q - μ q.1| ^ p
  have hJc : Measurable Jc := (ENNReal.measurable_ofReal.comp
    (continuous_abs.measurable.comp (hJ.sub (hm.comp measurable_fst)))).pow_const _
  have hEq : absMomentIntegrand p (Y - signedMean P H Y) =ᵐ[P]
      fun x => Jc (θ x, testedWienerPath (shiftNoise W (R.t m)) x) := by
    filter_upwards [hY, hMean] with x hy hmean
    simp only [Jc, absMomentIntegrand, Pi.sub_apply, hy, hmean, Function.comp_apply]
  exact (condLExp_congr_ae (mΩ := H) hEq).trans
    (forecast_condLExp_eq_incoming_integral_internal hW hRun m hθ hJc)

end IncomingKernel

section Midpoint

open scoped ContDiff
open Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Kernel" => (ℝ → Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn)

private theorem prepared_mono (S : YMHSetting n 𝔤 V) {ϰ : ℝ} {m T : ℝ≥0}
    (hm : 0 < m) (hmT : m ≤ T) {z : Split 𝔤 V} {d : Prepared S}
    (h : IsPrepared S ϰ T z d) : IsPrepared S ϰ m z d := by
  have hm' : (0 : ℝ) < m := NNReal.coe_pos.mpr hm
  have hle : (m : ℝ) ≤ T := NNReal.coe_le_coe.mpr hmT
  have hi : Icc (0 : ℝ) m ⊆ Icc 0 T := Icc_subset_Icc_right hle
  have hj : Ioc (0 : ℝ) m ⊆ Ioc 0 T := Ioc_subset_Ioc_right hle
  obtain ⟨A, H, hA, hH, hBs, hgA, hgH, hgR, hB, hg, hg', hgCont, hSol, hC, hΦ,
    hq, hp', hp⟩ := h
  exact ⟨A, H, hA, hH, hBs, hgA, hgH, hgR, hB.mono_horizon hm' hle,
    fun s hs => hg s (hi hs), fun s hs => hg' s (hj hs),
    fun s hs => (hgCont s (hi hs)).mono_left (nhdsWithin_mono s hi),
    isDeterministicSystemSol_mono_horizon hSol hm' hle,
    (deterministicContinuityNorm_mono_horizon _ _ _ _ hle).trans_lt hC,
    (deterministicContinuityNorm_mono_horizon _ _ _ _ hle).trans_lt hΦ,
    IsCovHeatKernelCurv.mono_horizon S S.bracket hle hq,
    IsFundamentalSolOn.mono_horizon hle hp', IsFundamentalSolOn.mono_horizon hle hp⟩

/-- Internal (#98; TeX L15272–15293). The selected midpoint transfer and its rough-carrier
curl are the quadratic-mean window limits for the glued value and curl kernels. -/
theorem secondFluctuation_midpointWindow (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise} (hW : IsCylindricalWiener 𝓕 P W)
    {ϰ T : ℝ} (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hT : T ∈ Ioc (0 : ℝ) (1 / 128))
    {z : Split 𝔤 V} {d : Prepared S} (hPrep : IsPrepared S ϰ T.toNNReal z d)
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (v : Ω → C(Torus2, Conn))
    (hWin : ∀ᵐ x ∂P, ∃ U Z U₁, ModWindowData S ϰ T (T / 2) χ ρ d (W x) U Z U₁ (v x))
    {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Icc (T / 2) 2) B)
    (hAgree : EqOn B d.B (Icc (T / 2) T)) {qp : Kernel}
    (hqp : IsCovHeatKernelCurv S S.bracket (2 - T / 2) (fun r => B (T / 2 + r)) qp)
    {Kp : ℝ → Torus2 → Torus2 → Conn →L[ℝ] Conn}
    (hKp : ∀ t ∈ Ioc (T / 2) 2, ∀ x y,
      Tendsto (fun r => qp r y (t - T / 2) x) (𝓝[>] 0) (𝓝 (Kp t x y))) :
    let Q s y t x := ∫ w, (Kp t x w).comp (d.q s y (T / 2) w)
    let Wc : Ω → ℝ → TestDual Conn := fun sample r => noiseConn (W sample r)
    (∀ x, Tendsto (fun u : ℝ × ℝ => eLpNorm (fun sample =>
      noisePathIntegral (Wc sample) (fun s y => Q s y T x) u.1 u.2 - v sample x) 2 P)
      (𝓝[>] 0 ×ˢ 𝓝[<] (T / 2)) (𝓝 0)) ∧
    ∃ (K : Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn) (U : Torus2 × Ω → Conn),
      (∀ x s, s ∈ Ioo (0 : ℝ) (T / 2) → ∀ y w,
        K x s y w 0 = covariantCurl S (d.B T) (fun z => Q s y T z w) x ∧
        K x s y w 1 = -covCodiff S.bracket (d.B T) (fun z => Q s y T z w) x) ∧
      StronglyMeasurable U ∧
      (∀ x, Tendsto (fun u : ℝ × ℝ => eLpNorm (fun sample =>
        noisePathIntegral (Wc sample) (K x) u.1 u.2 - U (x, sample)) 2 P)
        (𝓝[>] 0 ×ˢ 𝓝[<] (T / 2)) (𝓝 0)) ∧
      ∀ᵐ sample ∂P, ∀ᵐ x ∂(volume : Measure Torus2),
        U (x, sample) 0 = covariantCurl S (d.B T) (v sample) x := by
  classical
  intro Q Wc
  let m := T / 2
  have hm : 0 < m := half_pos hT.1
  have hmT : m ≤ T := half_le_self hT.1.le
  have hm' : m ∈ Ioc (0 : ℝ) (1 / 128) := ⟨hm, hmT.trans hT.2⟩
  have hAdd : m + m = T := by dsimp only [m]; ring
  have hLag : T - m = m := by linarith only [hAdd]
  have hEnd : B T = d.B T := hAgree ⟨hmT, le_rfl⟩
  have hPrep' : IsPrepared S ϰ m.toNNReal z d := prepared_mono S
    (Real.toNNReal_pos.mpr hm) (Real.toNNReal_le_toNNReal hmT) hPrep
  have hI : IsInitialClassFlow S (kappaOf ϰ) T d.A₀ d.B := by
    obtain ⟨_, _, _, _, _, _, _, _, hi, _⟩ := hPrep
    simpa only [Real.coe_toNNReal _ hT.1.le] using hi
  have hKernels : IsCovHeatKernelCurv S S.bracket T d.B d.q ∧
      IsCovHeatKernel (higgsAct S) T d.B d.p := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq, _, hp⟩ := hPrep
    simpa only [Real.coe_toNNReal _ hT.1.le] using And.intro hq hp
  have hShift : EqOn (fun r => B (m + r)) (fun r => d.B (m + r)) (Icc 0 m) := by
    intro r hr
    exact hAgree ⟨le_add_of_nonneg_right hr.1, (add_le_add_right hr.2 m).trans_eq hAdd⟩
  have hEx : ∀ᵐ sample ∂P, ∃ (U : TestDual Conn) (u : ℝ → Torus2 → Conn),
      (∃ F Z, IsLinearLimit ϰ m χ ρ d.q d.p (W sample) F Z ∧ U = F m) ∧
      IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) m (fun r => B (m + r)) U u ∧
      u m = ⇑(v sample) := by
    filter_upwards [hWin] with sample ⟨F, Z, U₁, hWn⟩
    obtain ⟨_, u, hu, hv⟩ := hWn.2.2 hm
    rw [hLag] at hu hv
    have hu' : IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) m
        (fun r => B (m + r)) (F m) u := by
      refine ⟨⟨hu.1.1, ?_⟩, hu.2⟩
      intro r hr x
      change HasDerivAt (fun r => u r x) (covLapCurv S S.bracket (B (m + r)) (u r) x) r
      rw [show B (m + r) = d.B (m + r) from hShift (Ioc_subset_Icc_self (interior_subset hr))]
      exact hu.1.2 r hr x
    exact ⟨F m, u, ⟨F, Z, isLinearLimit_restrict_internal S hm hmT hT.2 hχ d.q d.p hWn.1, rfl⟩,
      hu', hv⟩
  let rel (sample : Ω) (U : TestDual Conn) (u : ℝ → Torus2 → Conn) :=
    (∃ F Z, IsLinearLimit ϰ m χ ρ d.q d.p (W sample) F Z ∧ U = F m) ∧
      IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) m (fun r => B (m + r)) U u ∧
      u m = ⇑(v sample)
  let sel (sample : Ω) : TestDual Conn × (ℝ → Torus2 → Conn) :=
    if h : ∃ a : TestDual Conn × (ℝ → Torus2 → Conn), rel sample a.1 a.2 then Classical.choose h
    else (0, 0)
  let U sample := (sel sample).1
  let u sample := (sel sample).2
  have hSel : ∀ᵐ sample ∂P, rel sample (U sample) (u sample) := by
    filter_upwards [hEx] with sample ⟨U₀, u₀, h⟩
    have he : ∃ a : TestDual Conn × (ℝ → Torus2 → Conn), rel sample a.1 a.2 := ⟨(U₀, u₀), h⟩
    simpa only [U, u, sel, dite_eq_left he] using Classical.choose_spec he
  have hSource : ∀ᵐ sample ∂P, ∃ F Z, IsLinearLimit ϰ (m - 0) χ ρ
      (fun r y t x => d.q (0 + r) y (0 + t) x) (fun r y t x => d.p (0 + r) y (0 + t) x)
      (fun r => W sample (0 + r) - W sample 0) F Z ∧ U sample = F (m - 0) ∧
      IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) m (fun r => B (m + r))
        (U sample) (u sample) := by
    filter_upwards [hSel] with sample ⟨⟨F, Z, hLin, hU⟩, hu, _⟩
    exact ⟨F, Z, by simpa only [sub_zero, zero_add, hW.zero sample] using hLin,
      by simpa only [sub_zero] using hU, hu⟩
  have hB₀ : IsYMFlowOn S (Icc m (0 + 2)) B := by simpa only [zero_add] using hB
  have hqp₀ : IsCovHeatKernelCurv S S.bracket (0 + 2 - m) (fun r => B (m + r)) qp := by
    simpa only [zero_add] using hqp
  have hKp₀ : ∀ t ∈ Ioc m (0 + 2), ∀ x y, Tendsto (fun r => qp r y (t - m) x)
      (𝓝[>] 0) (𝓝 (Kp t x y)) := by simpa only [zero_add] using hKp
  have hValue := roughJump_glued_value_window_internal S hW (s := 0) (T := m) (b := m)
    hκ hκ₁ hm' hm' le_rfl hm hPrep' hB₀ hqp₀ hKp₀ hχ hρ U u hSource
  have hCut : ∀ x, Tendsto (fun w : ℝ × ℝ => eLpNorm (fun sample =>
      noisePathIntegral (Wc sample) (fun s y => Q s y (m + m) x) w.1 w.2 - u sample m x) 2 P)
      (𝓝[>] 0 ×ˢ 𝓝[<] m) (𝓝 0) := hValue
  have hSmooth : ∀ᵐ sample ∂P, ContDiff ℝ 2 (u sample m ∘ torusProj) := by
    filter_upwards [hSel] with sample h
    exact (contDiff_torusLift_slice h.2.1.1.1 (show m ∈ Ioc 0 m from ⟨hm, le_rfl⟩)).of_le (by simp)
  obtain ⟨_, hInt, _⟩ := hI.exists_integral_curvatureSup_le hκ₁
  have hBm : IsYMFlowOn S (Ioc 0 m) d.B := hI.1.2.1.mono (Ioc_subset_Ioc_right hmT)
  have hIntm := hInt.mono_set (show uIcc (0 : ℝ) m ⊆ uIcc 0 T by
    rw [uIcc_of_le hm.le, uIcc_of_le hT.1.le]
    exact Icc_subset_Icc_right hmT)
  have hq : IsCovHeatKernelCurv S S.bracket (m - 0) (fun r => d.B (0 + r)) d.q := by
    simpa only [sub_zero, zero_add] using
      IsCovHeatKernelCurv.mono_horizon S S.bracket hmT hKernels.1
  have hQ : ∀ s ∈ Ioo (0 : ℝ) m, ∀ y, ∀ t ∈ Ioc m (0 + 2), ∀ x,
      Q s y t x = ∫ w, (Kp t x w).comp (d.q (s - 0) y (m - 0) w) := by
    intros
    simp only [sub_zero]
    rfl
  obtain ⟨K, G, hK, hG, hLim, hEq⟩ := roughJump_glued_curlDiv_window_internal S hW.noiseConn
    (s := 0) (T := m) (b := m) le_rfl hm hm'.2 hm' hBm hB₀ hIntm hq hqp₀ hKp₀ hQ hSmooth hCut
  refine ⟨?_, K, G, ?_, hG, hLim, ?_⟩
  · intro x
    have h := hCut x
    rw [hAdd] at h
    refine h.congr fun _ => eLpNorm_congr_ae ?_
    filter_upwards [hSel] with sample hsample
    rw [hsample.2.2]
  · simpa only [hAdd, hEnd] using hK
  · filter_upwards [hEq, hSel] with sample hEq hsample
    exact hEq.mono fun _ hx => by simpa only [hAdd, hEnd, hsample.2.2] using hx.1

end Midpoint

section Quadratic

open scoped ContDiff InnerProductSpace
open Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

private theorem curvNorm_congr (S : YMHSetting n 𝔤 V) {a b : ℝ}
    {A B : ℝ → Torus2 → Conn} (h : EqOn A B (Icc a b)) :
    curvNorm S A (fun s => curvature S (A s)) a b 1 =
      curvNorm S B (fun s => curvature S (B s)) a b 1 := by
  have hSup (s : ℝ) (hs : s ∈ Icc a b) (w : List (Fin 2)) (e : ℝ) :
      weightedTwoFormSup S A (fun s => curvature S (A s)) w e a s =
      weightedTwoFormSup S B (fun s => curvature S (B s)) w e a s := by
    have hWord (x : Torus2) : twoFormDerivativeWord S A (fun s => curvature S (A s)) w s x =
        twoFormDerivativeWord S B (fun s => curvature S (B s)) w s x := by
      funext i j
      change covariantDerivativeWord S.bracket (A s) (fun y => curvature S (A s) y i j) w x =
        covariantDerivativeWord S.bracket (B s) (fun y => curvature S (B s) y i j) w x
      rw [h hs]
    simp only [weightedTwoFormSup, hWord]
  unfold curvNorm
  refine Finset.sum_congr rfl fun j _ => congrArg List.sum (List.map_congr_left fun w _ => ?_)
  refine congrArg₂ (· + ·) (congrArg (fun x : ℝ≥0∞ => x ^ (1 / 2 : ℝ)) ?_) ?_
  · exact setLIntegral_congr_fun measurableSet_Icc fun s hs => by rw [hSup s hs]
  · exact setLIntegral_congr_fun measurableSet_Icc fun s hs => hSup s hs w _

/-- Internal (#98; TeX L15272–15293). The curvature–bracket term and the original
rough-background curl square have centered fixed-window moments. The same window gives
the Gaussian moment of a deterministic spatial test against the transfer. -/
theorem secondFluctuation_fixedWindowMoments (S : YMHSetting n 𝔤 V) :
    ∃ D > (0 : ℝ), ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise},
      IsCylindricalWiener 𝓕 P W → ∀ {ϰ T C₀ a γ₀ p M : ℝ},
      0 < kappaOf ϰ → kappaOf ϰ < 1 → T ∈ Ioc 0 (1 / 128) →
      8 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ → 2 ≤ p → 0 ≤ M →
      ∀ {z : Split 𝔤 V} {d : Prepared S}, IsPrepared S ϰ T.toNNReal z d →
      PreparedSlabBounds S C₀ ϰ a γ₀ T z d → ∀ {χ ρ : ℝ → ℝ},
      χ ∈ dyadicCutoffClass → ρ ∈ mollifierClass →
      ∀ {F : Torus2 → 𝔤}, Continuous F → (∀ y, ‖F y‖ ≤ M) →
      ∀ v : Ω → C(Torus2, Conn), Measurable[mΩ, borel C(Torus2, Conn)] v →
      (∀ᵐ x ∂P, ∃ U Z U₁, ModWindowData S ϰ T (T / 2) χ ρ d (W x) U Z U₁ (v x)) →
      let J x := ∫ y, inner ℝ (F y) (S.bracket (v x y 0) (v x y 1))
      let Q x := ∫ y, ‖covariantCurl S (d.B T) (v x) y‖ ^ 2
      Integrable J P ∧ Integrable Q P ∧
      eLpNorm (fun x => J x - ∫ y, J y ∂P) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (D * p * M * T ^ (1 / 2 - deltaLossOf ϰ)) ∧
      eLpNorm (fun x => Q x - ∫ y, Q y ∂P) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (D * p * T ^ (-1 / 2 - 2 * deltaLossOf ϰ)) ∧
      ∀ {ψ : Torus2 → Conn}, MemLp ψ 2 volume →
        let X x := ∫ y, inner ℝ (ψ y) (v x y)
        MemLp X (ENNReal.ofReal p) P ∧ eLpNorm X (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (Real.sqrt (p + 2) * T ^ (1 / 2 - deltaLossOf ϰ) *
            Real.sqrt (∫ y, ‖ψ y‖ ^ 2)) := by
  obtain ⟨cJ, hcJ, hBracket⟩ := exists_eLpNorm_wick_integral_inner_bracket_jumpField_le
    (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨cQ, hcQ, hCurl⟩ := exists_eLpNorm_wick_integral_sq_norm_curlDiv_jumpField_le
    (n := n) (𝔤 := 𝔤) (V := V)
  let β := ‖S.bracket.toContinuousBilinearMap‖
  let A := max 1 (2 * β) ^ 2
  let D := 1 + cJ * β + 2 * cQ * A
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hβ : 0 ≤ β := norm_nonneg S.bracket.toContinuousBilinearMap
  have hDJ : cJ * β ≤ D := by dsimp only [D]; linarith [mul_nonneg hcQ.le hA]
  have hDQ : 2 * cQ * A ≤ D := by dsimp only [D]; linarith [mul_nonneg hcJ.le hβ]
  refine ⟨D, by dsimp only [D]; positivity, ?_⟩
  intro Ω mΩ P hP 𝓕 W hW ϰ T C₀ a γ₀ p M hκ hκ₁ hT hC₀ hp hM z d hPrep hSlab χ ρ hχ hρ
    F hF hFM v hv hWin J Q
  borelize 𝔤 Conn C(Torus2, Conn)
  let m := T / 2
  have hTpos : 0 < T := hT.1
  have hm := half_pos hT.1
  have hmT := half_lt_self hT.1
  have hT₂ : T ≤ 0 + 2 := by linarith [hT.2]
  have hI : IsInitialClassFlow S (kappaOf ϰ) T d.A₀ d.B := by
    obtain ⟨_, _, _, _, _, _, _, _, h, _⟩ := hPrep
    simpa only [Real.coe_toNNReal _ hT.1.le] using h
  have hFlow := hI.1.2.1
  have hFlow' := hFlow.mono (show Icc m T ⊆ Ioc 0 T from fun _ hx => ⟨hm.trans_le hx.1, hx.2⟩)
  obtain ⟨B₀, hB₀⟩ := (existsUnique_isSmoothYMFlowFrom S
    (contDiff_torusLift_slice hFlow.1 (show m ∈ Ioc 0 T from ⟨hm, hmT.le⟩))).1
  let B r := B₀ (-m + r)
  have hB : IsYMFlowOn S (Ici m) B := (hB₀.1.comp_const_add (-m)).mono fun r hr =>
    show -m + r ∈ Ici (0 : ℝ) from by rw [mem_Ici, neg_add_eq_sub]; exact sub_nonneg.mpr hr
  have hAgree : EqOn B d.B (Icc m T) := isYMFlowOn_Icc_unique S
    (hB.mono Icc_subset_Ici_self) hFlow' (by simpa only [B, neg_add_cancel] using hB₀.2)
  have hB₂ := hB.mono (show Icc m (0 + 2) ⊆ Ici m from Icc_subset_Ici_self)
  obtain ⟨qp, hqp, Kp, hKp⟩ := exists_jumpKernel_data S (hmT.trans_le hT₂) hB₂
  obtain ⟨hVal, K, U, hK, hU, hULim, hUEq⟩ := secondFluctuation_midpointWindow S hW hκ hκ₁ hT
    hPrep hχ hρ v hWin (by simpa only [zero_add] using hB₂)
    (by exact hAgree) (by simpa only [zero_add] using hqp) (by simpa only [zero_add] using hKp)
  let L s y t x := ∫ w, (Kp t x w).comp (d.q s y m w)
  have hL : ∀ s ∈ Ioo (0 : ℝ) m, ∀ y, ∀ t ∈ Ioc m (0 + 2), ∀ x,
      L s y t x = ∫ w, (Kp t x w).comp (d.q (s - 0) y (m - 0) w) := by
    intros
    simp only [L, sub_zero]
  have hBm : IsYMFlowOn S (Ioc 0 m) d.B := hFlow.mono (Ioc_subset_Ioc_right hmT.le)
  have hq : IsCovHeatKernelCurv S S.bracket (m - 0) (fun t => d.B (0 + t)) d.q := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hPrep
    rw [Real.coe_toNNReal _ hT.1.le] at h
    simpa only [sub_zero, zero_add] using IsCovHeatKernelCurv.mono_horizon S S.bracket hmT.le h
  obtain ⟨_, hInt, _⟩ := hI.exists_integral_curvatureSup_le hκ₁
  have hIntm := hInt.mono_set (show uIcc (0 : ℝ) m ⊆ uIcc 0 T by
    rw [uIcc_of_le hm.le, uIcc_of_le hT.1.le]
    exact Icc_subset_Icc_right hmT.le)
  let V₁ (x : Torus2 × Ω) := v x.2 x.1
  have hV₁ : StronglyMeasurable V₁ := (continuous_eval.measurable.comp
    ((hv.comp measurable_snd).prodMk measurable_fst)).stronglyMeasurable
  have hBT := hAgree ⟨hmT.le, le_rfl⟩
  obtain ⟨hJ, _, hJBound⟩ := hBracket S hW.noiseConn le_rfl hm hBm hIntm hB₂ hq hqp hKp hL
    hmT hT₂ hF.aestronglyMeasurable hFM hV₁.aestronglyMeasurable hVal hp
  obtain ⟨hQ, _, hQBound⟩ := hCurl S 0 hW.noiseConn le_rfl hm hBm hIntm hB₂ hq hqp hKp hL
    hmT hT₂ (by simpa only [hBT] using hK) hU.aestronglyMeasurable hULim hp
  have hQEq : (fun x => ∫ y, ‖U (y, x) 0‖ ^ 2) =ᵐ[P] Q := by
    filter_upwards [hUEq] with x hx
    exact integral_congr_ae (hx.mono fun _ h => congrArg (fun u : 𝔤 => ‖u‖ ^ 2) h)
  have hQBound' := hQBound
  rw [integral_congr_ae hQEq, eLpNorm_congr_ae (hQEq.mono fun _ h =>
    congrArg (· - ∫ x, Q x ∂P) h)] at hQBound'
  let α := deltaLossOf ϰ
  let ν r := ⨆ y : Torus2, ‖curvature S (d.B r) y 0 1‖
  have hSum : (∫ r in (0 : ℝ)..m, ν r) + (∫ r in m..T, ⨆ y : Torus2,
      ‖curvature S (B r) y 0 1‖) = ∫ r in (0 : ℝ)..T, ν r := by
    have hTerm : (∫ r in m..T, ⨆ y : Torus2, ‖curvature S (B r) y 0 1‖) = ∫ r in m..T, ν r := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hmT.le]
      intro r hr
      simp only [ν, hAgree hr]
    have hIntTail := hInt.mono_set (show uIcc m T ⊆ uIcc 0 T by
      rw [uIcc_of_le hmT.le, uIcc_of_le hT.1.le]
      exact Icc_subset_Icc_left hm.le)
    rw [hTerm, intervalIntegral.integral_add_adjacent_intervals hIntm hIntTail]
  have hLoss := (AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ T d.B).trans hSlab.2.1
  have hExp (c : ℝ) (hc : 0 ≤ c) (hc₀ : c ≤ C₀) :
      Real.exp (c * (∫ r in (0 : ℝ)..T, ν r)) ≤ T ^ (-α) :=
    (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hT.1.le _)).mp
      ((ofReal_exp_curvature01_le_gronwallFactor S d.B hc hT.1.le).trans
        ((gronwallFactor_mono_const hc₀ _ _ _).trans
          ((gronwallFactor_le_gronwallPertLoss S C₀ T d.B 10).trans hLoss)))
  have hC₀' : 0 ≤ C₀ := le_trans (by positivity [hβ]) hC₀
  have hCurvN : (1 + curvNorm S B (fun r => curvature S (B r)) m T 1) ^ 2 ≤
      ENNReal.ofReal (T ^ (-α)) := by
    rw [curvNorm_congr S hAgree]
    have hCurv := (curvNorm_mono_interval S d.B (fun r => curvature S (d.B r)) hm.le le_rfl
      (k := 1)).trans (curvNorm_mono_k S d.B (fun r => curvature S (d.B r)) 0 T (by decide : 1 ≤ 2))
    refine le_trans (pow_le_pow_left' (add_le_add le_rfl hCurv) 2) ?_
    exact (pow_le_pow_right₀ le_self_add (by decide : 2 ≤ 10)).trans
      ((le_mul_of_one_le_left' (one_le_gronwallFactor hC₀' _ _ _)).trans hLoss)
  have hGradient : ENNReal.ofReal ((1 + weightedCurvatureGradient01L1 S S.bracket B m T) ^ 2) ≤
      ENNReal.ofReal A * ENNReal.ofReal (T ^ (-α)) :=
    (ofReal_one_add_weightedCurvatureGradient01L1_sq_le_curvNorm S hmT.le
      (hB₂.1.mono (prod_mono_left (Icc_subset_Icc_right hT₂)) |>.of_le (by simp))).trans
      (mul_le_mul_right hCurvN _)
  have hGradient' : (1 + weightedCurvatureGradient01L1 S S.bracket B m T) ^ 2 ≤ A * T ^ (-α) := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA (Real.rpow_nonneg hT.1.le _))).mp
    rwa [ENNReal.ofReal_mul hA]
  have hRoot : Real.sqrt m ≤ T ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hmT.le
  refine ⟨hJ, hQ.congr hQEq, hJBound.trans ?_, hQBound'.trans ?_, ?_⟩
  · rw [sub_zero, hSum]
    apply ENNReal.ofReal_le_ofReal
    have hExp' := hExp (4 * β) (by positivity) (by dsimp [β] at *; linarith)
    calc
      _ ≤ (cJ * β) * p * M * (T ^ (-α) * T ^ (1 / 2 : ℝ)) := by
        rw [show cJ * p * β * M * Real.exp (4 * β * (∫ r in (0 : ℝ)..T, ν r)) * m.sqrt =
          cJ * β * p * M * (Real.exp (4 * β * (∫ r in (0 : ℝ)..T, ν r)) * m.sqrt) by ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hExp' hRoot (Real.sqrt_nonneg _)
          (Real.rpow_nonneg hT.1.le _)) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add hT.1, show -α + (1 / 2 : ℝ) = 1 / 2 - α by ring]
        gcongr
  · rw [sub_zero, hSum]
    apply ENNReal.ofReal_le_ofReal
    have hExp' := hExp (8 * β) (by positivity) hC₀
    have hLag : T - m = m := by dsimp only [m]; ring
    rw [hLag]
    calc
      _ ≤ cQ * p * T ^ (-α) * (A * T ^ (-α)) * T ^ (1 / 2 : ℝ) / m := by
        gcongr
      _ = (2 * cQ * A) * p * T ^ (-1 / 2 - 2 * α) := by
        have hP : T ^ (-1 / 2 - 2 * α) = T ^ (-α) * T ^ (-α) * T ^ (1 / 2 : ℝ) * T⁻¹ := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hT.1, ← Real.rpow_add hT.1,
            ← Real.rpow_add hT.1]
          congr 1
          ring
        rw [hP, show m = T / 2 from rfl, div_div_eq_mul_div, div_eq_mul_inv]
        ring
      _ ≤ _ := by gcongr
  · intro ψ hψ X
    let E := Real.exp (2 * β * (∫ r in (0 : ℝ)..T, ν r))
    obtain ⟨Dheat, hDheat, hHeat⟩ := exists_torusHeatKernel_le_div_of_le_one
    have hUniform (x : Torus2) (r : ℝ) (hr : r ∈ Ioo 0 m) (y : Torus2) :
        ‖L r y T x‖ ≤ E * (Dheat / m) := by
      have hBase := norm_jumpKernel_le_of_Ioc S hBm hB₂ hq hqp hKp hL hr ⟨hmT, hT₂⟩ y x
      have hTail : (∫ s in r..m, ν s) ≤ ∫ s in (0 : ℝ)..m, ν s :=
        intervalIntegral.integral_mono_interval hr.1.le hr.2.le le_rfl
          (ae_of_all _ fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) hIntm
      have hLag : 0 < T - r := sub_pos.mpr (hr.2.trans hmT)
      have hMlag : m ≤ T - r := by dsimp only [m] at hr ⊢; linarith [hr.2]
      have hFlat := (hHeat hLag (by linarith [hT.2, hr.1]) (x - y)).trans
        (div_le_div_of_nonneg_left (by positivity) hm hMlag)
      refine hBase.trans (mul_le_mul ?_ hFlat (torusHeatKernel_pos hLag _).le (by positivity))
      apply Real.exp_le_exp.mpr
      rw [← hSum]
      exact mul_le_mul_of_nonneg_left (add_le_add hTail le_rfl) (by positivity)
    let e := stdOrthonormalBasis ℝ Conn
    have hMoment := hW.noiseConn.eLpNorm_integral_inner_windowField_le le_rfl hm
      (contDiffOn_jumpKernel_source S hB₂ hq hqp hKp hL ⟨hmT, hT₂⟩) hUniform
      (fun _ hs _ => (continuous_jumpKernel_field S hB₂ hq hqp hKp hL hs ⟨hmT, hT₂⟩).1.comp
        (continuous_const.prodMk continuous_id)) hV₁.aestronglyMeasurable hVal hψ e hp
    have hVar := (setIntegral_sum_sq_integral_inner_jumpKernel_le S hBm hIntm hB₂ hq hqp hKp hL
      hm hmT hT₂ hψ e).2
    rw [hSum, sub_zero, show Real.exp (4 * β * (∫ r in (0 : ℝ)..T, ν r)) = E ^ 2 by
      rw [pow_two, ← Real.exp_add]; congr 1; ring] at hVar
    have hSq := Real.sqrt_le_sqrt hVar
    rw [mul_assoc, Real.sqrt_mul (sq_nonneg E), Real.sqrt_sq (show 0 ≤ E from Real.exp_nonneg _),
      Real.sqrt_mul hm.le] at hSq
    have hE := hExp (2 * β) (by positivity) (by dsimp [β] at *; linarith)
    refine ⟨hMoment.1, hMoment.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    refine (mul_le_mul_of_nonneg_left hSq (Real.sqrt_nonneg _)).trans ?_
    rw [show 1 / 2 - α = -α + (1 / 2 : ℝ) by ring, Real.rpow_add hT.1]
    rw [mul_assoc, ← mul_assoc E]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul hE hRoot (Real.sqrt_nonneg _) (Real.rpow_nonneg hT.1.le _)) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)

end Quadratic

section Carrier

open scoped ContDiff
open Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem center_lp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} {p : ℝ} (hp : 1 ≤ p) (hf : AEStronglyMeasurable f P) {D : ℝ≥0∞}
    (hD : D ≠ ⊤) (hBound : eLpNorm f (ENNReal.ofReal p) P ≤ D) :
    Integrable f P ∧ eLpNorm (fun x => f x - ∫ y, f y ∂P) (ENNReal.ofReal p) P ≤ D + D := by
  have hp' : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have h₁ : eLpNorm f 1 P ≤ D := (eLpNorm_le_eLpNorm_of_exponent_le hp').trans hBound
  have hMem : MemLp f 1 P := h₁.trans_lt (lt_top_iff_ne_top.2 hD)
  have hMean : ‖∫ y, f y ∂P‖ₑ ≤ D := (enorm_integral_le_lintegral_enorm _).trans
    ((eLpNorm_one_eq_lintegral_enorm hf).symm.le.trans h₁)
  refine ⟨memLp_one_iff_integrable.mp hMem, (eLpNorm_sub_le
    (f := f) (g := fun _ => ∫ y, f y ∂P) hp').trans ?_⟩
  rw [eLpNorm_const _ ((zero_lt_one.trans_le hp').ne') (IsProbabilityMeasure.ne_zero P),
    measure_univ, ENNReal.one_rpow, mul_one]
  exact add_le_add hBound hMean

/-- Internal (#98; TeX L15279–15283). On the corrected carrier, integration by parts
and centering turn the covariant-curvature-derivative test into the linear row moment. -/
theorem secondFluctuation_linearRow (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Torus2 → OneFormVal 𝔤} (hA : ContDiff ℝ 2 (A ∘ torusProj))
    {v : Ω → Torus2 → OneFormVal 𝔤} (hv : ∀ᵐ x ∂P, ContDiff ℝ 1 (v x ∘ torusProj))
    {p M : ℝ} (hp : 1 ≤ p) (hM : 0 ≤ M) :
    let X x := ∫ y, inner ℝ (covDivCurvature S A y) (v x y)
    let Y x := 2 * ∫ y, inner ℝ (curvature S A y 0 1) (covariantCurl S A (v x) y)
    MemLp X (ENNReal.ofReal p) P → eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal M →
    Integrable Y P ∧ eLpNorm (fun x => Y x - ∫ y, Y y ∂P) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (4 * M) := by
  intro X Y hLp hBound
  have hEq : Y =ᵐ[P] fun x => 2 * X x := by
    filter_upwards [hv] with x hV
    let F y := curvature S A y 0 1
    have hCodiff (y : Torus2) :
        (WithLp.toLp 2 fun j : Fin 2 =>
          if j = 0 then covD S.bracket A 1 F y else -covD S.bracket A 0 F y : OneFormVal 𝔤) =
          covDivCurvature S A y := by
      ext j
      fin_cases j
      · simp [F, covDivCurvature_apply_zero]
      · simp [F, covDivCurvature_apply_one]
    have h := integral_inner_covariantCurl_eq_codiff S.bracket S.inner_bracket_left A (v x) F
      (hA.of_le (by simp)) hV (contDiff_curvature S hA 0 1)
    simp_rw [hCodiff] at h
    change (∫ y, inner ℝ (covariantCurl S A (v x) y) (F y)) =
      ∫ y, inner ℝ (v x y) (covDivCurvature S A y) at h
    dsimp only [X, Y, F]
    congr 1
    simpa only [real_inner_comm] using h
  have hY : eLpNorm Y (ENNReal.ofReal p) P ≤ ENNReal.ofReal (2 * M) := by
    rw [eLpNorm_congr_ae hEq]
    change eLpNorm ((2 : ℝ) • X) (ENNReal.ofReal p) P ≤ _
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by norm_num),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_right hBound _
  have hYm := (hLp.aestronglyMeasurable.const_mul 2).congr hEq.symm
  obtain ⟨hi, h⟩ := center_lp hp hYm ENNReal.ofReal_ne_top hY
  refine ⟨hi, h.trans_eq ?_⟩
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← two_mul]
  congr 1
  ring

/-- Internal (#98; TeX L15285–15293). The mixed and quadratic force-correction
terms in the curl square are controlled by the square of a common jet majorant. -/
theorem secondFluctuation_curlCorrection (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B C : Torus2 → OneFormVal 𝔤} (hB : ContDiff ℝ 1 (B ∘ torusProj))
    (hC : ContDiff ℝ 1 (C ∘ torusProj)) {v : Ω → Torus2 → OneFormVal 𝔤}
    (hv : ∀ᵐ x ∂P, ContDiff ℝ 1 (v x ∘ torusProj))
    {z : Ω → ℝ} {M J Q p L : ℝ} (hM : 0 ≤ M) (hJ : 0 ≤ J) (hQ : 0 ≤ Q) (hp : 1 ≤ p)
    (hL : 0 ≤ L)
    (hCSize : ∀ y, ‖C y‖ ≤ M)
    (hJet : ∀ᵐ x ∂P, 0 ≤ z x ∧ ∀ y, ‖covariantCurl S B (v x) y‖ ≤ J * z x ∧ ‖v x y‖ ≤ Q * z x)
    (hNorm : eLpNorm (fun x => z x ^ 2) (ENNReal.ofReal p) P ≤ ENNReal.ofReal L) :
    let R x := (∫ y, ‖covariantCurl S (B + C) (v x) y‖ ^ 2) - ∫ y, ‖covariantCurl S B (v x) y‖ ^ 2
    let K := 2 * ‖S.bracket.toContinuousBilinearMap‖ * M * Q
    AEStronglyMeasurable R P → Integrable R P ∧
      eLpNorm (fun x => R x - ∫ y, R y ∂P) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (2 * (2 * J * K + K ^ 2) * (volume : Measure Torus2).real univ * L) := by
  intro R K hR
  let β := ‖S.bracket.toContinuousBilinearMap‖
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let D := (2 * J * K + K ^ 2) * (volume : Measure Torus2).real univ
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hDom : ∀ᵐ x ∂P, ‖R x‖ ≤ D * z x ^ 2 := by
    filter_upwards [hv, hJet] with x hV ⟨hz, hJet⟩
    have hcont (A : Torus2 → OneFormVal 𝔤) (hA : ContDiff ℝ 1 (A ∘ torusProj)) :
        Continuous (covariantCurl S A (v x)) := by
      let proj (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
      exact (continuous_covD_bracket S hA ((proj 1).contDiff.comp hV) 0).sub
        (continuous_covD_bracket S hA ((proj 0).contDiff.comp hV) 1)
    have hi {A : Torus2 → OneFormVal 𝔤} (hA : ContDiff ℝ 1 (A ∘ torusProj)) :
        Integrable (fun y => ‖covariantCurl S A (v x) y‖ ^ 2) volume :=
      ((hcont A hA).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    let f y := ‖covariantCurl S (B + C) (v x) y‖ ^ 2 - ‖covariantCurl S B (v x) y‖ ^ 2
    have hBC : ContDiff ℝ 1 ((B + C) ∘ torusProj) := hB.add hC
    have hf : Integrable f volume := (hi hBC).sub (hi hB)
    have hEq : R x = ∫ y, f y := (integral_sub (hi hBC) (hi hB)).symm
    have hPt (y : Torus2) : ‖f y‖ ≤ (2 * J * K + K ^ 2) * z x ^ 2 := by
      let j := covariantCurl S B (v x) y
      let w := S.bracket (C y 0) (v x y 1) - S.bracket (C y 1) (v x y 0)
      have hCurl : covariantCurl S (B + C) (v x) y = j + w := by
        have h := covariantCurl_sub_covariantCurl_eq S B (B + C) (v x) y
        simp only [Pi.add_apply, PiLp.add_apply, add_sub_cancel_left] at h
        exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
      have hBracket (i j : Fin 2) : ‖S.bracket (C y i) (v x y j)‖ ≤ β * M * (Q * z x) :=
        (S.bracket.toContinuousBilinearMap.le_opNorm₂ _ _).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le _ i).trans (hCSize y))
            (norm_nonneg S.bracket.toContinuousBilinearMap))
          ((PiLp.norm_apply_le _ j).trans (hJet y).2) (norm_nonneg _) (by positivity))
      have hW : ‖w‖ ≤ K * z x := (norm_sub_le _ _).trans
        ((add_le_add (hBracket 0 1) (hBracket 1 0)).trans_eq (by dsimp only [K, β]; ring))
      change ‖‖covariantCurl S (B + C) (v x) y‖ ^ 2 - ‖j‖ ^ 2‖ ≤ _
      rw [hCurl, Real.norm_eq_abs, show ‖j + w‖ ^ 2 - ‖j‖ ^ 2 =
        (‖j + w‖ - ‖j‖) * (‖j + w‖ + ‖j‖) by ring, abs_mul,
        abs_of_nonneg (show 0 ≤ ‖j + w‖ + ‖j‖ from by positivity)]
      have hAbs : |‖j + w‖ - ‖j‖| ≤ ‖w‖ := by
        simpa only [add_sub_cancel_left] using abs_norm_sub_norm_le (j + w) j
      calc
        _ ≤ ‖w‖ * (‖j‖ + ‖w‖ + ‖j‖) := by
          exact mul_le_mul hAbs (add_le_add (norm_add_le _ _) le_rfl)
            (by positivity) (norm_nonneg _)
        _ ≤ (K * z x) * (J * z x + K * z x + J * z x) := by
          exact mul_le_mul hW (add_le_add (add_le_add (hJet y).1 hW) (hJet y).1) (by positivity)
            (by positivity)
        _ = _ := by ring
    rw [hEq]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono hf.norm (integrable_const _) hPt).trans_eq ?_
    rw [integral_const, smul_eq_mul]
    dsimp only [D]
    ring
  have hn := (eLpNorm_mono_ae_real hR hDom).trans_eq (show
      eLpNorm (fun x => D * z x ^ 2) (ENNReal.ofReal p) P =
        ENNReal.ofReal D * eLpNorm (fun x => z x ^ 2) (ENNReal.ofReal p) P by
    change eLpNorm (D • fun x => z x ^ 2) (ENNReal.ofReal p) P = _
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hD])
  have hb := hn.trans ((mul_le_mul_right hNorm _).trans_eq (ENNReal.ofReal_mul hD).symm)
  obtain ⟨hInt, h⟩ := center_lp hp hR ENNReal.ofReal_ne_top hb
  have hDL : 0 ≤ D * L := mul_nonneg hD hL
  refine ⟨hInt, h.trans_eq ?_⟩
  rw [← ENNReal.ofReal_add hDL hDL]
  congr 1
  dsimp only [D]
  ring

/-- Internal (#98; TeX L14832–14849, L15279–15293). The unsigned derivative estimate
and the zeroth-order force jet hold for the deterministic correction selected in the
ordinary preparation. Both estimates use the same prepared rough witness. -/
theorem secondFluctuation_preparedCarrier (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
      ∀ {γ₀ γ₁ a Krough : ℝ}, IterationParameterBounds γ₀ γ₁ a ϰ → 0 < Krough →
      ∃ e ∈ Ioc (0 : ℝ) (1 / 128), ∃ K₁ > (0 : ℝ), ∃ K₂ > (0 : ℝ),
      ∀ {T : ℝ} {z : Split 𝔤 V} {d : Prepared S}, T ∈ Ioc 0 e →
      IsPrepared S ϰ T.toNNReal z d → PreparedSlabBounds S C₀ ϰ a γ₀ T z d →
      HasIterationWitness S C₀ ϰ a Krough T z d →
      (∀ y, ‖d.C T y‖ ≤ K₁ * T ^ (-(1 / 2) + (γ₀ - 2) / 50 - 2 * a - 2 / rOf ϰ)) ∧
      ∃ h : ℝ → Torus2 → V,
        deterministicIterationCurvatureDerivativeBound S (rOf ϰ) γ₀ γ₁ a K₂ T T d.Bplus
          (d.B + d.C) (fun y => S.ρ (d.g 0 y) (z.Hplus y)) h := by
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    exists_iterationSystemBounds_of_background_internal S] with C₀ hC₀ hSystem
  filter_upwards [hSystem, deterministicSystemSol_eqOn_of_continuityNorm_lt_top S]
    with ϰ hSystem hUnique
  intro γ₀ γ₁ a Krough hParams hR
  obtain ⟨KB, hKB, hBackground⟩ :=
    exists_iterationBackgroundBounds_of_admissible_witness_internal S hC₀ hParams hR
  obtain ⟨e, he, K₁, hK₁, hSystem⟩ := hSystem hParams hKB
  obtain ⟨K₂, hK₂, hDerivative⟩ :=
    iterationCurvatureDerivativeBound_of_path_internal S hC₀ hParams hR hK₁
  refine ⟨e, he, K₁, hK₁, K₂, hK₂, ?_⟩
  intro T z d hT hPrep hSlab hWitness
  have hSmall : T ∈ Ioc (0 : ℝ) (1 / 128) := ⟨hT.1, hT.2.trans he.2⟩
  obtain ⟨U, L, hW, hHeat⟩ := hWitness
  obtain ⟨_, _, hSplit, _, hLoss, hJet, hReg, hRough, _⟩ := hSlab
  unfold IsPrepared at hPrep
  rw [Real.coe_toNNReal _ hT.1.le] at hPrep
  obtain ⟨_, _, _, _, hFlow, _, _, _, _, _, _, _, hSol, hCfin, hHfin, _⟩ := hPrep
  have hFlow₀ : IsSmoothYMFlowFrom S (d.Bplus 0) d.Bplus := ⟨hFlow.1, rfl⟩
  have hL : IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) T d.Bplus z.Aminus L := by
    obtain ⟨_, _, _, _, _, _, _, _, hL, _⟩ := hW
    exact hL
  have hDatum := IsPropagationFrom.mem_negHolderSpace_of_nonneg_horizon hL hT.1.le
  have hBg := hBackground hSmall hFlow₀ hDatum hLoss hJet ⟨hW, hHeat⟩
  obtain ⟨C, H, h, Rlin, Plin, hPath⟩ := hSystem hT hLoss hBg hSplit hReg hRough
  have hBound := hDerivative hSmall hFlow₀ hDatum hLoss hJet ⟨hW, hHeat⟩ hSplit hPath T
    ⟨hT.1, le_rfl⟩
  obtain ⟨A₀, hA₀⟩ := hBg.background
  obtain ⟨hSystemNew, _, _, hCnew, hHnew, _, _, _, _, _, hJets⟩ := hPath
  have hEq := (hUnique hT.1 (hSmall.2.trans (by norm_num)) hA₀ hSystemNew hSol hCnew hCfin
    hHnew hHfin T ⟨hT.1, le_rfl⟩).1
  refine ⟨fun y => ?_, h, ?_⟩
  · have hValue := (hJets T ⟨hT.1, le_rfl⟩).2.2.1 [] (by decide) y
    simpa only [covariantDerivativeWord, hEq, List.length_nil, Nat.cast_zero, zero_div, sub_zero]
      using hValue
  · unfold deterministicIterationCurvatureDerivativeBound at hBound ⊢
    simpa only [Pi.add_apply, hEq] using hBound

end Carrier

end YangMillsGlobal.Modified
