/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.ModifiedContracts
public import YangMillsGlobal.Frozen.InvNorm.CovDTwoForm

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import YangMillsGlobal.Frozen.Section10.CenteredCurlSquareFluctuations
import YangMillsGlobal.Frozen.Section10.CrossTermExpansion
import YangMillsGlobal.Frozen.Section10.DecayMechanismFluctuations
import YangMillsGlobal.Frozen.Section10.PhiCrossTermEstimate
import YangMillsGlobal.Global.ModifiedFirstMeanTwo
import YangMillsGlobal.Global.ModifiedForecastMomentsFour
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Global.OrdinaryForecastMajorantFour
import YangMillsGlobal.InvNorm.GaugeInvNormMeasurability
import YangMillsGlobal.Noise.PartialHistory
import YangMillsGlobal.SmoothData.TimeScaleEstimates
import YangMillsGlobal.YMFlow.TorusCalculus
import YangMillsGlobal.YMFlow.CovariantIntegral
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.Probability.CondLExp
import YangMillsGlobal.Probability.CondLExpRpow

/-! # Centering the first group of the modified iteration -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace YangMillsGlobal.Modified

private theorem firstFluctuation_excess_power {x b : ℝ} (hb : 0 < b)
    {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    ENNReal.ofReal (x - b) ^ (p : ℝ) ≤ ENNReal.ofReal (b ^ ((p : ℝ) - q)) *
      ENNReal.ofReal |x| ^ (q : ℝ) := by
  by_cases hx : b < x
  · have hx₀ : 0 < x := hb.trans hx
    have hq : (p : ℝ) ≤ q := by exact_mod_cast hpq
    rw [abs_of_pos hx₀, ENNReal.ofReal_rpow_of_pos (sub_pos.mpr hx),
      ENNReal.ofReal_rpow_of_pos hx₀, ← ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      (x - b) ^ (p : ℝ) ≤ x ^ (p : ℝ) :=
        Real.rpow_le_rpow (sub_nonneg.mpr hx.le) (sub_le_self x hb.le) (by positivity)
      _ = x ^ ((p : ℝ) - q) * x ^ (q : ℝ) := by rw [← Real.rpow_add hx₀]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hb hx.le (sub_nonpos.mpr hq)) (Real.rpow_nonneg hx₀.le _)
  · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (le_of_not_gt hx)),
      ENNReal.zero_rpow_of_pos (by exact_mod_cast hp)]
    exact zero_le

private theorem firstFluctuation_condExcess {Ω : Type*}
    {m₀ H : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    (hH : H ≤ m₀) {T Z : Ω → ℝ} (hT : Measurable[H, borel ℝ] T)
    (hTpos : ∀ᵐ x ∂P, T x ∈ Ioc 0 1) (hZ : AEMeasurable[m₀] Z P)
    {κ C : ℝ} (hC : 0 ≤ C) {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (hq : (p : ℝ) * (1 - κ) ≤ q * κ)
    (hmom : condLExp H P (absMomentIntegrand q Z) ≤ᵐ[P] fun x =>
      ENNReal.ofReal (C * T x ^ ((q : ℝ) * (-1 + 2 * κ)))) :
    @condMoment Ω m₀ P H p (fun x => Z x - T x ^ (-1 + κ) / 2) ≤ᵐ[P]
      fun _ => ENNReal.ofReal ((2 : ℝ) ^ ((q : ℝ) - p) * C) := by
  let b (x : Ω) := T x ^ (-1 + κ) / 2
  let w (x : Ω) := ENNReal.ofReal (b x ^ ((p : ℝ) - q))
  have hb : Measurable[H, borel ℝ] b := (hT.pow_const _).div_const _
  have hw : Measurable[H] w := ENNReal.measurable_ofReal.comp (hb.pow_const _)
  have hZq : AEMeasurable[m₀] (absMomentIntegrand q Z) P :=
    (ENNReal.measurable_ofReal.comp_aemeasurable (continuous_abs.measurable.comp_aemeasurable
      hZ)).pow_const _
  have hσ : IsFiniteMeasure (P.trim hH) := isFiniteMeasure_trim hH
  have hle : @condMoment Ω m₀ P H p (fun x => Z x - b x) ≤ᵐ[P]
      condLExp H P (fun x => w x * absMomentIntegrand q Z x) :=
    condLExp_mono (hTpos.mono fun x hx =>
      firstFluctuation_excess_power (x := Z x) (b := b x)
        (div_pos (Real.rpow_pos_of_pos hx.1 _) (by norm_num)) hp hpq)
  filter_upwards [hle, condLExp_mul_of_measurable_left hH hw hZq, hmom, hTpos]
    with x hle hMul hMom hx
  refine (hle.trans_eq hMul).trans ((mul_le_mul_right hMom _).trans ?_)
  have ht : 0 < T x := hx.1
  have hbase : 0 ≤ T x ^ (-1 + κ) / 2 := by positivity
  dsimp only [w, b]
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hbase _)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.div_rpow (Real.rpow_nonneg ht.le _) (by norm_num),
    ← Real.rpow_mul ht.le, div_eq_mul_inv,
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have heq :
      T x ^ ((-1 + κ) * ((p : ℝ) - q)) * (2 : ℝ) ^ (-((p : ℝ) - q)) *
          (C * T x ^ ((q : ℝ) * (-1 + 2 * κ))) =
        ((2 : ℝ) ^ ((q : ℝ) - p) * C) *
          T x ^ ((-1 + κ) * ((p : ℝ) - q) + (q : ℝ) * (-1 + 2 * κ)) := by
    rw [Real.rpow_add ht, neg_sub]
    ring
  rw [heq]
  exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one ht.le hx.2 (by nlinarith))

private theorem firstFluctuation_choose_order (p : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ q : ℕ, 2 ≤ q ∧ p ≤ q ∧ (p : ℝ) * (1 - κ) ≤ q * κ := by
  obtain ⟨q, hq⟩ := exists_nat_ge ((p : ℝ) * (1 - κ) / κ)
  refine ⟨max (max 2 p) q, le_max_left _ _ |>.trans (le_max_left _ _),
    le_max_right _ _ |>.trans (le_max_left _ _), ?_⟩
  exact ((div_le_iff₀ hκ).1 hq).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right (max 2 p) q) hκ.le)

section Centering

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G H : MeasurableSpace Ω}

local notation "smean" => @signedMean Ω mΩ P H

omit [IsProbabilityMeasure P] in
private theorem measurable_absMoment {f : Ω → ℝ} (hf : AEMeasurable f P) (p : ℝ) :
    AEMeasurable (absMomentIntegrand p f) P :=
  (ENNReal.measurable_ofReal.comp_aemeasurable
    (continuous_abs.measurable.comp_aemeasurable hf)).pow_const _

private theorem condAbs_le_condMoment_root (hH : H ≤ mΩ) {f : Ω → ℝ}
    (hf : AEMeasurable f P) {p : ℝ} (hp : 1 ≤ p) :
    condLExp H P (absMomentIntegrand 1 f) ≤ᵐ[P]
      fun x => condLExp H P (absMomentIntegrand p f) x ^ p⁻¹ := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hσ : IsFiniteMeasure (P.trim hH) := isFiniteMeasure_trim hH
  have h := @condLExp_rpow_le Ω mΩ H P hH _ p⁻¹ (inv_pos.mpr hp₀)
    (inv_le_one_of_one_le₀ hp) _ (measurable_absMoment (mΩ := mΩ) (P := P) hf p)
  have he : absMomentIntegrand 1 f = (fun x => ENNReal.ofReal |f x|) := by
    ext x
    simp [absMomentIntegrand]
  rw [he]
  simpa only [absMomentIntegrand, ← ENNReal.rpow_mul, mul_inv_cancel₀ hp₀.ne',
    ENNReal.rpow_one] using h

private theorem signedMean_absMoment_le (hH : H ≤ mΩ) {f : Ω → ℝ}
    (hf : AEMeasurable f P) {p : ℝ} (hp : 1 ≤ p)
    (hfin : ∀ᵐ x ∂P, condLExp H P (absMomentIntegrand 1 f) x < ⊤) :
    absMomentIntegrand p (smean f) ≤ᵐ[P] condLExp H P (absMomentIntegrand p f) := by
  have hσ : IsFiniteMeasure (P.trim hH) := isFiniteMeasure_trim hH
  have hPos : condLExp H P (fun y => ENNReal.ofReal (f y)) ≤ᵐ[P]
      condLExp H P (absMomentIntegrand 1 f) :=
    condLExp_mono (ae_of_all _ fun y => by
      simpa [absMomentIntegrand] using ENNReal.ofReal_le_ofReal (le_abs_self (f y)))
  have hNeg : condLExp H P (fun y => ENNReal.ofReal (-f y)) ≤ᵐ[P]
      condLExp H P (absMomentIntegrand 1 f) :=
    condLExp_mono (ae_of_all _ fun y => by
      simpa [absMomentIntegrand] using
        (ENNReal.ofReal_le_ofReal (neg_le_abs (f y)) : ENNReal.ofReal (-f y) ≤ _))
  filter_upwards [hPos, hNeg, hfin,
    condAbs_le_condMoment_root (mΩ := mΩ) (P := P) (H := H) hH hf hp]
    with x hxpos hxneg hfin hroot
  have ha := ENNReal.toReal_mono hfin.ne hxpos
  have hb := ENNReal.toReal_mono hfin.ne hxneg
  have hAbs : |smean f x| ≤ (condLExp H P (absMomentIntegrand 1 f) x).toReal := by
    change |(condLExp H P (fun y => ENNReal.ofReal (f y)) x).toReal -
      (condLExp H P (fun y => ENNReal.ofReal (-f y)) x).toReal| ≤ _
    rw [abs_le]
    exact ⟨by linarith [ENNReal.toReal_nonneg (a := condLExp H P
      (fun y => ENNReal.ofReal (f y)) x)], by
      linarith [ENNReal.toReal_nonneg (a := condLExp H P (fun y => ENNReal.ofReal (-f y)) x)]⟩
  have h := (ENNReal.ofReal_le_ofReal hAbs).trans
    ((ENNReal.ofReal_toReal hfin.ne).le.trans hroot)
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  simpa only [absMomentIntegrand, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp₀.ne',
    ENNReal.rpow_one] using ENNReal.rpow_le_rpow h hp₀.le

private theorem signedMean_add_ae (hH : H ≤ mΩ) {f g : Ω → ℝ}
    (hf : AEMeasurable f P) (hg : AEMeasurable g P)
    (hfinf : ∀ᵐ x ∂P, condLExp H P (absMomentIntegrand 1 f) x < ⊤)
    (hfing : ∀ᵐ x ∂P, condLExp H P (absMomentIntegrand 1 g) x < ⊤) :
    smean (f + g) =ᵐ[P] fun x => smean f x + smean g x := by
  have hσ : IsFiniteMeasure (P.trim hH) := isFiniteMeasure_trim hH
  let U (g : Ω → ℝ) (x : Ω) := ENNReal.ofReal (g x)
  let E (g : Ω → ℝ) := condLExp H P (U g)
  have hm {u : Ω → ℝ} (hu : AEMeasurable u P) : AEMeasurable (U u) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable hu
  have hfinite {u : Ω → ℝ}
      (hu : ∀ᵐ x ∂P, condLExp H P (absMomentIntegrand 1 u) x < ⊤) :
      ∀ᵐ x ∂P, E u x < ⊤ ∧ E (-u) x < ⊤ := by
    have h₁ : E u ≤ᵐ[P] condLExp H P (absMomentIntegrand 1 u) :=
      condLExp_mono (ae_of_all _ fun x => by
        simpa [U, absMomentIntegrand] using ENNReal.ofReal_le_ofReal (le_abs_self (u x)))
    have h₂ : E (-u) ≤ᵐ[P] condLExp H P (absMomentIntegrand 1 u) :=
      condLExp_mono (ae_of_all _ fun x => by
        simpa [U, absMomentIntegrand] using
          (ENNReal.ofReal_le_ofReal (neg_le_abs (u x)) : ENNReal.ofReal (-u x) ≤ _))
    filter_upwards [h₁, h₂, hu] with x h₁ h₂ hx
    exact ⟨h₁.trans_lt hx, h₂.trans_lt hx⟩
  have hs : condLExp H P (absMomentIntegrand 1 (f + g)) ≤ᵐ[P]
      fun x => condLExp H P (absMomentIntegrand 1 f) x +
        condLExp H P (absMomentIntegrand 1 g) x := by
    refine (condLExp_mono (mΩ := H) (Y := absMomentIntegrand 1 f + absMomentIntegrand 1 g)
      (ae_of_all P fun x => ?_)).trans_eq
      (condLExp_add_left (P := P) (mΩ := H) _
        (measurable_absMoment (mΩ := mΩ) (P := P) hf 1))
    simp only [absMomentIntegrand, Pi.add_apply, ENNReal.rpow_one,
      ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (abs_add_le (f x) (g x))
  have hfins : ∀ᵐ x ∂P, condLExp H P (absMomentIntegrand 1 (f + g)) x < ⊤ := by
    filter_upwards [hs, hfinf, hfing] with x h hf hg
    exact h.trans_lt (ENNReal.add_lt_top.mpr ⟨hf, hg⟩)
  have heq : U (f + g) + U (-f) + U (-g) = U (-(f + g)) + U f + U g := by
    funext x
    simp only [U, Pi.add_apply, Pi.neg_apply]
    have hfin (a b : ℝ) : ENNReal.ofReal a + ENNReal.ofReal b ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
    apply (ENNReal.toReal_eq_toReal_iff'
      (ENNReal.add_ne_top.mpr ⟨hfin _ _, ENNReal.ofReal_ne_top⟩)
      (ENNReal.add_ne_top.mpr ⟨hfin _ _, ENNReal.ofReal_ne_top⟩)).mp
    simp only [ENNReal.toReal_add (hfin _ _)
      ENNReal.ofReal_ne_top, ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal']
    linarith [max_zero_sub_max_neg_zero_eq_self (f x),
      max_zero_sub_max_neg_zero_eq_self (g x), max_zero_sub_max_neg_zero_eq_self (f x + g x)]
  have h := condLExp_congr_ae (P := P) (mΩ := H) (EventuallyEq.of_eq heq)
  filter_upwards [h, hfinite hfinf, hfinite hfing, hfinite hfins,
    condLExp_add_left (mΩ := H) (U (-g)) ((hm (hf.add hg)).add (hm hf.neg)),
    condLExp_add_left (mΩ := H) (U (-f)) (hm (hf.add hg)),
    condLExp_add_left (mΩ := H) (U g) ((hm (hf.add hg).neg).add (hm hf)),
    condLExp_add_left (mΩ := H) (U f) (hm (hf.add hg).neg)]
    with x hx hfx hgx hsx h₁ h₂ h₃ h₄
  simp only [Pi.add_apply] at h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄] at hx
  change E (f + g) x + E (-f) x + E (-g) x = E (-(f + g)) x + E f x + E g x at hx
  have hx := congrArg ENNReal.toReal hx
  simp only [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hsx.1.ne, hfx.2.ne⟩) hgx.2.ne,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hsx.2.ne, hfx.1.ne⟩) hgx.1.ne,
    ENNReal.toReal_add hsx.1.ne hfx.2.ne, ENNReal.toReal_add hsx.2.ne hfx.1.ne] at hx
  change (E (f + g) x).toReal - (E (-(f + g)) x).toReal =
    (E f x).toReal - (E (-f) x).toReal + ((E g x).toReal - (E (-g) x).toReal)
  linarith only [hx]

omit [IsProbabilityMeasure P] in
private theorem firstFluctuation_condBound_sum {f g F : Ω → ℝ≥0∞}
    (hf : AEMeasurable f P) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h : F ≤ᵐ[P] fun x => M * (f x + g x)) :
    condLExp G P F ≤ᵐ[P] fun x => M * (condLExp G P f x + condLExp G P g x) := by
  have h' : F ≤ᵐ[P] M • (f + g) := h
  filter_upwards [condLExp_mono (mΩ := G) h',
    condLExp_smul' (mΩ := G) (P := P) (f + g) hM,
    condLExp_add_left (P := P) (mΩ := G) g hf] with x h₁ h₂ h₃
  exact h₁.trans_eq (h₂.trans (congrArg (M * ·) h₃))

private theorem firstFluctuation_tower_bound (hGH : G ≤ H) (hH : H ≤ mΩ)
    {F f : Ω → ℝ≥0∞} {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h : condLExp H P F ≤ᵐ[P] fun x => M * f x) :
    condLExp G P F ≤ᵐ[P] fun x => M * condLExp G P f x := by
  have hσ₁ : IsFiniteMeasure (P.trim (hGH.trans hH)) := isFiniteMeasure_trim (hGH.trans hH)
  have hσ₂ : IsFiniteMeasure (P.trim hH) := isFiniteMeasure_trim hH
  exact (condLExp_condLExp_of_le hGH hH F).symm.le.trans
    ((condLExp_mono h).trans (condLExp_smul' f hM).le)

private theorem firstFluctuation_center_error (hGH : G ≤ H) (hH : H ≤ mΩ)
    {f : Ω → ℝ} (hf : AEMeasurable f P)
    {p : ℝ} (hp : 1 ≤ p) {C : ℝ} (hC : 0 ≤ C)
    (hfin : ∀ᵐ x ∂P, condLExp H P (absMomentIntegrand 1 f) x < ⊤)
    (hrare : condLExp G P (absMomentIntegrand p f) ≤ᵐ[P] fun _ => ENNReal.ofReal C) :
    condLExp G P (absMomentIntegrand p (f - smean f)) ≤ᵐ[P]
      fun _ => ENNReal.ofReal ((2 : ℝ) ^ p * (C + C)) := by
  have hG := hGH.trans hH
  have hσ₁ : IsFiniteMeasure (P.trim hG) := isFiniteMeasure_trim hG
  have hσ₂ : IsFiniteMeasure (P.trim hH) := isFiniteMeasure_trim hH
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  have hb : condLExp G P (absMomentIntegrand p (smean f)) ≤ᵐ[P] fun _ => ENNReal.ofReal C :=
    (condLExp_mono (mΩ := G)
      (signedMean_absMoment_le (mΩ := mΩ) (H := H) (P := P) hH hf hp hfin)).trans
      ((condLExp_condLExp_of_le hGH hH (absMomentIntegrand p f)).le.trans hrare)
  have ht : absMomentIntegrand p (f - smean f) ≤ᵐ[P] fun x =>
      (2 : ℝ≥0∞) ^ p * (absMomentIntegrand p f x + absMomentIntegrand p (smean f) x) := by
    refine ae_of_all _ fun x => ?_
    change ENNReal.ofReal |f x - smean f x| ^ p ≤ _
    have h := ENNReal.ofReal_le_ofReal (abs_sub (f x) (smean f x))
    rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)] at h
    exact (ENNReal.rpow_le_rpow h hp₀).trans
      (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hp₀)
  filter_upwards [firstFluctuation_condBound_sum (mΩ := mΩ) (P := P) (G := G)
    (measurable_absMoment (mΩ := mΩ) (P := P) hf p)
    (ENNReal.rpow_ne_top_of_nonneg hp₀ ENNReal.ofNat_ne_top) ht, hrare, hb]
    with x hx h₁ h₂
  refine hx.trans ((mul_le_mul_right (add_le_add h₁ h₂) _).trans_eq ?_)
  rw [← ENNReal.ofReal_add hC hC, ← ENNReal.ofReal_ofNat,
    ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]

end Centering

section AdjacentScale

open scoped ContDiff

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- Internal (#98; H). The uncapped time scale is uniformly bounded by the
integer-capped forecast time on smooth forecast carriers. -/
theorem firstFluctuation_forecastCap_lower (S : YMHSetting n 𝔤 V)
    {ϰ γ₀ γ₁ : ℝ} (hγ₀ : 2 ≤ γ₀) (hγ₁ : γ₁ ∈ Icc 0 5) (hr : 4 ≤ rOf ϰ) :
    ∃ C ≥ (1 : ℝ), ∀ {ε δ : ℝ}, ε ∈ Ioc 0 (1 / 2) →
      ∀
      {A : Torus2 → Conn} {Φ : Torus2 → V},
      ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj) → Continuous Φ →
      let u := (min (timeScale1 S ε δ (rOf ϰ) γ₀ A Φ) (timeScale2 S ε A)).toReal
      0 < u → u ≤ C * (forecastCap S ϰ ε δ γ₀ γ₁ A Φ : ℝ) := by
  let r := rOf ϰ
  let M := max 1 ((volume : Measure Torus2) univ).toReal
  let N := 12 + M ^ γ₁
  let C := N ^ (1 / 10 : ℝ) + 1
  have hM : 1 ≤ M := le_max_left _ _
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hC : 1 ≤ C := le_add_of_nonneg_left (Real.rpow_nonneg hN _)
  refine ⟨C, hC, ?_⟩
  intro ε δ hε A Φ hA hΦ u hu
  have hγ₀p : 0 < γ₀ := by linarith
  have hu₁' : u ≤ (timeScale1 S ε δ r γ₀ A Φ).toReal :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (AdmissibleRestart.timeScale1_le_ofReal_eps S ε δ r γ₀ A Φ)) (min_le_left _ _)
  have hu₁ : u ≤ 1 := hu₁'.trans
    (((ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (AdmissibleRestart.timeScale1_le_ofReal_eps S ε δ r γ₀ A Φ)).trans_eq
        (ENNReal.toReal_ofReal hε.1.le)).trans (hε.2.trans (by norm_num)))
  let F := eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume
  let Q := eLpNorm Φ 4 volume
  let R := eLpNorm Φ (ENNReal.ofReal r) volume
  have hFfin : F ≠ ⊤ := (eLpNorm_twoFormNorm_curvature_lt_top S (hA.of_le (by simp))).ne
  have hF := mul_curvatureL2_le_two_mul_abs_log_of_le_timeScale1 S δ r γ₀ hε.1 hε.2 hu hu₁'
  have hlog : |Real.log u| ≤ u⁻¹ := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
    rw [Real.log_inv] at h
    rw [abs_of_nonpos (Real.log_nonpos hu.le hu₁)]
    linarith
  have hF' : F ≤ ENNReal.ofReal (u ^ (-2 : ℝ)) := by
    rw [← ENNReal.ofReal_toReal hFfin]
    apply ENNReal.ofReal_le_ofReal
    have h := mul_le_mul (show 2 * ε ≤ 1 by linarith [hε.2]) hlog (abs_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 1)
    rw [one_mul] at h
    rw [← mul_le_mul_iff_right₀ hu, show (-2 : ℝ) = -1 + -1 by norm_num,
      Real.rpow_add hu, Real.rpow_neg_one, ← mul_assoc, mul_inv_cancel₀ hu.ne', one_mul]
    exact hF.trans h
  have hR' : R ≤ ENNReal.ofReal (u ^ (-γ₀⁻¹)) :=
    AdmissibleRestart.eLpNorm_le_of_le_timeScale1 S hγ₀p hu hu₁'
  have hr₀ : 0 < r := by dsimp [r]; linarith
  have hvol : (volume : Measure Torus2) univ ^ (1 / (4 : ℝ≥0∞).toReal -
      1 / (ENNReal.ofReal r).toReal) ≤ ENNReal.ofReal M := by
    rw [ENNReal.toReal_ofReal hr₀.le, ENNReal.toReal_ofNat]
    have h := sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hr)
    refine (ENNReal.rpow_le_rpow (le_max_right 1 _) h).trans ?_
    rw [show ENNReal.ofReal M = max 1 ((volume : Measure Torus2) univ) by
      simp only [M, ENNReal.ofReal_max, ENNReal.ofReal_one,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]]
    exact (ENNReal.rpow_le_rpow_of_exponent_le (le_max_left 1 _)
      (show (1 / (4 : ℝ)) - 1 / r ≤ 1 by linarith [one_div_nonneg.mpr hr₀.le])).trans_eq
        (ENNReal.rpow_one _)
  have hQ' : Q ≤ ENNReal.ofReal (M * u ^ (-γ₀⁻¹)) := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume)
      (show (4 : ℝ≥0∞) ≤ ENNReal.ofReal r by
        rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hr) hΦ.aestronglyMeasurable
    exact h.trans ((mul_le_mul' hR' hvol).trans_eq (by
      rw [mul_comm, ← ENNReal.ofReal_mul (zero_le_one.trans hM)]))
  have hPow {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 5) : u ^ (-γ₀⁻¹ * b) ≤ u ^ (-4 : ℝ) := by
    have hi : γ₀⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hγ₀
    have h := mul_le_mul hi hb' hb (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
    exact Real.rpow_le_rpow_of_exponent_ge hu hu₁ (by linarith)
  have hQpow : Q ^ γ₁ ≤ ENNReal.ofReal (M ^ γ₁ * u ^ (-4 : ℝ)) := by
    refine (ENNReal.rpow_le_rpow hQ' hγ₁.1).trans ?_
    rw [ENNReal.ofReal_rpow_of_pos (mul_pos (zero_lt_one.trans_le hM)
      (Real.rpow_pos_of_pos hu _)), Real.mul_rpow (zero_le_one.trans hM)
      (Real.rpow_nonneg hu.le _), ← Real.rpow_mul hu.le]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hPow hγ₁.1 hγ₁.2)
      (Real.rpow_nonneg (zero_le_one.trans hM) _))
  have hRpow : R ^ (3 : ℝ) ≤ ENNReal.ofReal (u ^ (-4 : ℝ)) := by
    refine (ENNReal.rpow_le_rpow hR' (by norm_num)).trans ?_
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hu _), ← Real.rpow_mul hu.le]
    exact ENNReal.ofReal_le_ofReal (hPow (by norm_num) (by norm_num))
  have hFpow : F ^ 2 ≤ ENNReal.ofReal (u ^ (-4 : ℝ)) := by
    refine (pow_le_pow_left' hF' 2).trans_eq ?_
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hu.le _), ← Real.rpow_natCast,
      ← Real.rpow_mul hu.le]
    norm_num
  have hlast : (10 : ℝ≥0∞) ≤ ENNReal.ofReal (10 * u ^ (-4 : ℝ)) := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (by norm_num)
      ((Real.rpow_le_rpow_of_exponent_ge hu hu₁ (show (-4 : ℝ) ≤ 0 by norm_num)).trans_eq'
        (Real.rpow_zero _)))
  have hEnergy : covEnergy S r γ₁ 3 A Φ ≤ ENNReal.ofReal (N * u ^ (-4 : ℝ)) := by
    unfold covEnergy
    refine (add_le_add (add_le_add (add_le_add hFpow hQpow) hRpow) hlast).trans_eq ?_
    simp only [← ENNReal.ofReal_add (Real.rpow_nonneg hu.le _)
      (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hM) _) (Real.rpow_nonneg hu.le _)),
      ← ENNReal.ofReal_add (by positivity : 0 ≤ u ^ (-4 : ℝ) + M ^ γ₁ * u ^ (-4 : ℝ))
        (Real.rpow_nonneg hu.le _),
      ← ENNReal.ofReal_add (by positivity : 0 ≤ u ^ (-4 : ℝ) + M ^ γ₁ * u ^ (-4 : ℝ) +
        u ^ (-4 : ℝ)) (by positivity : 0 ≤ 10 * u ^ (-4 : ℝ))]
    congr 1
    dsimp only [N]
    ring
  have hroot : (covEnergy S r γ₁ 3 A Φ).toReal ^ (1 / 10 : ℝ) ≤
      N ^ (1 / 10 : ℝ) * u⁻¹ := by
    have hn := ENNReal.toReal_mono ENNReal.ofReal_ne_top hEnergy
    rw [ENNReal.toReal_ofReal (mul_nonneg hN (Real.rpow_nonneg hu.le _))] at hn
    refine (Real.rpow_le_rpow ENNReal.toReal_nonneg hn (by norm_num)).trans ?_
    rw [Real.mul_rpow hN (Real.rpow_nonneg hu.le _), ← Real.rpow_mul hu.le, ← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hu hu₁ (by norm_num)) (Real.rpow_nonneg hN _)
  have hL : (forecastIndex S ϰ γ₁ A Φ : ℝ) ≤ C * u⁻¹ := by
    have hone : 1 ≤ u⁻¹ := (one_le_inv₀ hu).2 hu₁
    unfold forecastIndex
    rw [Nat.cast_max, Nat.cast_one, max_le_iff]
    refine ⟨hone.trans (le_mul_of_one_le_left (inv_nonneg.mpr hu.le) hC), ?_⟩
    refine (Nat.ceil_lt_add_one (Real.rpow_nonneg ENNReal.toReal_nonneg (1 / 10)) |>.le).trans ?_
    rw [add_mul, one_mul]
    exact add_le_add hroot hone
  have hLpos : 0 < (forecastIndex S ϰ γ₁ A Φ : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hE : (forecastCap S ϰ ε δ γ₀ γ₁ A Φ : ℝ) =
      min u (forecastIndex S ϰ γ₁ A Φ : ℝ)⁻¹ := by
    rw [forecastCap, capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg,
      ENNReal.toReal_min (AdmissibleRestart.min_timeScale_ne_top S ε δ (rOf ϰ) γ₀ A Φ)
        ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hLpos.le)]
  rw [hE, mul_min_of_nonneg _ _ (zero_le_one.trans hC)]
  exact le_min (le_mul_of_one_le_left hu.le hC) (by
    rw [← div_eq_mul_inv, le_div_iff₀ hLpos]
    calc
      u * (forecastIndex S ϰ γ₁ A Φ : ℝ) ≤ u * (C * u⁻¹) :=
        mul_le_mul_of_nonneg_left hL hu.le
      _ = C := by field_simp)

end AdjacentScale

section Cutoff

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [IsProbabilityMeasure ν]
  {H : MeasurableSpace Ω}

private theorem firstFluctuation_fresh_lintegral (hH : H ≤ mΩ)
    {N : Ω → E} (hN : Measurable[mΩ, inferInstance] N)
    (hLaw : ∀ A, MeasurableSet[H] A → @Measure.map Ω E mΩ _ N (P.restrict A) = P A • ν)
    {K : Ω × E → ℝ≥0∞} (hK : Measurable[H.prod inferInstance] K) :
    condLExp H P (fun x => K (x, N x)) =ᵐ[P] fun x => ∫⁻ y, K (x, y) ∂ν := by
  have hσ : IsFiniteMeasure (P.trim hH) := isFiniteMeasure_trim hH
  let g (x : Ω) := ∫⁻ y, K (x, y) ∂ν
  have hg : Measurable[H] g := hK.lintegral_prod_right' (ν := ν)
  have hb : Measurable[H, H] (id : Ω → Ω) := @measurable_id _ H
  have hb' : Measurable[mΩ, H] (id : Ω → Ω) := hb.mono hH le_rfl
  have hpair : Measurable[mΩ, H.prod inferInstance] (fun x => (x, N x)) := hb'.prodMk hN
  refine (ae_eq_condLExp hH P _ hg ?_).symm
  intro A hA
  have hMap :
      @Measure.map Ω (Ω × E) mΩ (H.prod inferInstance) (fun x => (x, N x)) (P.restrict A) =
        @Measure.prod Ω E H _ (@Measure.map Ω Ω mΩ H id (P.restrict A)) ν := by
    simpa only [id_eq, Measure.map_id] using
      (@map_restrict_historyKernel Ω E Ω (Ω × E) mΩ _ H (H.prod inferInstance)
        P _ ν _ ⟨H, hH⟩ N hN id hb (fun hB => hLaw _ hB) id measurable_id A hA)
  calc
    ∫⁻ x in A, g x ∂P = @lintegral Ω H (@Measure.map Ω Ω mΩ H id (P.restrict A)) g :=
      (@lintegral_map Ω Ω mΩ H (P.restrict A) g id hg hb').symm
    _ = @lintegral (Ω × E) (H.prod inferInstance)
        (@Measure.prod Ω E H _ (@Measure.map Ω Ω mΩ H id (P.restrict A)) ν) K :=
      (lintegral_prod K hK.aemeasurable).symm
    _ = ∫⁻ x in A, K (x, N x) ∂P := by
      rw [← hMap, @lintegral_map Ω (Ω × E) mΩ (H.prod inferInstance) (P.restrict A)
        K (fun x => (x, N x)) hK hpair]

private theorem firstFluctuation_measurable_cutoff (hH : H ≤ mΩ)
    {N : Ω → E} (hN : Measurable[mΩ, inferInstance] N)
    (hLaw : ∀ A, MeasurableSet[H] A → @Measure.map Ω E mΩ _ N (P.restrict A) = P A • ν)
    {Y : Ω × E → ℝ} (hY : Measurable[H.prod inferInstance, borel ℝ] Y)
    {Ag : Set Ω} {T t F : Ω → ℝ} (hT : Measurable[H, borel ℝ] T)
    (ht : Measurable[H, borel ℝ] t) {J κ : ℝ} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {C₁ C₂ : ℝ}
    (hRealize : F =ᵐ[P] fun x => Y (x, N x))
    (hFixed : ∀ᵐ x ∂P, x ∈ Ag →
      T x ≤ J * t x ^ (1 / 10 : ℝ) ∧
      let Yx (y : E) := Y (x, y)
      Integrable Yx ν ∧
      (∫⁻ y, absMomentIntegrand p (fun y => Yx y - ∫ z, Yx z ∂ν) y ∂ν) ≤
        ENNReal.ofReal (C₁ * t x ^ ((p : ℝ) * (-1 + 2 * κ))) ∧
      (∫⁻ y, absMomentIntegrand q (fun y => Yx y - ∫ z, Yx z ∂ν) y ∂ν) ≤
        ENNReal.ofReal (C₂ * t x ^ ((q : ℝ) * (-1 + 2 * κ)))) :
    ∃ A, MeasurableSet[H] A ∧ (∀ᵐ x ∂P, x ∈ Ag → x ∈ A) ∧
      let Z := A.indicator F - @signedMean Ω mΩ P H (A.indicator F)
      (condLExp H P (absMomentIntegrand p Z) ≤ᵐ[P] fun x =>
        ENNReal.ofReal (C₁ * t x ^ ((p : ℝ) * (-1 + 2 * κ)))) ∧
      (condLExp H P (absMomentIntegrand q Z) ≤ᵐ[P] fun x =>
        ENNReal.ofReal (C₂ * t x ^ ((q : ℝ) * (-1 + 2 * κ)))) := by
  let : MeasurableSpace Ω := H
  let M (x : Ω) := ∫ y, Y (x, y) ∂ν
  let Z (z : Ω × E) := Y z - M z.1
  have hM : Measurable[H, borel ℝ] M := hY.stronglyMeasurable.integral_prod_right'.measurable
  have hZ : Measurable[H.prod inferInstance, borel ℝ] Z :=
    hY.sub (hM.comp measurable_fst)
  let b (C : ℝ) (r : ℕ) (x : Ω) := ENNReal.ofReal (C * t x ^ ((r : ℝ) * (-1 + 2 * κ)))
  have hb (C : ℝ) (r : ℕ) : Measurable[H] (b C r) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (ht.pow_const _))
  have hw (r : ℕ) : Measurable[H.prod inferInstance] (absMomentIntegrand r Z) :=
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hZ)).pow_const _
  let A := {x | T x ≤ J * t x ^ (1 / 10 : ℝ) ∧ Integrable (fun y => Y (x, y)) ν ∧
    (∫⁻ y, absMomentIntegrand p Z (x, y) ∂ν) ≤ b C₁ p x ∧
    (∫⁻ y, absMomentIntegrand q Z (x, y) ∂ν) ≤ b C₂ q x}
  have hA : MeasurableSet[H] A :=
    (measurableSet_le hT (measurable_const.mul (ht.pow_const _))).inter
      ((measurableSet_integrable (f := fun x y => Y (x, y)) hY.stronglyMeasurable).inter
        ((measurableSet_le ((hw p).lintegral_prod_right' (ν := ν)) (hb C₁ p)).inter
          (measurableSet_le ((hw q).lintegral_prod_right' (ν := ν)) (hb C₂ q))))
  let Y' := (Prod.fst ⁻¹' A : Set (Ω × E)).indicator Y
  have hY' : Measurable[H.prod inferInstance, borel ℝ] Y' :=
    hY.indicator (measurable_fst hA)
  let M' (x : Ω) := ∫ y, Y' (x, y) ∂ν
  have hM' : Measurable[H, borel ℝ] M' := hY'.stronglyMeasurable.integral_prod_right'.measurable
  have hInt (x : Ω) : Integrable (fun y => Y' (x, y)) ν := by
    by_cases hx : x ∈ A
    · simpa [Y', hx] using (show x ∈ A from hx).2.1
    · simp [Y', hx]
  let : MeasurableSpace Ω := mΩ
  have hRealize' : A.indicator F =ᵐ[P] fun x => Y' (x, N x) := by
    filter_upwards [hRealize] with x hx
    by_cases h : x ∈ A <;> simp [Y', h, hx]
  have hCondPos : condLExp H P (fun x => ENNReal.ofReal (A.indicator F x)) =ᵐ[P]
      fun x => ∫⁻ y, ENNReal.ofReal (Y' (x, y)) ∂ν :=
    (condLExp_congr_ae (hRealize'.mono fun _ h => congrArg ENNReal.ofReal h)).trans
      (firstFluctuation_fresh_lintegral hH hN hLaw (ENNReal.measurable_ofReal.comp hY'))
  have hCondNeg : condLExp H P (fun x => ENNReal.ofReal (-A.indicator F x)) =ᵐ[P]
      fun x => ∫⁻ y, ENNReal.ofReal (-Y' (x, y)) ∂ν :=
    (condLExp_congr_ae (hRealize'.mono fun _ h => congrArg (fun a => ENNReal.ofReal (-a)) h)).trans
      (firstFluctuation_fresh_lintegral hH hN hLaw (ENNReal.measurable_ofReal.comp hY'.neg))
  have hSigned : @signedMean Ω mΩ P H (A.indicator F) =ᵐ[P] M' := by
    filter_upwards [hCondPos, hCondNeg] with x hPos hNeg
    change (condLExp H P _ x).toReal - (condLExp H P _ x).toReal = _
    rw [hPos, hNeg, ← integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hInt x)]
  have hTransfer (r : ℕ) (hr : 0 < r) (C : ℝ)
      (hbound : ∀ x ∈ A, (∫⁻ y, absMomentIntegrand r Z (x, y) ∂ν) ≤ b C r x) :
      condLExp H P (absMomentIntegrand r (A.indicator F - @signedMean Ω mΩ P H
        (A.indicator F))) ≤ᵐ[P] b C r := by
    have hZ' : Measurable[H.prod inferInstance, borel ℝ] (fun z : Ω × E => Y' z - M' z.1) :=
      hY'.sub (hM'.comp (@measurable_fst Ω E H _))
    have hU : Measurable[H.prod inferInstance] (absMomentIntegrand r
        (fun z : Ω × E => Y' z - M' z.1)) :=
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hZ')).pow_const _
    have hEq := hRealize'.sub hSigned
    refine ((condLExp_congr_ae (mΩ := H) (hEq.mono fun x hx => by
      change ENNReal.ofReal |A.indicator F x - @signedMean Ω mΩ P H (A.indicator F) x| ^ (r : ℝ)
        = ENNReal.ofReal |Y' (x, N x) - M' x| ^ (r : ℝ)
      exact congrArg (fun z : ℝ => ENNReal.ofReal |z| ^ (r : ℝ)) hx)).trans
      (firstFluctuation_fresh_lintegral hH hN hLaw hU)).le.trans ?_
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ A
    · simpa [absMomentIntegrand, Z, M', M, Y', hx] using hbound x hx
    · simp [absMomentIntegrand, M', Y', hx,
        ENNReal.zero_rpow_of_pos (by exact_mod_cast hr : (0 : ℝ) < r)]
  exact ⟨A, hA, hFixed, hTransfer p hp C₁ fun _ hx => hx.2.2.1,
    hTransfer q hq C₂ fun _ hx => hx.2.2.2⟩

end Cutoff

section Agreement

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G H : MeasurableSpace Ω}

local notation "smean" => @signedMean Ω mΩ P H

private theorem firstFluctuation_agreement_bound (hGH : G ≤ H) (hH : H ≤ mΩ)
    {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) {κ : ℝ}
    (hκ : κ ≤ 1 / 2) (hq : (p : ℝ) * (1 - κ) ≤ q * κ)
    {t Fstar : Ω → ℝ} (ht : Measurable[H, borel ℝ] t)
    (ht₁ : ∀ᵐ x ∂P, t x ∈ Ioc 0 1) (hFstar : AEMeasurable Fstar P)
    (hfin : ∀ᵐ x ∂P, condLExp H P (absMomentIntegrand 1 Fstar) x < ⊤)
    {Ag A : Set Ω} (hAg : MeasurableSet[mΩ] Ag) (hA : MeasurableSet[H] A)
    (hIncl : ∀ᵐ x ∂P, x ∈ Ag → x ∈ A)
    {B C₁ C₂ : ℝ} (hB : 0 ≤ B) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hRare : condLExp G P (Agᶜ.indicator (absMomentIntegrand p Fstar)) ≤ᵐ[P]
      fun _ => ENNReal.ofReal B)
    (hLow : condLExp H P (absMomentIntegrand p (A.indicator Fstar - smean (A.indicator Fstar)))
      ≤ᵐ[P] fun x => ENNReal.ofReal (C₁ * t x ^ ((p : ℝ) * (-1 + 2 * κ))))
    (hHigh : condLExp H P (absMomentIntegrand q (A.indicator Fstar - smean (A.indicator Fstar)))
      ≤ᵐ[P] fun x => ENNReal.ofReal (C₂ * t x ^ ((q : ℝ) * (-1 + 2 * κ)))) :
    let C := (2 : ℝ) ^ (p : ℝ) *
      (C₁ + (2 : ℝ) ^ ((q : ℝ) - p) * C₂ + (2 : ℝ) ^ (p : ℝ) * (B + B))
    let F := Ag.indicator Fstar
    let Z := F - smean F
    @FiniteConditionalParts Ω mΩ P H F ∧ ∀ᵐ x ∂P,
      condLExp G P (absMomentIntegrand p Z) x ≤ ENNReal.ofReal C *
        condLExp G P (fun y => ENNReal.ofReal (t y ^ ((p : ℝ) * (-1 + 2 * κ)))) x ∧
      @condMoment Ω mΩ P G p (fun y => Z y - t y ^ (-1 + κ)) x ≤ ENNReal.ofReal C := by
  classical
  intro C F Z
  let X := A.indicator Fstar
  let V := F - X
  let Xc := X - smean X
  let Vc := V - smean V
  let d (x : Ω) := t x ^ (-1 + κ)
  let w (x : Ω) := ENNReal.ofReal (t x ^ ((p : ℝ) * (-1 + 2 * κ)))
  let M := (2 : ℝ) ^ (p : ℝ)
  let L := (2 : ℝ) ^ ((q : ℝ) - p) * C₂
  let E := M * (B + B)
  have hP : IsFiniteMeasure (P.trim hH) := isFiniteMeasure_trim hH
  have hG := hGH.trans hH
  have hPG : IsFiniteMeasure (P.trim hG) := isFiniteMeasure_trim hG
  have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp
  have hMf : 0 ≤ M := by dsimp [M]; positivity
  have hLf : 0 ≤ L := by dsimp [L]; positivity
  have hEf : 0 ≤ E := by dsimp [E]; positivity
  have hXm : AEMeasurable X P := hFstar.indicator (hH _ hA)
  have hFm : AEMeasurable F P := hFstar.indicator hAg
  have hVm : AEMeasurable V P := hFm.sub hXm
  have hm (f : Ω → ℝ) : Measurable[mΩ, borel ℝ] (smean f) := by
    exact ((measurable_condLExp' H P _).ennreal_toReal).sub
      ((measurable_condLExp' H P _).ennreal_toReal)
  have hXcm : AEMeasurable Xc P := hXm.sub (hm X).aemeasurable
  have hFinOf (U : Ω → ℝ) (hU : ∀ x, |U x| ≤ |Fstar x|) :
      ∀ᵐ x ∂P, condLExp H P (absMomentIntegrand 1 U) x < ⊤ := by
    have h := condLExp_mono (mΩ := H) (ae_of_all P fun x =>
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hU x)) zero_le_one)
    filter_upwards [h, hfin] with x h hx
    exact h.trans_lt hx
  have hXfin := hFinOf X (fun x => by by_cases hx : x ∈ A <;> simp [X, hx])
  have hVfin := hFinOf V (fun x => by
    by_cases h₁ : x ∈ Ag <;> by_cases h₂ : x ∈ A <;> simp [V, F, X, h₁, h₂])
  have hFbound (g : ℝ → ℝ) (hg : ∀ r, g r ≤ |r|) :
      ∀ᵐ x ∂P, condLExp H P (fun y => ENNReal.ofReal (g (F y))) x < ⊤ := by
    have hf : (fun y => ENNReal.ofReal (g (F y))) ≤ᵐ[P] absMomentIntegrand 1 Fstar :=
      ae_of_all _ fun y => by
        rw [absMomentIntegrand, ENNReal.rpow_one]
        exact ENNReal.ofReal_le_ofReal ((hg (F y)).trans (by
          by_cases h : y ∈ Ag <;> simp [F, h]))
    filter_upwards [condLExp_mono (mΩ := H) hf, hfin] with x h hx
    exact h.trans_lt hx
  refine ⟨⟨hFm, ⟨hH, inferInstance⟩, (hFbound id le_abs_self).and
    (hFbound Neg.neg neg_le_abs)⟩, ?_⟩
  have heq : X + V = F := by ext x; simp [V]
  have hZ : Z =ᵐ[P] Xc + Vc := by
    have hb := signedMean_add_ae (mΩ := mΩ) (P := P) (H := H) hH hXm hVm hXfin hVfin
    rw [heq] at hb
    filter_upwards [hb] with x hx
    change F x - smean F x = (X x - smean X x) + (V x - smean V x)
    rw [hx]
    change F x - (smean X x + smean V x) =
      X x - smean X x + (F x - X x - smean V x)
    ring
  have hv : absMomentIntegrand p V ≤ᵐ[P] Agᶜ.indicator (absMomentIntegrand p Fstar) := by
    filter_upwards [hIncl] with x hx
    by_cases ha : x ∈ Ag
    · simp [V, F, X, ha, hx ha, absMomentIntegrand, ENNReal.zero_rpow_of_pos hp₀]
    · by_cases hb : x ∈ A <;>
        simp [V, F, X, ha, hb, absMomentIntegrand, ENNReal.zero_rpow_of_pos hp₀]
  have hErr := firstFluctuation_center_error (mΩ := mΩ) (P := P) (G := G) (H := H)
    hGH hH hVm hp₁ hB hVfin
    ((condLExp_mono hv).trans hRare)
  have hLow' : condLExp H P (absMomentIntegrand p Xc) ≤ᵐ[P] fun x => ENNReal.ofReal C₁ * w x :=
    hLow.mono fun x hx => hx.trans_eq (ENNReal.ofReal_mul hC₁)
  have hXT := firstFluctuation_tower_bound (mΩ := mΩ) (P := P) hGH hH
    ENNReal.ofReal_ne_top hLow'
  have hExc := firstFluctuation_condExcess hH ht ht₁ hXcm hC₂ hp hpq hq hHigh
  have hExcT : @condMoment Ω mΩ P G p (fun x => Xc x - d x / 2) ≤ᵐ[P]
      fun _ => ENNReal.ofReal L :=
    (condLExp_condLExp_of_le hGH hH _).symm.le.trans
      ((condLExp_mono hExc).trans_eq (EventuallyEq.of_eq
        (condLExp_const hG P (ENNReal.ofReal L))))
  have hW : ∀ᵐ x ∂P, 1 ≤ condLExp G P w x := by
    refine (EventuallyEq.of_eq (condLExp_one hG P).symm).trans_le
      (condLExp_mono (mΩ := G) (ht₁.mono fun x h => ?_))
    exact (ENNReal.ofReal_one.symm.le.trans (ENNReal.ofReal_le_ofReal
      ((Real.rpow_le_rpow_of_exponent_ge h.1 h.2 (show (p : ℝ) * (-1 + 2 * κ) ≤ 0 by
        exact mul_nonpos_of_nonneg_of_nonpos hp₀.le (by linarith))).trans_eq' (Real.rpow_zero _))))
  have hMtop : ENNReal.ofReal M ≠ ⊤ := ENNReal.ofReal_ne_top
  have h2p : (2 : ℝ≥0∞) ^ (p : ℝ) = ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hA₁ : absMomentIntegrand p Z ≤ᵐ[P] fun x =>
      ENNReal.ofReal M * (absMomentIntegrand p Xc x + absMomentIntegrand p Vc x) := by
    filter_upwards [hZ] with x hx
    change ENNReal.ofReal |Z x| ^ (p : ℝ) ≤ _
    rw [hx, Pi.add_apply, ← h2p]
    have h := ENNReal.ofReal_le_ofReal (abs_add_le (Xc x) (Vc x))
    rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)] at h
    exact (ENNReal.rpow_le_rpow h hp₀.le).trans
      (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hp₀.le)
  have hA₂ : (fun x => ENNReal.ofReal (Z x - d x) ^ (p : ℝ)) ≤ᵐ[P] fun x =>
      ENNReal.ofReal M *
        (ENNReal.ofReal (Xc x - d x / 2) ^ (p : ℝ) + absMomentIntegrand p Vc x) := by
    filter_upwards [hZ, ht₁] with x hx ht
    have hd : 0 ≤ d x := Real.rpow_nonneg ht.1.le _
    have he : Z x - d x ≤ Xc x - d x / 2 + |Vc x| := by
      rw [hx, Pi.add_apply]
      linarith [le_abs_self (Vc x)]
    have h : ENNReal.ofReal (Z x - d x) ≤ ENNReal.ofReal (Xc x - d x / 2) + ENNReal.ofReal |Vc x| :=
      (ENNReal.ofReal_le_ofReal he).trans ENNReal.ofReal_add_le
    rw [← h2p]
    exact (ENNReal.rpow_le_rpow h hp₀.le).trans
      (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hp₀.le)
  have hMo₁ := firstFluctuation_condBound_sum (mΩ := mΩ) (P := P) (G := G)
    (measurable_absMoment (mΩ := mΩ) (P := P) hXcm p) hMtop hA₁
  have hMo₂ := firstFluctuation_condBound_sum (mΩ := mΩ) (P := P) (G := G)
    ((ENNReal.measurable_ofReal.comp_aemeasurable
      (hXcm.sub ((((ht.mono hH le_rfl).pow_const _).div_const _).aemeasurable))).pow_const (p : ℝ))
    hMtop hA₂
  filter_upwards [hMo₁, hMo₂, hXT, hExcT, hErr, hW] with x h₁ h₂ h₃ h₄ he hw
  refine ⟨h₁.trans ?_, h₂.trans ?_⟩
  · calc
      _ ≤ ENNReal.ofReal M *
          (ENNReal.ofReal C₁ * condLExp G P w x + ENNReal.ofReal E * condLExp G P w x) :=
        mul_le_mul_right (add_le_add h₃ (he.trans (le_mul_of_one_le_right' hw))) _
      _ ≤ ENNReal.ofReal C * condLExp G P w x := by
        rw [← add_mul, ← mul_assoc, ← ENNReal.ofReal_add hC₁ hEf, ← ENNReal.ofReal_mul hMf]
        have hCoeff : M * (C₁ + E) ≤ C :=
          mul_le_mul_of_nonneg_left (show C₁ + E ≤ C₁ + L + E by linarith) hMf
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hCoeff) _
  · calc
      _ ≤ ENNReal.ofReal M * (ENNReal.ofReal L + ENNReal.ofReal E) :=
        mul_le_mul_right (add_le_add h₄ he) _
      _ ≤ _ := by
        rw [← ENNReal.ofReal_add hLf hEf, ← ENNReal.ofReal_mul hMf]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by
          dsimp only [C, L, E, M]
          linarith) hMf)

end Agreement

section RunAssembly

open scoped NNReal

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ} {Ω : Type uLaw} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {χ ρ : ℝ → ℝ}
  {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕} {b₀ : RestartState S ϰ a ε δ γ₀}

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Paths" => TestedWienerPath Conn × TestedWienerPath V

/-- Internal (#98; H). The realized forecast kernel and the fixed-law moment
bounds on the part of parameter space reached on agreement. -/
@[expose] def FirstFluctuationFixedAt
    (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients) (R : ModifiedRun S ϰ a ε δ γ₀ 𝓕)
    (P : Measure Ω) (W : Ω → ℝ → TestDual Noise) (CJ : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, let j := m + 1
    let N (x : Ω) : Paths := (testedConnectionPath (shiftNoise W (R.plannedMidpoint D k m)) x,
      testedHiggsPath (shiftNoise W (R.t m)) x)
    let ν := (P.map (testedConnectionPath W)).prod (P.map (testedHiggsPath W))
    ∃ J : ℝ, ∃ Y : Ω × Paths → ℝ,
      Measurable[(R.H D k W j).prod inferInstance, borel ℝ] Y ∧
      (R.firstForecast D k W (j + 1) =ᵐ[P] fun x => Y (x, N x)) ∧
      ∀ᵐ x ∂P, x ∈ R.agree D k W j →
        let t := R.T₂ D k W j x
        let Yx (y : Paths) := Y (x, y)
        R.T j x ≤ J * t ^ (1 / 10 : ℝ) ∧ Integrable Yx ν ∧
          ∀ p : ℕ, 0 < p →
            (∫⁻ y, absMomentIntegrand p (fun y => Yx y - ∫ z, Yx z ∂ν) y ∂ν) ≤
            ENNReal.ofReal (CJ p * t ^ ((p : ℝ) * (-1 + 2 * kappaOf ϰ)))

omit [IsProbabilityMeasure P] in
/-- Internal (#98; H). Agreement transfers the uncapped adjacent-time comparison
to the realized integer-capped forecast. -/
theorem firstFluctuation_adjacent_on_agreement {W : Ω → ℝ → TestDual Noise}
    (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R)
    {C J : ℝ} (hC : 1 ≤ C) (hJ : 0 < J)
    (hCap : ∀ {A : Torus2 → Conn} {Φ : Torus2 → V},
      ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj) → Continuous Φ →
      let u := (min (timeScale1 S ε δ (rOf ϰ) γ₀ A Φ) (timeScale2 S ε A)).toReal
      0 < u → u ≤ C * (forecastCap S ϰ ε δ γ₀ k.γ₁ A Φ : ℝ))
    (hAdj : ∀ m, ∀ᵐ x ∂P, x ∈ R.whole D W (m + 1) →
      let A := R.plannedPlus D W (m + 1) x
      let H := R.plannedHiggs D (m + 1) x
      R.T (m + 1) x ≤ J * (min (timeScale1 S ε δ (rOf ϰ) γ₀ A H)
        (timeScale2 S ε A)).toReal ^ (1 / 10 : ℝ)) :
    ∀ m, ∀ᵐ x ∂P, x ∈ R.agree D k W (m + 1) →
      R.T (m + 1) x ≤ (J * C ^ (1 / 10 : ℝ)) * R.T₂ D k W (m + 1) x ^ (1 / 10 : ℝ) := by
  intro m
  filter_upwards [hAdj m, (hRun.2.1 m).2.2.2.2.2.2.2.2.1,
    hRun.1.2.2.2.2 m] with x hAdj hSmooth hStep hx
  have hWhole := hx.1.1
  let A := R.plannedPlus D W (m + 1) x
  let H := R.plannedHiggs D (m + 1) x
  let u := (min (timeScale1 S ε δ (rOf ϰ) γ₀ A H) (timeScale2 S ε A)).toReal
  have hAdj' : R.T (m + 1) x ≤ J * u ^ (1 / 10 : ℝ) := hAdj hWhole
  have hT : 0 < R.T (m + 1) x := by
    change R.τNN D W (m + 1) x = R.TNN (m + 1) x at hWhole
    exact NNReal.coe_pos.mpr (hWhole ▸ hStep.1)
  have hu : 0 < u := by
    rcases ENNReal.toReal_nonneg (a := min (timeScale1 S ε δ (rOf ϰ) γ₀ A H)
        (timeScale2 S ε A)) |>.eq_or_lt with h | h
    · rw [← show 0 = u from h, Real.zero_rpow (by norm_num : (1 / 10 : ℝ) ≠ 0),
        mul_zero] at hAdj'
      exact (hT.not_ge hAdj').elim
    · exact h
  have hu₂ : u ≤ C * R.T₂ D k W (m + 1) x :=
    hCap hSmooth.2.1 (continuous_of_continuous_comp_torusProj hSmooth.2.2.1.continuous) hu
  refine hAdj'.trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hu.le hu₂ (by norm_num : (0 : ℝ) ≤ 1 / 10)) hJ.le).trans_eq ?_)
  have hT₂ : 0 ≤ R.T₂ D k W (m + 1) x := (R.T₂NN D k W (m + 1) x).coe_nonneg
  rw [Real.mul_rpow (zero_le_one.trans hC) hT₂, mul_assoc]

omit [IsProbabilityMeasure P] in
private theorem firstFluctuation_ae_congr {H G : MeasurableSpace Ω} {f g t : Ω → ℝ}
    (hfg : f =ᵐ[P] g) (p : ℕ) (κ : ℝ) :
    let z (f : Ω → ℝ) := f - @signedMean Ω mΩ P H f
    (@FiniteConditionalParts Ω mΩ P H g →
      @FiniteConditionalParts Ω mΩ P H f) ∧
      (condLExp G P (absMomentIntegrand p (z f)) =ᵐ[P]
        condLExp G P (absMomentIntegrand p (z g))) ∧
      (@condMoment Ω mΩ P G p (fun x => z f x - t x ^ (-1 + κ)) =ᵐ[P]
        @condMoment Ω mΩ P G p (fun x => z g x - t x ^ (-1 + κ))) := by
  intro z
  have hp := condLExp_congr_ae (mΩ := H) (hfg.mono fun _ h => congrArg ENNReal.ofReal h)
  have hn := condLExp_congr_ae (mΩ := H)
    (hfg.mono fun _ h => congrArg (fun v : ℝ => ENNReal.ofReal (-v)) h)
  have hm : @signedMean Ω mΩ P H f =ᵐ[P] @signedMean Ω mΩ P H g := by
    filter_upwards [hp, hn] with x hpx hnx
    exact congrArg₂ (· - ·) (congrArg ENNReal.toReal hpx) (congrArg ENNReal.toReal hnx)
  have hz : z f =ᵐ[P] z g := hfg.sub hm
  refine ⟨fun h => ⟨h.1.congr hfg.symm, h.2.1, ?_⟩, ?_, ?_⟩
  · filter_upwards [hp, hn, h.2.2] with x hpx hnx hx
    exact ⟨hpx.trans_lt hx.1, hnx.trans_lt hx.2⟩
  · exact condLExp_congr_ae (hz.mono fun _ h => congrArg
      (fun v : ℝ => ENNReal.ofReal |v| ^ (p : ℝ)) h)
  · exact condLExp_congr_ae (hz.mono fun x h => congrArg
      (fun v : ℝ => ENNReal.ofReal (v - t x ^ (-1 + κ)) ^ (p : ℝ)) h)

private theorem firstFluctuation_at_of_fixed_rows {W : Ω → ℝ → TestDual Noise}
    {C₀ Krough : ℝ} {E : Set (Input S ϰ a ε δ γ₀)}
    (hOrd : OrdinaryMapData D k χ ρ C₀ Krough E)
    (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R) (hW : IsCylindricalWiener 𝓕 P W)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hδ : 0 < δ)
    (hκ₁ : kappaOf ϰ ≤ 1 / 2)
    {CE : ℝ → ℝ} {CF : ℝ → ℝ → ℝ} {CJ : ℕ → ℝ} (hCJ : ∀ p, 0 < CJ p)
    (hE : UnrestrictedAt D k R P W CE) (hF : RareErrorsAt D k R P W CF)
    (q : ℕ → ℕ) (hq : ∀ p, 2 ≤ q p ∧ p ≤ q p ∧
      (p : ℝ) * (1 - kappaOf ϰ) ≤ (q p : ℝ) * kappaOf ϰ)
    (hFixed : FirstFluctuationFixedAt D k R P W CJ) :
    FirstFluctuationAt D k R P W (fun p =>
      (2 : ℝ) ^ (p : ℝ) * (CJ p + (2 : ℝ) ^ ((q p : ℝ) - p) * CJ (q p) +
        (2 : ℝ) ^ (p : ℝ) * (CF 1 p + CF 1 p))) := by
  classical
  intro p hp
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨hCFpos, hF⟩ := hF 1 (p : ℝ) zero_lt_one hpR
  have hpC := hCJ p
  have hqC := hCJ (q p)
  refine ⟨by positivity, ?_⟩
  intro m
  let G : Set.Iic mΩ := ⟨R.G m, R.G.le m⟩
  let H : Set.Iic mΩ := ⟨R.H D k W (m + 1), (hRun.2.1 m).2.1⟩
  let Fstar := R.firstForecast D k W (m + 2)
  let N (x : Ω) : Paths := (testedConnectionPath (shiftNoise W (R.plannedMidpoint D k m)) x,
    testedHiggsPath (shiftNoise W (R.t m)) x)
  let ν := (P.map (testedConnectionPath W)).prod (P.map (testedHiggsPath W))
  let t := R.T₂ D k W (m + 1)
  let Ag := R.agree D k W (m + 1)
  have hGH : G.1 ≤ H.1 := (hRun.2.1 m).1
  have hH : H.1 ≤ mΩ := H.2
  obtain ⟨_, hE⟩ := hE 1 le_rfl
  have hFstar : AEMeasurable Fstar P := (hE m).2.2.1
  have ht : Measurable[H.1, borel ℝ] t := (hRun.2.1 m).2.2.2.2.2.1.coe_nnreal_real
  have hSmall (x : Ω) : t x ≤ 1 :=
    (forecast_cap_le_min_internal S hε.le hδ.le (R.plannedPlus D W (m + 1) x)
      (R.plannedHiggs D (m + 1) x) (R.forecastLevel D k W (m + 1) x)).trans
      ((min_le_left _ _).trans hε₁)
  have ht₁ : ∀ᵐ x ∂P, t x ∈ Ioc 0 1 :=
    ((hRun.2.1 m).2.2.2.2.2.2.2.2.1).mono fun x hx =>
      ⟨NNReal.coe_pos.mpr hx.1, hSmall x⟩
  have hT : Measurable[H.1, borel ℝ] (R.T (m + 1)) :=
    ((hRun.1.2.2.2.1 m).2.1.coe_nnreal_real).mono hGH le_rfl
  have hAbs := condAbs_le_condMoment_root (mΩ := mΩ) (P := P) (H := H.1)
    hH hFstar (show (1 : ℝ) ≤ 2 by norm_num)
  have hFin : ∀ᵐ x ∂P, condLExp H.1 P (absMomentIntegrand 1 Fstar) x < ⊤ := by
    filter_upwards [hAbs, (hE m).2.2.2.2.2] with x h hx
    have hfin : condLExp H.1 P (absMomentIntegrand 2 Fstar) x < ⊤ := by
      simpa only [mul_one, Fstar, H] using hx.trans_lt ENNReal.ofReal_lt_top
    exact h.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne)
  have hd := (hRun.1.2.2.2.1 m).2.2.1
  have hπ : IsStoppingTime 𝓕 (R.plannedMidpoint D k m) :=
    stoppingTime_add_stoppedDelay (R.stop m) hd
  have hN : Measurable[mΩ, inferInstance] N := by
    borelize Conn V Noise
    have hA : Measurable (testedConnectionPath (shiftNoise W (R.plannedMidpoint D k m))) := by
      apply Measurable.of_eval
      intro i
      exact ((WithLp.continuous_fst 2 Conn V).inner (𝕜 := ℝ) continuous_const).measurable.comp
        (hW.measurable_shiftNoise hπ i.1 i.2.1)
    have hZ : Measurable (testedHiggsPath (shiftNoise W (R.t m))) := by
      apply Measurable.of_eval
      intro i
      exact ((WithLp.continuous_snd 2 Conn V).inner (𝕜 := ℝ) continuous_const).measurable.comp
        (hW.measurable_shiftNoise (R.stop m) i.1 i.2.1)
    exact hA.prodMk hZ
  have hLaw (A : Set Ω) (hA : MeasurableSet[H.1] A) :
      @Measure.map Ω Paths mΩ _ N (P.restrict A) = P A • ν :=
    hW.map_restrict_testedComponentPaths_partialHistory (R.stop m) (clock_ne_top hRun.1 m) hd hA
  have hΝ : P.map N = ν := by simpa using hLaw univ MeasurableSet.univ
  have hν : IsProbabilityMeasure ν := hΝ ▸
    (Measure.isProbabilityMeasure_map_iff hN.aemeasurable).2 inferInstance
  obtain ⟨J, Y, hY, hObs, hFixed⟩ := hFixed m
  obtain ⟨hq₂, hpq, hqκ⟩ := hq p
  have hq₀ : 0 < q p := (by decide : 0 < 2).trans_le hq₂
  obtain ⟨A, hA, hIncl, hLow, hHigh⟩ :=
    firstFluctuation_measurable_cutoff (P := P) (ν := ν) hH hN hLaw hY
      (Ag := Ag) hT ht (J := J) (κ := kappaOf ϰ) hp hq₀
      (C₁ := CJ p) (C₂ := CJ (q p)) hObs
      (hFixed.mono fun x hx hAg => ⟨(hx hAg).1, (hx hAg).2.1,
        (hx hAg).2.2 p hp, (hx hAg).2.2 (q p) hq₀⟩)
  have hRare : condLExp G.1 P (Agᶜ.indicator (absMomentIntegrand p Fstar)) ≤ᵐ[P]
      fun _ => ENNReal.ofReal (CF 1 p) :=
    (hF m).mono fun _ hx => hx.2.2.2.2.2
  obtain ⟨hParts, hBounds⟩ := firstFluctuation_agreement_bound (P := P) hGH hH
    hp hpq hκ₁ hqκ ht ht₁ hFstar hFin (measurableSet_agree_internal hRun m)
    hA hIncl hCFpos.le (hCJ p).le (hCJ (q p)).le hRare hLow hHigh
  obtain ⟨hParts', hAbs', hExc'⟩ := firstFluctuation_ae_congr (H := H.1) (G := G.1) (t := t)
    (first_eq_firstForecast_on_agreement_internal hOrd hRun m) p (kappaOf ϰ)
  refine ⟨hParts' hParts, ?_⟩
  filter_upwards [hAbs', hExc', hBounds] with x hA hX h
  exact ⟨hA.trans_le h.1, hX.trans_le h.2⟩

end RunAssembly

section Parameters

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (#98; H). The fixed-history centered bounds and rare-error moments
give the conditional excess estimate for the realized first forecast. -/
theorem firstFluctuationGoal_of_fixed_rows_and_rareErrors (S : YMHSetting n 𝔤 V)
    (hF : rareErrorsGoal.{uLaw, _, _} S)
    (hJ : ForModifiedRuns.{uLaw} S (ℝ → ℕ → ℝ)
      fun _ _ _ C _ _ {_ _ _ δ _ _} [_] _ D k R P W =>
        (∀ p, 0 < C δ p) ∧ FirstFluctuationFixedAt D k R P W (C δ)) :
    firstFluctuationGoal.{uLaw, _, _} S := by
  classical
  have hE := unrestrictedForecastGoal_internal_thm.{uLaw, _, _} S
  unfold firstFluctuationGoal ForModifiedRuns
  unfold unrestrictedForecastGoal ForModifiedRuns at hE
  unfold rareErrorsGoal ForModifiedRuns at hF
  unfold ForModifiedRuns at hJ
  intro χ hχ
  filter_upwards [hE χ hχ, hF χ hχ, hJ χ hχ] with C₀ hE hF hJ
  filter_upwards [hE, hF, hJ] with γ₀ hE hF hJ
  filter_upwards [hE, hF, hJ] with γ₁ hE hF hJ
  filter_upwards [hE, hF, hJ] with a hE hF hJ
  filter_upwards [hE, hF, hJ, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)]
    with ϰ hE hF hJ hϰ
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκ₁ : kappaOf ϰ ≤ 1 / 2 :=
    (pow_le_of_le_one hϰ.1.le (hϰ.2.le.trans (by norm_num))
      (by decide : (64 : ℕ) ≠ 0)).trans hϰ.2.le
  choose q hq using fun p : ℕ => firstFluctuation_choose_order p hκ
  obtain ⟨cE, rE, hcE, hrE, hE⟩ := hE
  obtain ⟨cF, rF, hcF, hrF, hF⟩ := hF
  obtain ⟨cJ, rJ, hcJ, hrJ, hJ⟩ := hJ
  refine ⟨min cE (min cF cJ), min rE (min rF rJ), lt_min hcE (lt_min hcF hcJ),
    lt_min hrE (lt_min hrF hrJ), ?_⟩
  intro c hc r hr Krough hKrough
  have hc' : c ≤ cE ∧ c ≤ cF ∧ c ≤ cJ := by simpa only [le_min_iff] using hc.2
  have hr' : r ≤ rE ∧ r ≤ rF ∧ r ≤ rJ := by simpa only [le_min_iff] using hr.2
  obtain ⟨KE, hKE, hE⟩ := hE c ⟨hc.1, hc'.1⟩ r ⟨hr.1, hr'.1⟩ Krough hKrough
  obtain ⟨KF, hKF, hF⟩ := hF c ⟨hc.1, hc'.2.1⟩ r ⟨hr.1, hr'.2.1⟩ Krough hKrough
  obtain ⟨KJ, hKJ, hJ⟩ := hJ c ⟨hc.1, hc'.2.2⟩ r ⟨hr.1, hr'.2.2⟩ Krough hKrough
  refine ⟨max KE (max KF KJ), hKE.trans_le (le_max_left _ _), ?_⟩
  intro Kmid hKmid
  have hKm : KE ≤ Kmid ∧ KF ≤ Kmid ∧ KJ ≤ Kmid := by
    simpa only [max_le_iff] using hKmid
  obtain ⟨eE, heE, hE⟩ := hE Kmid hKm.1
  obtain ⟨eF, heF, hF⟩ := hF Kmid hKm.2.1
  obtain ⟨eJ, heJ, hJ⟩ := hJ Kmid hKm.2.2
  refine ⟨min eE (min eF eJ), ⟨lt_min heE.1 (lt_min heF.1 heJ.1),
    (min_le_left _ _).trans heE.2⟩, ?_⟩
  intro ε hε
  have he : ε ≤ eE ∧ ε ≤ eF ∧ ε ≤ eJ := by simpa only [le_min_iff] using hε.2
  obtain ⟨CE, hCE, hE⟩ := hE ε ⟨hε.1, he.1⟩
  obtain ⟨CF, hCF, hF⟩ := hF ε ⟨hε.1, he.2.1⟩
  obtain ⟨CJ, hCJ, hJ⟩ := hJ ε ⟨hε.1, he.2.2⟩
  refine ⟨max CE (max CF CJ), hCE.trans_le (le_max_left _ _), ?_⟩
  intro Cchange hChange
  have hC : CE ≤ Cchange ∧ CF ≤ Cchange ∧ CJ ≤ Cchange := by
    simpa only [max_le_iff] using hChange
  obtain ⟨δE, hδE, BE, hE⟩ := hE Cchange hC.1
  obtain ⟨δF, hδF, BF, hF⟩ := hF Cchange hC.2.1
  obtain ⟨δJ, hδJ, BJ, hJ⟩ := hJ Cchange hC.2.2
  intro k
  refine ⟨min δE (min δF δJ), lt_min hδE (lt_min hδF hδJ),
    fun δ p => (2 : ℝ) ^ (p : ℝ) * (BJ δ p + (2 : ℝ) ^ ((q p : ℝ) - p) * BJ δ (q p) +
      (2 : ℝ) ^ (p : ℝ) * (BF δ 1 p + BF δ 1 p)), ?_⟩
  intro ρ hρ δ hδ D E hOrd Ω mΩ P hP 𝓕 hRC W hW hNull L₀ hL₀ z hz hA hH R hRun
  have hd : δ ≤ δE ∧ δ ≤ δF ∧ δ ≤ δJ := by simpa only [le_min_iff] using hδ.2
  have hε₁ : ε ≤ 1 := (he.1.trans heE.2).trans (by norm_num)
  have hBoundE := hE ρ hρ δ ⟨hδ.1, hd.1⟩ D E hOrd P 𝓕 W hW hNull L₀ hL₀ z hz hA hH R hRun
  have hBoundF := hF ρ hρ δ ⟨hδ.1, hd.2.1⟩ D E hOrd P 𝓕 W hW hNull L₀ hL₀ z hz hA hH R hRun
  obtain ⟨hBJ, hBoundJ⟩ := hJ ρ hρ δ ⟨hδ.1, hd.2.2⟩ D E hOrd P 𝓕 W hW hNull
    L₀ hL₀ z hz hA hH R hRun
  exact firstFluctuation_at_of_fixed_rows hOrd hRun hW hε.1 hε₁ hδ.1 hκ₁ hBJ hBoundE hBoundF
    q hq hBoundJ

end Parameters

section FixedCarrier

open scoped ContDiff NNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}
  {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Kern" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

/-- Internal (#98; H). Centering costs at most twice the absolute moment norm. -/
theorem firstFluctuation_center_real {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f P) {p : ℝ} (hp : 1 ≤ p) {D : ℝ≥0∞} (hD : D ≠ ⊤)
    (hLp : eLpNorm f (ENNReal.ofReal p) P ≤ D) :
    Integrable f P ∧ eLpNorm (fun x => f x - ∫ y, f y ∂P) (ENNReal.ofReal p) P ≤ D + D := by
  have hp' : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have h₁ : eLpNorm f 1 P ≤ D := (eLpNorm_le_eLpNorm_of_exponent_le hp').trans hLp
  have hMem : MemLp f 1 P := h₁.trans_lt (lt_top_iff_ne_top.2 hD)
  have hInt : Integrable f P := memLp_one_iff_integrable.mp hMem
  have hMean : ‖∫ y, f y ∂P‖ₑ ≤ D :=
    (enorm_integral_le_lintegral_enorm _).trans
      ((eLpNorm_one_eq_lintegral_enorm hf).symm.le.trans h₁)
  refine ⟨hInt, (eLpNorm_sub_le (f := f) (g := fun _ => ∫ y, f y ∂P) hp').trans ?_⟩
  rw [eLpNorm_const _ ((zero_lt_one.trans_le hp').ne') (IsProbabilityMeasure.ne_zero P),
    measure_univ, ENNReal.one_rpow, mul_one]
  exact add_le_add hLp hMean

private theorem firstFluctuation_aeIntegral {f : Torus2 × Ω → ℝ}
    (hf : AEStronglyMeasurable f ((volume : Measure Torus2).prod P)) :
    AEStronglyMeasurable (fun x => ∫ y, f (y, x)) P :=
  (hf.comp_quasiMeasurePreserving (Measure.measurePreserving_swap (μ := P)
    (ν := (volume : Measure Torus2))).quasiMeasurePreserving).integral_prod_right'

/-- Internal (#98; H). Centering the absolute Higgs pairing costs at most
twice its uncentered window moment. -/
theorem firstFluctuation_centered_scalar (S : YMHSetting n 𝔤 V) :
    ∃ C > (0 : ℝ),
    ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {𝓕 : Filtration ℝ≥0 mΩ}
    {Wh : Ω → ℝ → TestDual V} (_hW : IsCylindricalWiener 𝓕 P Wh)
    {s T t κ p K : ℝ} {B Bm : ℝ → Torus2 → Conn} {pm Pg : Kern V}
    {φ₀ : Torus2 → V} {φ : ℝ → Torus2 → V} {U : Torus2 × Ω → V}
    (_hs : 0 ≤ s) (_hsT : s < T) (_hTt : T < t) (_ht : t ≤ s + 2)
    (_hBm : IsYMFlowOn S (Ioc s T) Bm) (_hSame : ∀ r ∈ Ioo s T, Bm r = B r)
    (_hB : IsYMFlowOn S (Icc T (s + 2)) B)
    (_hpm : IsCovHeatKernel (higgsAct S) (T - s) (fun τ => Bm (s + τ)) pm)
    (_hκ : 0 < κ) (_hκ₁ : κ < 1 / 2)
    (_hProp : ∀ r ∈ Ioo s T, ∀ y v, ∃ u₀ : TestDual V,
      IsRepresentedBy u₀ (fun z => pm (r - s) y (T - s) z v) ∧
      IsCovHeatPropagation (higgsAct S) κ (s + 2 - T) (fun τ => B (T + τ)) u₀
        (fun τ x => Pg r y (T + τ) x v))
    (_hφ₀ : ContDiff ℝ (⊤ : ℕ∞) (φ₀ ∘ torusProj))
    (_hφ : ∃ u₀ : TestDual V, IsRepresentedBy u₀ φ₀ ∧
      IsCovHeatPropagation (higgsAct S) κ (s + 2 - T) (fun τ => B (T + τ)) u₀ φ)
    (_hU : AEStronglyMeasurable U ((volume : Measure Torus2).prod P))
    (_hlim : ∀ x, Tendsto (fun r : ℝ × ℝ => eLpNorm (fun sample =>
      noisePathIntegral (Wh sample) (fun r y => Pg r y t x) r.1 r.2 - U (x, sample)) 2 P)
      (𝓝[>] s ×ˢ 𝓝[<] T) (𝓝 0)) (_hp : 2 ≤ p) (_hK : 0 ≤ K),
    let X (sample : Ω) := ∫ x, ‖φ (t - T) x‖ ^ 2 * inner ℝ (φ (t - T) x) (U (x, sample))
    let f (sample : Ω) := K * |X sample|
    Integrable f P ∧
      eLpNorm (fun sample => f sample - ∫ y, f y ∂P) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (2 * K * (C * p ^ (1 / 2 : ℝ) * (T - s) ^ (1 / 2 : ℝ))) *
          eLpNorm (φ (t - T)) 6 volume ^ 3 := by
  obtain ⟨C₀, hMoment⟩ := Section10Draft.phi_cross_term_estimate S
  let C := max 1 C₀
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro Ω mΩ P inst 𝓕 Wh hW s T t κ p K B Bm pm Pg φ₀ φ U
    hs hsT hTt ht hBm hSame hB hpm hκ hκ₁ hProp hφ₀ hφ hU hlim hp hK X f
  obtain ⟨_, hMom⟩ := hMoment hW hs hsT hTt ht hBm hSame hB hpm hκ hκ₁ hProp hφ₀ hφ hU hlim hp
  have hφc : Continuous (φ (t - T)) := by
    obtain ⟨u₀, _, hφ⟩ := hφ
    exact continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hφ.1.1
        (show t - T ∈ Ioc 0 (s + 2 - T) from ⟨sub_pos.mpr hTt, sub_le_sub_right ht _⟩)).continuous
  have hφfin : eLpNorm (φ (t - T)) 6 volume ≠ ⊤ :=
    (hφc.memLp_of_hasCompactSupport (.of_compactSpace _)).eLpNorm_ne_top
  let ψ (x : Torus2) := ‖φ (t - T) x‖ ^ 2 • φ (t - T) x
  have hψ : Continuous ψ := (hφc.norm.pow 2).smul hφc
  have hX : AEStronglyMeasurable X P := by
    have hf : AEStronglyMeasurable (fun z : Torus2 × Ω => ψ z.1)
        ((volume : Measure Torus2).prod P) :=
      hψ.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    simpa only [X, ψ, real_inner_smul_left] using firstFluctuation_aeIntegral
      (hf.inner (𝕜 := ℝ) hU)
  let D := ENNReal.ofReal (C * p ^ (1 / 2 : ℝ) * (T - s) ^ (1 / 2 : ℝ)) *
    eLpNorm (φ (t - T)) 6 volume ^ (3 : ℕ)
  have hD : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hφfin)
  have hf : AEStronglyMeasurable f P := hX.norm.const_mul K
  have hNorm : eLpNorm f (ENNReal.ofReal p) P ≤ ENNReal.ofReal K * D := by
    change eLpNorm (K • fun sample => ‖X sample‖) (ENNReal.ofReal p) P ≤ _
    rw [eLpNorm_const_smul, eLpNorm_norm X hX, ← ofReal_norm,
      Real.norm_of_nonneg hK]
    apply mul_le_mul_right
    refine hMom.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    gcongr
    exact le_max_right _ _
  obtain ⟨hInt, hi⟩ := firstFluctuation_center_real hf (by linarith)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD) hNorm
  refine ⟨hInt, hi.trans_eq ?_⟩
  dsimp only [D]
  rw [← two_mul, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hK)]

/-- Internal (#98; H). Center the full curl square, the curvature–curl pairing
and the curvature–bracket pairing on one fixed connection window. -/
theorem firstFluctuation_centered_connection (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ C > (0 : ℝ),
    ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Conn}
      (_hW : IsCylindricalWiener 𝓕 P W)
    {s T t κ p : ℝ} {B Bm : ℝ → Torus2 → Conn} {qm Q : Kern Conn}
    {K : Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn}
    {D : Fin 2 → Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn}
    {U L : Torus2 × Ω → Conn} {G : Fin 2 → Torus2 × Ω → Conn},
    0 ≤ s → s < T → T < t → t ≤ s + 2 →
    IsYMFlowOn S (Ioc s T) Bm → (∀ r ∈ Ioo s T, Bm r = B r) →
    IsYMFlowOn S (Icc T (s + 2)) B →
    twoFormL1LinfNorm (fun r => curvature S (B r)) s t ≠ ⊤ →
    IsCovHeatKernelCurv S S.bracket (T - s) (fun τ => Bm (s + τ)) qm →
    0 < κ → κ < 1 / 2 →
    (∀ r ∈ Ioo s T, ∀ y v, ∃ u₀ : TestDual Conn,
      IsRepresentedBy u₀ (fun z => qm (r - s) y (T - s) z v) ∧
      IsCovHeatPropagationCurv S S.bracket κ (s + 2 - T) (fun τ => B (T + τ)) u₀
        (fun τ x => Q r y (T + τ) x v)) →
    (∀ x, ∀ r ∈ Ioo s T, ∀ y v,
      K x r y v 0 = covariantCurl S (B t) (fun x' => Q r y t x' v) x ∧
      K x r y v 1 = -covCodiff S.bracket (B t) (fun x' => Q r y t x' v) x) →
    (∀ k x, ∀ r ∈ Ioo s T, ∀ y v i,
      D k x r y v i = covD S.bracket (B t) k (fun x' => Q r y t x' v i) x) →
    AEStronglyMeasurable U ((volume : Measure Torus2).prod P) →
    AEStronglyMeasurable L ((volume : Measure Torus2).prod P) →
    (∀ k, AEStronglyMeasurable (G k) ((volume : Measure Torus2).prod P)) →
    (∀ x, Tendsto (fun r : ℝ × ℝ => eLpNorm (fun sample =>
      noisePathIntegral (W sample) (fun r y => Q r y t x) r.1 r.2 - U (x, sample)) 2 P)
      (𝓝[>] s ×ˢ 𝓝[<] T) (𝓝 0)) →
    (∀ x, Tendsto (fun r : ℝ × ℝ => eLpNorm (fun sample =>
      noisePathIntegral (W sample) (K x) r.1 r.2 - L (x, sample)) 2 P)
      (𝓝[>] s ×ˢ 𝓝[<] T) (𝓝 0)) →
    (∀ k x, Tendsto (fun r : ℝ × ℝ => eLpNorm (fun sample =>
      noisePathIntegral (W sample) (D k x) r.1 r.2 - G k (x, sample)) 2 P)
      (𝓝[>] s ×ˢ 𝓝[<] T) (𝓝 0)) →
    2 ≤ p →
    let F x := curvature S (B t) x 0 1
    let J k j (sample : Ω) := ∫ x, inner ℝ (F x) (G k (x, sample) j)
    let X (sample : Ω) := ∫ x, ‖L (x, sample) 0‖ ^ 2
    let Y (sample : Ω) := J 0 1 sample - J 1 0 sample
    let Z (sample : Ω) := ∫ x, inner ℝ (F x) (S.bracket (U (x, sample) 0) (U (x, sample) 1))
    let cent (f : Ω → ℝ) (sample : Ω) := f sample - ∫ y, f y ∂P
    let H := fun r => curvature S (B r)
    let w := ENNReal.ofReal (C * p * (T - s) ^ (1 / 2 : ℝ))
    Integrable X P ∧ Integrable Y P ∧ Integrable Z P ∧
      eLpNorm (cent X) (ENNReal.ofReal p) P ≤
        w * (ENNReal.ofReal (t - T)⁻¹ * gronwallFactor (2 * C₀) H s t *
          (1 + curvNorm S B H T t 1) ^ 2) ∧
      eLpNorm (cent Y) (ENNReal.ofReal p) P ≤
        w * (gronwallFactor C₀ H s t *
          (∫⁻ x, ∑ i : Fin 2, ENNReal.ofReal
            (twoFormNorm (covDTwoForm S.bracket (B t) i (curvature S (B t)) x)) ^ 2) ^
            (1 / 2 : ℝ)) ∧
      eLpNorm (cent Z) (ENNReal.ofReal p) P ≤
        w * (gronwallFactor (2 * C₀) H s t * eLpNorm F ⊤ volume) := by
  filter_upwards [Section10Draft.centered_curl_square_fluctuations S,
    Section10Draft.cross_term_expansion S, Section10Draft.decay_mechanism_fluctuations S]
    with C₀ hCurl hCross hBracket
  obtain ⟨C₁, hCurl⟩ := hCurl
  obtain ⟨C₂, hCross⟩ := hCross
  obtain ⟨C₃, hBracket⟩ := hBracket
  let C := 1 + max 0 C₁ + 4 * max 0 C₂ + max 0 C₃
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro Ω mΩ P inst 𝓕 W hW s T t κ p B Bm qm Q K D U L G hs hsT hTt ht hBm hSame hB hfin hqm
    hκ hκ₁ hProp hK hD hU hL hG hlim hlimL hlimG hp F J X Y Z cent H w
  have hAt := contDiff_torusLift_slice hB.1 (show t ∈ Icc T (s + 2) from ⟨hTt.le, ht⟩)
  have hF : Continuous F := continuous_of_continuous_comp_torusProj
    (contDiff_curvature S (m := 0) (hAt.of_le (by simp)) 0 1).continuous
  have hFtop : MemLp F ⊤ volume :=
    hF.memLp_of_hasCompactSupport (.of_compactSpace _)
  obtain ⟨_, hX, hXB⟩ := hCurl hW hs hsT hTt ht hBm hSame hB hfin hqm hκ hκ₁ hProp
    hK hL hlimL hp
  obtain ⟨_, hZ, hZB⟩ := hBracket hW hs hsT hTt ht hBm hSame hB hfin hqm hκ hκ₁ hProp
    hFtop hU hlim hp
  let N := (∫⁻ x, ∑ i : Fin 2, ENNReal.ofReal
    (twoFormNorm (covDTwoForm S.bracket (B t) i (curvature S (B t)) x)) ^ 2) ^
    (1 / 2 : ℝ)
  let A := ENNReal.ofReal (C₂ * p ^ (1 / 2 : ℝ) * (T - s) ^ (1 / 2 : ℝ)) *
    gronwallFactor C₀ H s t * N
  have hp₁ : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hJm (k j : Fin 2) : AEStronglyMeasurable (J k j) P := by
    have hF' : AEStronglyMeasurable (fun z : Torus2 × Ω => F z.1)
        ((volume : Measure Torus2).prod P) :=
      hF.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hU' := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).continuous.comp_aestronglyMeasurable
      (hG k)
    exact firstFluctuation_aeIntegral (hF'.inner (𝕜 := ℝ) hU')
  have hJB (k j : Fin 2) : eLpNorm (J k j) (ENNReal.ofReal p) P ≤ A :=
    (hCross k j hW hs hsT hTt ht hBm hSame hB hfin hqm hκ hκ₁ hProp (hD k)
      (hG k) (hlimG k) hp).2
  have hNfin : N ≠ ⊤ := by
    have hc (i : Fin 2) : Continuous (fun x =>
        twoFormNorm (covDTwoForm S.bracket (B t) i (curvature S (B t)) x)) := by
      refine continuous_twoFormNorm.comp ?_
      exact continuous_pi fun j => continuous_pi fun k =>
        continuous_covD_bracket S (hAt.of_le (by simp))
          (contDiff_curvature S (m := 1) (hAt.of_le (by simp)) j k) i
    have hSum : Integrable (fun x => ∑ i : Fin 2,
        twoFormNorm (covDTwoForm S.bracket (B t) i (curvature S (B t)) x) ^ 2) volume :=
      (continuous_finsetSum _ fun i _ => (hc i).pow 2).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    dsimp only [N]
    apply ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    refine ne_top_of_le_ne_top hSum.2.ne (lintegral_mono fun x => ?_)
    have hn (i : Fin 2) : 0 ≤
        twoFormNorm (covDTwoForm S.bracket (B t) i (curvature S (B t)) x) := by
      unfold twoFormNorm
      exact Real.sqrt_nonneg _
    simp only [Fin.sum_univ_two]
    rw [← ENNReal.ofReal_pow (hn 0),
      ← ENNReal.ofReal_pow (hn 1), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ofReal_norm, Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
      rw [gronwallFactor, ennrealExpMul, ite_eq_right hfin]
      exact ENNReal.ofReal_ne_top)) hNfin
  have hYB : eLpNorm Y (ENNReal.ofReal p) P ≤ A + A :=
    (eLpNorm_sub_le hp₁).trans (add_le_add (hJB 0 1) (hJB 1 0))
  obtain ⟨hY, hYB⟩ := firstFluctuation_center_real ((hJm 0 1).sub (hJm 1 0))
    (by linarith) (ENNReal.add_ne_top.mpr ⟨hA, hA⟩) hYB
  have hS := Real.rpow_nonneg (sub_nonneg.mpr hsT.le) (1 / 2)
  have hC₁ : C₁ ≤ C := by
    dsimp only [C]
    linarith [le_max_left 0 C₂, le_max_left 0 C₃, le_max_right 0 C₁]
  have hC₃ : C₃ ≤ C := by
    dsimp only [C]
    linarith [le_max_left 0 C₁, le_max_left 0 C₂, le_max_right 0 C₃]
  have hq : ∀ {c : ℝ}, c ≤ C → ENNReal.ofReal (c * p * (T - s) ^ (1 / 2 : ℝ)) ≤ w :=
    fun hc => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by linarith)) hS)
  refine ⟨hX, hY, hZ, hXB.trans ?_, hYB.trans ?_, hZB.trans ?_⟩
  · have h := hq hC₁
    rw [ENNReal.ofReal_mul' (inv_nonneg.mpr (sub_nonneg.mpr hTt.le))]
    simpa only [mul_assoc] using mul_le_mul_left h
      (ENNReal.ofReal (t - T)⁻¹ * (gronwallFactor (2 * C₀) H s t *
        (1 + curvNorm S B H T t 1) ^ 2))
  · have h₀ : 0 ≤ max 0 C₂ := le_max_left _ _
    have hpp : p ^ (1 / 2 : ℝ) ≤ p :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ p)
        (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
    have hcap : 4 * (C₂ * p ^ (1 / 2 : ℝ) * (T - s) ^ (1 / 2 : ℝ)) ≤
        C * p * (T - s) ^ (1 / 2 : ℝ) := calc
      _ ≤ 4 * (max 0 C₂ * p * (T - s) ^ (1 / 2 : ℝ)) := by
        gcongr
        exact le_max_right _ _
      _ ≤ _ := by
        rw [show 4 * (max 0 C₂ * p * (T - s) ^ (1 / 2 : ℝ)) =
          (4 * max 0 C₂) * p * (T - s) ^ (1 / 2 : ℝ) by ring]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by linarith)) hS
        dsimp only [C]
        linarith [le_max_left 0 C₁, le_max_left 0 C₃]
    rw [← two_mul, ← two_mul, ← mul_assoc, show (2 : ℝ≥0∞) * 2 = 4 by norm_num]
    dsimp only [A]
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), mul_assoc, mul_assoc]
    simpa only [w, N, mul_assoc] using
      mul_le_mul_left (ENNReal.ofReal_le_ofReal hcap) (gronwallFactor C₀ H s t * N)
  · simpa only [mul_assoc] using mul_le_mul_left (hq hC₃)
      (gronwallFactor (2 * C₀) H s t * eLpNorm F ⊤ volume)

end FixedCarrier

/-- Internal (#98; H). The adjacent-time comparison turns the connection window
factor and curvature losses into the centered forecast scale. -/
theorem firstFluctuation_connection_time_budget {s T t J α κ : ℝ}
    (hT : T ∈ Ioc 0 1) (ht : t ∈ Ioc 0 1) (hs : 0 ≤ s) (hsT : s ≤ T)
    (hJ : 0 ≤ J) (hAdj : T ≤ J * t ^ (1 / 10 : ℝ))
    (hα : α ≤ 1 / 1000) (hκ : κ ≤ 1 / 1000) :
    (T - s) ^ (1 / 2 : ℝ) * T ^ (-2 * α) * t ^ (-1 - 3 * α) ≤
      J ^ (1 / 4 : ℝ) * t ^ (-1 + 2 * κ) := by
  have hPow (x : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ t ^ (1 / 10 : ℝ)) :
      (x * t ^ (1 / 10 : ℝ)) ^ (1 / 4 : ℝ) = x ^ (1 / 4 : ℝ) * t ^ (1 / 40 : ℝ) := by
    rw [Real.mul_rpow hx hy, ← Real.rpow_mul ht.1.le]
    norm_num
  calc
    _ ≤ T ^ (1 / 2 : ℝ) * T ^ (-2 * α) * t ^ (-1 - 3 * α) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (sub_nonneg.mpr hsT) (sub_le_self _ hs) (by norm_num))
        (Real.rpow_nonneg hT.1.le _)) (Real.rpow_nonneg ht.1.le _)
    _ ≤ T ^ (1 / 4 : ℝ) * t ^ (-1 - 3 * α) := by
      rw [← Real.rpow_add hT.1]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hT.1 hT.2 (by linarith))
        (Real.rpow_nonneg ht.1.le _)
    _ ≤ (J ^ (1 / 4 : ℝ) * t ^ (1 / 40 : ℝ)) * t ^ (-1 - 3 * α) := by
      refine mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow hT.1.le hAdj (by norm_num)).trans_eq
        (hPow J hJ (Real.rpow_nonneg ht.1.le _))) (Real.rpow_nonneg ht.1.le _)
    _ ≤ _ := by
      rw [mul_assoc, ← Real.rpow_add ht.1]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith))
        (Real.rpow_nonneg hJ _)

/-- Internal (#98; H). Combine the four centered rows with their coefficients in
the first forecast and lower the moment order if needed. -/
theorem firstFluctuation_sum_moment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f g h i : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) (hh : Integrable h P) (hi : Integrable i P)
    {p : ℕ} (hp : 0 < p) {q : ℝ} (hpq : (p : ℝ) ≤ q) {X G H I : ℝ} {w : ℝ}
    (hX : 0 ≤ X) (hG : 0 ≤ G) (hH : 0 ≤ H) (hI : 0 ≤ I) (hw : 0 ≤ w)
    (hf' : eLpNorm (fun x => f x - ∫ y, f y ∂P) (ENNReal.ofReal q) P ≤ ENNReal.ofReal (X * w))
    (hg' : eLpNorm (fun x => g x - ∫ y, g y ∂P) (ENNReal.ofReal q) P ≤ ENNReal.ofReal (G * w))
    (hh' : eLpNorm (fun x => h x - ∫ y, h y ∂P) (ENNReal.ofReal q) P ≤ ENNReal.ofReal (H * w))
    (hi' : eLpNorm (fun x => i x - ∫ y, i y ∂P) (ENNReal.ofReal q) P ≤ ENNReal.ofReal (I * w)) :
    let F (x : Ω) := f x + 2 * g x + 2 * h x + i x
    Integrable F P ∧ (∫⁻ x, absMomentIntegrand (p : ℝ) (fun x => F x - ∫ y, F y ∂P) x ∂P)
      ≤ ENNReal.ofReal ((X + 2 * G + 2 * H + I) ^ (p : ℝ) * w ^ (p : ℝ)) := by
  intro F
  let c (f : Ω → ℝ) (x : Ω) := f x - ∫ y, f y ∂P
  have hP₁ : 1 ≤ ENNReal.ofReal (p : ℝ) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hp)
  have hpq' := ENNReal.ofReal_le_ofReal hpq
  have hF : Integrable F P := ((hf.add (hg.const_mul 2)).add (hh.const_mul 2)).add hi
  have hInt : (∫ y, F y ∂P) = (∫ y, f y ∂P) + 2 * (∫ y, g y ∂P) +
      2 * (∫ y, h y ∂P) + ∫ y, i y ∂P := by
    change (∫ y, (f + (fun x => 2 * g x) + (fun x => 2 * h x)) y + i y ∂P) = _
    rw [integral_add ((hf.add (hg.const_mul 2)).add (hh.const_mul 2)) hi]
    change (∫ y, (f + (fun x => 2 * g x)) y + 2 * h y ∂P) + (∫ y, i y ∂P) = _
    rw [integral_add (hf.add (hg.const_mul 2)) (hh.const_mul 2)]
    change (∫ y, f y + 2 * g y ∂P) + (∫ y, 2 * h y ∂P) + (∫ y, i y ∂P) = _
    rw [integral_add hf (hg.const_mul 2), integral_const_mul, integral_const_mul]
  have hcent : c F = c f + (2 : ℝ) • c g + (2 : ℝ) • c h + c i := by
    funext x
    dsimp only [c, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hInt]
    dsimp only [F]
    ring
  have hSum : eLpNorm (c F) (ENNReal.ofReal (p : ℝ)) P ≤
      ENNReal.ofReal ((X + 2 * G + 2 * H + I) * w) := by
    rw [hcent]
    refine (eLpNorm_add_le hP₁).trans
      (add_le_add ((eLpNorm_add_le hP₁).trans (add_le_add (eLpNorm_add_le hP₁) le_rfl)) le_rfl)
      |>.trans ?_
    rw [eLpNorm_const_smul, eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by norm_num)]
    have hh (f : Ω → ℝ) := eLpNorm_le_eLpNorm_of_exponent_le (f := c f) (μ := P) hpq'
    refine (add_le_add (add_le_add (add_le_add ((hh f).trans hf')
      (mul_le_mul_right ((hh g).trans hg') _)) (mul_le_mul_right ((hh h).trans hh') _))
      ((hh i).trans hi')).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [← ENNReal.ofReal_add (by positivity : 0 ≤ X * w) (by positivity : 0 ≤ 2 * (G * w)),
      ← ENNReal.ofReal_add (by positivity : 0 ≤ X * w + 2 * (G * w))
        (by positivity : 0 ≤ 2 * (H * w)), ← ENNReal.ofReal_add
        (by positivity : 0 ≤ X * w + 2 * (G * w) + 2 * (H * w))
        (by positivity : 0 ≤ I * w)]
    congr 1
    ring
  refine ⟨hF, ?_⟩
  have he : ENNReal.ofReal (p : ℝ) = (p : ℝ≥0∞) := by simp
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp
  have hs := ENNReal.rpow_le_rpow hSum hp₀.le
  rw [he, ← ENNReal.coe_natCast] at hs
  have hs' := eLpNorm_nnreal_pow_eq_lintegral (f := c F) (p := (p : ℝ≥0))
    (by exact_mod_cast hp.ne') (hF.aestronglyMeasurable.sub aestronglyMeasurable_const)
  rw [NNReal.coe_natCast] at hs'
  rw [hs', ENNReal.ofReal_rpow_of_nonneg (by positivity) hp₀.le,
    Real.mul_rpow (by positivity) hw] at hs
  simpa only [absMomentIntegrand, ← ofReal_norm, Real.norm_eq_abs] using hs

end YangMillsGlobal.Modified
