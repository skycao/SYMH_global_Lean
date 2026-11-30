/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Heat.CovariantRegularity

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Heat.CurvatureMidpointRestart
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison

/-! # Curvature-norm transfer under the rough restart errors

Internal comparison for the rough flow used at TeX L13412–L13421. -/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- General nonnegative power integral over `Ioc 0 T`. -/
private theorem lintegral_Ioc_ofReal_rpow {β T : ℝ} (hβ : -1 < β) (hT : 0 < T) :
    ∫⁻ t in Ioc 0 T, ENNReal.ofReal (t ^ β) = ENNReal.ofReal (T ^ (β + 1) / (β + 1)) := by
  have hint : IntegrableOn (fun t : ℝ => t ^ β) (Ioc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1
      (intervalIntegral.intervalIntegrable_rpow' hβ)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] fun t : ℝ => t ^ β :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => Real.rpow_nonneg ht.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hT.le,
    integral_rpow (Or.inl hβ), Real.zero_rpow (by linarith : (0 : ℝ) < β + 1).ne', sub_zero]

private theorem ennreal_rpow_half_le {X Y : ℝ≥0∞} (h : X ≤ Y ^ 2) : X ^ (1 / 2 : ℝ) ≤ Y :=
  calc X ^ (1 / 2 : ℝ) ≤ (Y ^ 2) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h (by norm_num)
    _ = Y := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num

/-- Weight times error collapses to one power of `t` (for `t > 0`). -/
private theorem ofReal_weight_mul_err {t : ℝ} (ht : 0 < t) (c β b : ℝ) :
    ENNReal.ofReal (t ^ c) * ENNReal.ofReal (b * t ^ β) = ENNReal.ofReal (b * t ^ (c + β)) := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), Real.rpow_add ht]
  congr 1
  ring

/-- `L¹` error integral (weight exponent `0`). -/
private theorem lintegral_err_L1_le {κ T a K : ℝ} (hκ : κ < 1 / 2) (hT : 0 < T)
    (ha : 0 ≤ a) (hK : 0 ≤ K) :
    ∫⁻ t in Ioc 0 T, ENNReal.ofReal (t ^ (0 : ℝ)) *
        ENNReal.ofReal (a * K * t ^ (-((1 + κ) / 2))) ≤
      ENNReal.ofReal (4 * a * K * T ^ ((1 - κ) / 2)) := by
  have haK : 0 ≤ a * K := mul_nonneg ha hK
  have hβ : (-1 : ℝ) < -((1 + κ) / 2) := by linarith [hκ]
  have hs : (-((1 + κ) / 2)) + 1 = (1 - κ) / 2 := by ring
  have hs0 : (1 / 4 : ℝ) ≤ (1 - κ) / 2 := by linarith
  have hspos : (0 : ℝ) < (1 - κ) / 2 := by linarith
  calc ∫⁻ t in Ioc 0 T, ENNReal.ofReal (t ^ (0 : ℝ)) *
          ENNReal.ofReal (a * K * t ^ (-((1 + κ) / 2)))
      = ∫⁻ t in Ioc 0 T, ENNReal.ofReal (a * K) * ENNReal.ofReal (t ^ (-((1 + κ) / 2))) := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        rw [ofReal_weight_mul_err ht.1, zero_add, ENNReal.ofReal_mul haK]
    _ = ENNReal.ofReal (a * K) * ∫⁻ t in Ioc 0 T, ENNReal.ofReal (t ^ (-((1 + κ) / 2))) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (a * K * (T ^ ((1 - κ) / 2) / ((1 - κ) / 2))) := by
        rw [lintegral_Ioc_ofReal_rpow hβ hT, hs, ← ENNReal.ofReal_mul haK]
    _ ≤ ENNReal.ofReal (4 * a * K * T ^ ((1 - κ) / 2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hTs : 0 ≤ T ^ ((1 - κ) / 2) := Real.rpow_nonneg hT.le _
        have hdiv : T ^ ((1 - κ) / 2) / ((1 - κ) / 2) ≤ 4 * T ^ ((1 - κ) / 2) := by
          rw [div_le_iff₀ hspos]
          nlinarith [mul_nonneg hTs (sub_nonneg.2 hs0)]
        calc a * K * (T ^ ((1 - κ) / 2) / ((1 - κ) / 2))
            ≤ a * K * (4 * T ^ ((1 - κ) / 2)) := mul_le_mul_of_nonneg_left hdiv haK
          _ = 4 * a * K * T ^ ((1 - κ) / 2) := by ring

/-- `L²` error norm (weight exponent `1/2`). -/
private theorem lintegral_err_L2_le {κ T a K : ℝ} (hκ0 : 0 < κ) (hκ : κ < 1 / 2) (hT : 0 < T)
    (ha : 0 ≤ a) (hK : 0 ≤ K) :
    (∫⁻ t in Ioc 0 T, (ENNReal.ofReal (t ^ (1 / 2 : ℝ)) *
        ENNReal.ofReal (a * K * t ^ (-((1 + κ) / 2)))) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (2 * a * K * T ^ ((1 - κ) / 2)) := by
  have haK : 0 ≤ a * K := mul_nonneg ha hK
  have hβ : (-1 : ℝ) < -κ := by linarith
  have hspos : (0 : ℝ) < 1 - κ := by linarith
  have hexp : (1 / 2 : ℝ) + -((1 + κ) / 2) = -κ / 2 := by ring
  have hpt : ∀ t ∈ Ioc (0 : ℝ) T, (ENNReal.ofReal (t ^ (1 / 2 : ℝ)) *
      ENNReal.ofReal (a * K * t ^ (-((1 + κ) / 2)))) ^ (2 : ℝ) =
      ENNReal.ofReal ((a * K) ^ 2) * ENNReal.ofReal (t ^ (-κ)) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hsq : (t ^ (-κ / 2)) ^ 2 = t ^ (-κ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
      congr 1
      push_cast
      ring
    rw [ofReal_weight_mul_err ht0, hexp,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg haK (Real.rpow_nonneg ht0.le _)) (by norm_num),
      Real.rpow_two, mul_pow, hsq, ENNReal.ofReal_mul (sq_nonneg _)]
  have hT2 : T ^ (-κ + 1) = (T ^ ((1 - κ) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]
    congr 1
    push_cast
    ring
  refine ennreal_rpow_half_le ?_
  calc ∫⁻ t in Ioc 0 T, (ENNReal.ofReal (t ^ (1 / 2 : ℝ)) *
        ENNReal.ofReal (a * K * t ^ (-((1 + κ) / 2)))) ^ (2 : ℝ)
      = ∫⁻ t in Ioc 0 T, ENNReal.ofReal ((a * K) ^ 2) * ENNReal.ofReal (t ^ (-κ)) :=
        setLIntegral_congr_fun measurableSet_Ioc hpt
    _ = ENNReal.ofReal ((a * K) ^ 2) * ∫⁻ t in Ioc 0 T, ENNReal.ofReal (t ^ (-κ)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal ((a * K) ^ 2 * (T ^ (-κ + 1) / (-κ + 1))) := by
        rw [lintegral_Ioc_ofReal_rpow hβ hT, ← ENNReal.ofReal_mul (sq_nonneg _)]
    _ ≤ ENNReal.ofReal ((2 * a * K * T ^ ((1 - κ) / 2)) ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hT2]
        have hu : 0 ≤ (a * K) ^ 2 * (T ^ ((1 - κ) / 2)) ^ 2 := by positivity
        have hdiv : 1 / (-κ + 1) ≤ 4 := by
          rw [div_le_iff₀ (by linarith)]
          linarith
        calc (a * K) ^ 2 * ((T ^ ((1 - κ) / 2)) ^ 2 / (-κ + 1))
            = ((a * K) ^ 2 * (T ^ ((1 - κ) / 2)) ^ 2) * (1 / (-κ + 1)) := by ring
          _ ≤ ((a * K) ^ 2 * (T ^ ((1 - κ) / 2)) ^ 2) * 4 :=
              mul_le_mul_of_nonneg_left hdiv hu
          _ = (2 * a * K * T ^ ((1 - κ) / 2)) ^ 2 := by ring
    _ = ENNReal.ofReal (2 * a * K * T ^ ((1 - κ) / 2)) ^ 2 :=
        ENNReal.ofReal_pow (by positivity) 2

/-- At order zero, `curvNorm` over `Ioc` reads as one `L²` and one `L¹` summand. -/
private theorem curvNorm_zero_eq (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (G : ℝ → Torus2 → Fin 2 → Fin 2 → 𝔤) (T : ℝ) :
    curvNorm S B G 0 T 0 =
      (∫⁻ t in Ioc 0 T, (ENNReal.ofReal (t ^ (1 / 2 : ℝ)) *
          ⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (G t x))) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
        ∫⁻ t in Ioc 0 T, ENNReal.ofReal (t ^ (0 : ℝ)) *
          ⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (G t x)) := by
  have hW (c t : ℝ) : weightedTwoFormSup S B G [] c 0 t =
      ENNReal.ofReal (t ^ c) * ⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (G t x)) := by
    simp only [weightedTwoFormSup, sub_zero]
    rfl
  have h0 : covariantDerivativeWords 0 = [[]] := rfl
  rw [curvNorm_eq_Ioc, Finset.sum_range_one, h0]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_zero,
    zero_add, zero_div, hW]

/-- A pointwise error `a K t^{-(1+κ)/2}` adds at most `ofReal (6 a K T^{(1-κ)/2})`
to the order-zero curvature norm. -/
private theorem curvNorm_zero_le_add_of_pointwise (S : YMHSetting n 𝔤 V)
    (B₁ B₂ : ℝ → Torus2 → OneFormVal 𝔤) (G₁ G₂ : ℝ → Torus2 → Fin 2 → Fin 2 → 𝔤)
    {κ T a K : ℝ} (hκ0 : 0 < κ) (hκ : κ < 1 / 2) (hT : 0 < T) (ha : 0 ≤ a) (hK : 0 ≤ K)
    (hpt : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2, twoFormNorm (G₁ t x) ≤
      twoFormNorm (G₂ t x) + a * K * t ^ (-((1 + κ) / 2)))
    (hm : AEMeasurable (fun t : ℝ => ⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (G₂ t x)))
      (volume.restrict (Ioc 0 T))) :
    curvNorm S B₁ G₁ 0 T 0 ≤
      curvNorm S B₂ G₂ 0 T 0 + ENNReal.ofReal (6 * a * K * T ^ ((1 - κ) / 2)) := by
  have hle : ∀ c t : ℝ, t ∈ Ioc (0 : ℝ) T →
      ENNReal.ofReal (t ^ c) * (⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (G₁ t x))) ≤
        ENNReal.ofReal (t ^ c) * (⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (G₂ t x))) +
          ENNReal.ofReal (t ^ c) * ENNReal.ofReal (a * K * t ^ (-((1 + κ) / 2))) := by
    intro c t ht
    rw [← mul_add]
    refine mul_le_mul_right ?_ _
    refine iSup_le fun x => ?_
    refine (ENNReal.ofReal_le_ofReal (hpt t ht x)).trans ?_
    refine (ENNReal.ofReal_add_le).trans ?_
    exact add_le_add (le_iSup (fun x => ENNReal.ofReal (twoFormNorm (G₂ t x))) x) le_rfl
  have hmf (c : ℝ) : AEMeasurable (fun t : ℝ => ENNReal.ofReal (t ^ c) *
      ⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (G₂ t x))) (volume.restrict (Ioc 0 T)) :=
    ((measurable_id.pow_const c).ennreal_ofReal.aemeasurable).mul hm
  have hmg (c : ℝ) : AEMeasurable (fun t : ℝ => ENNReal.ofReal (t ^ c) *
      ENNReal.ofReal (a * K * t ^ (-((1 + κ) / 2)))) (volume.restrict (Ioc 0 T)) :=
    ((measurable_id.pow_const c).ennreal_ofReal.mul
      (measurable_const.mul (measurable_id.pow_const _)).ennreal_ofReal).aemeasurable
  rw [curvNorm_zero_eq, curvNorm_zero_eq]
  -- L² summand
  have h2 : (∫⁻ t in Ioc 0 T, (ENNReal.ofReal (t ^ (1 / 2 : ℝ)) *
        ⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (G₁ t x))) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      (∫⁻ t in Ioc 0 T, (ENNReal.ofReal (t ^ (1 / 2 : ℝ)) *
        ⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (G₂ t x))) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (2 * a * K * T ^ ((1 - κ) / 2)) := by
    refine le_trans ?_ (add_le_add le_rfl (lintegral_err_L2_le hκ0 hκ hT ha hK))
    refine le_trans (ENNReal.rpow_le_rpow (setLIntegral_mono' measurableSet_Ioc fun t ht =>
      ENNReal.rpow_le_rpow (hle _ t ht) (by norm_num)) (by norm_num)) ?_
    exact ENNReal.lintegral_Lp_add_le (p := 2) (hmf (1 / 2)) (hmg (1 / 2)) (by norm_num)
  -- L¹ summand
  have h1 : ∫⁻ t in Ioc 0 T, ENNReal.ofReal (t ^ (0 : ℝ)) *
        ⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (G₁ t x)) ≤
      (∫⁻ t in Ioc 0 T, ENNReal.ofReal (t ^ (0 : ℝ)) *
        ⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (G₂ t x))) +
        ENNReal.ofReal (4 * a * K * T ^ ((1 - κ) / 2)) := by
    refine le_trans ?_ (add_le_add le_rfl (lintegral_err_L1_le hκ hT ha hK))
    refine le_trans (setLIntegral_mono' measurableSet_Ioc fun t ht => hle _ t ht) ?_
    exact (lintegral_add_left' (hmf 0) _).le
  calc _ ≤ ((∫⁻ t in Ioc 0 T, (ENNReal.ofReal (t ^ (1 / 2 : ℝ)) *
          ⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (G₂ t x))) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (2 * a * K * T ^ ((1 - κ) / 2))) +
      ((∫⁻ t in Ioc 0 T, ENNReal.ofReal (t ^ (0 : ℝ)) *
          ⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (G₂ t x))) +
        ENNReal.ofReal (4 * a * K * T ^ ((1 - κ) / 2))) := add_le_add h2 h1
    _ = _ := by
      have hSum : ENNReal.ofReal (2 * a * K * T ^ ((1 - κ) / 2)) +
          ENNReal.ofReal (4 * a * K * T ^ ((1 - κ) / 2)) =
          ENNReal.ofReal (6 * a * K * T ^ ((1 - κ) / 2)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
      rw [← hSum]
      ac_rfl

/-- The order-zero comparison for the curvature of a smooth closed slab and a
rough restart flow under the pointwise estimate of TeX L6302–6303. -/
theorem curvNorm_curvature_zero_le_add_of_pointwise_le (S : YMHSetting n 𝔤 V)
    {κ T a K : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1 / 2) (hT : 0 < T) (ha : 0 ≤ a) (hK : 0 ≤ K)
    {B B' : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    (hF : ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      ‖curvature S (B' t) x 0 1‖ ≤
        ‖curvature S (B t) x 0 1‖ + a * K * t ^ (-((1 + κ) / 2))) :
    curvNorm S B' (fun t => curvature S (B' t)) 0 T 0 ≤
      curvNorm S B (fun t => curvature S (B t)) 0 T 0 +
        ENNReal.ofReal (6 * a * K * T ^ ((1 - κ) / 2)) := by
  have hFCont : Continuous (fun q : Icc (0 : ℝ) T × Torus2 => curvature S (B q.1) q.2 0 1) :=
    continuous_torusLift_slab (f := fun t x => curvature S (B t) x 0 1)
      (Proofs.contDiffOn_curvature_torusLift S hT (m := (⊤ : ℕ∞)) (B := B)
        (by simpa using hB.1) 0 1).continuousOn
  have hWord (x : Torus2) :
      ContinuousOn (fun r => twoFormNorm
        (twoFormDerivativeWord S B (fun t => curvature S (B t)) [] r x)) (Icc 0 T) := by
    simp only [twoFormNorm_twoFormDerivativeWord_curvature, covariantDerivativeWord]
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hFCont.comp (continuous_id.prodMk continuous_const)).norm
  have hMeas := aemeasurable_weightedTwoFormSup_of_continuousOn (c := 0) (s₀ := 0) hWord
  have hMeasF : AEMeasurable (fun t : ℝ => ⨆ x : Torus2,
      ENNReal.ofReal (twoFormNorm (curvature S (B t) x))) (volume.restrict (Ioc 0 T)) := by
    simpa only [weightedTwoFormSup, twoFormNorm_twoFormDerivativeWord_curvature,
      twoFormNorm_curvature_eq_norm, covariantDerivativeWord, Real.rpow_zero, ENNReal.ofReal_one,
      one_mul] using
      hMeas.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  refine curvNorm_zero_le_add_of_pointwise S B' B _ _ hκ hκ₁ hT ha hK ?_ hMeasF
  intro t ht x
  simpa only [twoFormNorm_curvature_eq_norm] using hF t ht x

/-! ### First-order words: pointwise comparison and the `e₂` product -/

private theorem ae_restrict_Ioc_of_forall {T : ℝ} {P : ℝ → Prop}
    (h : ∀ t ∈ Ioc (0 : ℝ) T, P t) : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), P t :=
  (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ h)

/-- One time `t`: the weighted rough integrand splits into two directional smooth
integrands, the `e₁` error, and `D` times the smooth order-zero integrand at weight `c - 1/2`. -/
private theorem weighted_le_of_le_add_mul {κ T a₁ a₂ K p c c' t : ℝ} (hκ : κ < 1)
    (ha₂ : 0 ≤ a₂) (hK : 0 ≤ K) (ht : t ∈ Ioc 0 T) (hc : c = c' + 1 / 2)
    {R P₀ P₁ Z : ℝ≥0∞}
    (h : R ≤ P₀ + P₁ + ENNReal.ofReal (a₁ * K * t ^ (-((2 + κ) / 2))) +
      ENNReal.ofReal (a₂ * K * t ^ (-(κ / 2))) * Z) :
    ENNReal.ofReal (t ^ p) * (ENNReal.ofReal (t ^ c) * R) ≤
      ENNReal.ofReal (t ^ p) * (ENNReal.ofReal (t ^ c) * P₀) +
        ENNReal.ofReal (t ^ p) * (ENNReal.ofReal (t ^ c) * P₁) +
        ENNReal.ofReal (t ^ p) *
          (ENNReal.ofReal (t ^ c) * ENNReal.ofReal (a₁ * K * t ^ (-((2 + κ) / 2)))) +
        ENNReal.ofReal (a₂ * K * T ^ ((1 - κ) / 2)) *
          (ENNReal.ofReal (t ^ p) * (ENNReal.ofReal (t ^ c') * Z)) := by
  have ht0 : 0 < t := ht.1
  have hreal : t ^ c * (a₂ * K * t ^ (-(κ / 2))) = a₂ * K * t ^ ((1 - κ) / 2) * t ^ c' := by
    rw [hc, Real.rpow_add ht0, show (1 - κ) / 2 = 1 / 2 + -(κ / 2) by ring, Real.rpow_add ht0]
    ring
  have hE : ENNReal.ofReal (t ^ c) * ENNReal.ofReal (a₂ * K * t ^ (-(κ / 2))) ≤
      ENNReal.ofReal (a₂ * K * T ^ ((1 - κ) / 2)) * ENNReal.ofReal (t ^ c') := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le c), hreal,
      ENNReal.ofReal_mul (mul_nonneg (mul_nonneg ha₂ hK) (Real.rpow_nonneg ht0.le _))]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ht0.le ht.2 (by linarith)) (mul_nonneg ha₂ hK))) le_rfl
  calc ENNReal.ofReal (t ^ p) * (ENNReal.ofReal (t ^ c) * R)
      ≤ ENNReal.ofReal (t ^ p) * (ENNReal.ofReal (t ^ c) *
          (P₀ + P₁ + ENNReal.ofReal (a₁ * K * t ^ (-((2 + κ) / 2))) +
            ENNReal.ofReal (a₂ * K * t ^ (-(κ / 2))) * Z)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl h)
    _ = ENNReal.ofReal (t ^ p) * (ENNReal.ofReal (t ^ c) * P₀) +
          ENNReal.ofReal (t ^ p) * (ENNReal.ofReal (t ^ c) * P₁) +
          ENNReal.ofReal (t ^ p) *
            (ENNReal.ofReal (t ^ c) * ENNReal.ofReal (a₁ * K * t ^ (-((2 + κ) / 2)))) +
          ENNReal.ofReal (t ^ p) *
            ((ENNReal.ofReal (t ^ c) * ENNReal.ofReal (a₂ * K * t ^ (-(κ / 2)))) * Z) := by
        ring
    _ ≤ ENNReal.ofReal (t ^ p) * (ENNReal.ofReal (t ^ c) * P₀) +
          ENNReal.ofReal (t ^ p) * (ENNReal.ofReal (t ^ c) * P₁) +
          ENNReal.ofReal (t ^ p) *
            (ENNReal.ofReal (t ^ c) * ENNReal.ofReal (a₁ * K * t ^ (-((2 + κ) / 2)))) +
          ENNReal.ofReal (t ^ p) *
            ((ENNReal.ofReal (a₂ * K * T ^ ((1 - κ) / 2)) * ENNReal.ofReal (t ^ c')) * Z) :=
        add_le_add le_rfl (mul_le_mul' le_rfl (mul_le_mul' hE le_rfl))
    _ = _ := by ring

/-- Minkowski in `L²` for a four-term pointwise bound with one constant multiple. -/
private theorem lintegral_rpow_two_four_le {μ : Measure ℝ} {X A B C E : ℝ → ℝ≥0∞}
    {D : ℝ≥0∞} (hD : D ≠ ⊤) (hA : AEMeasurable A μ) (hB : AEMeasurable B μ)
    (hC : AEMeasurable C μ) (hE : AEMeasurable E μ)
    (h : ∀ᵐ t ∂μ, X t ≤ A t + B t + C t + D * E t) :
    (∫⁻ t, X t ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤
      (∫⁻ t, A t ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) + (∫⁻ t, B t ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) +
        (∫⁻ t, C t ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) + D * (∫⁻ t, E t ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  have hmono : (∫⁻ t, X t ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤
      (∫⁻ t, (A t + B t + C t + D * E t) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_le_rpow (lintegral_mono_ae (h.mono fun t ht =>
      ENNReal.rpow_le_rpow ht (by norm_num : (0 : ℝ) ≤ 2))) (by norm_num)
  have m₁ : (∫⁻ t, (A t + B t + C t + D * E t) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤
      (∫⁻ t, (A t + B t + C t) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) +
        (∫⁻ t, (D * E t) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) :=
    ENNReal.lintegral_Lp_add_le (p := 2) ((hA.add hB).add hC) (hE.const_mul D) (by norm_num)
  have m₂ : (∫⁻ t, (A t + B t + C t) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤
      (∫⁻ t, (A t + B t) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) +
        (∫⁻ t, C t ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) :=
    ENNReal.lintegral_Lp_add_le (p := 2) (hA.add hB) hC (by norm_num)
  have m₃ : (∫⁻ t, (A t + B t) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤
      (∫⁻ t, A t ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) + (∫⁻ t, B t ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) :=
    ENNReal.lintegral_Lp_add_le (p := 2) hA hB (by norm_num)
  have hconst : (∫⁻ t, (D * E t) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) =
      D * (∫⁻ t, E t ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    have hfun : (fun t => (D * E t) ^ (2 : ℝ)) = fun t => D ^ (2 : ℝ) * E t ^ (2 : ℝ) :=
      funext fun t => ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    rw [hfun, lintegral_const_mul' _ _
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hD),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ← ENNReal.rpow_mul]
    norm_num
  calc _ ≤ _ := hmono
    _ ≤ _ := m₁
    _ ≤ (∫⁻ t, A t ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) + (∫⁻ t, B t ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) +
          (∫⁻ t, C t ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) +
          (∫⁻ t, (D * E t) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) :=
        add_le_add (m₂.trans (add_le_add m₃ le_rfl)) le_rfl
    _ = _ := by rw [hconst]

/-- Linearity in `L¹` for the same four-term bound. -/
private theorem lintegral_four_le {μ : Measure ℝ} {Y A B C E : ℝ → ℝ≥0∞} {D : ℝ≥0∞}
    (hD : D ≠ ⊤) (hA : AEMeasurable A μ) (hB : AEMeasurable B μ) (hC : AEMeasurable C μ)
    (h : ∀ᵐ t ∂μ, Y t ≤ A t + B t + C t + D * E t) :
    (∫⁻ t, Y t ∂μ) ≤ (∫⁻ t, A t ∂μ) + (∫⁻ t, B t ∂μ) + (∫⁻ t, C t ∂μ) +
      D * (∫⁻ t, E t ∂μ) := by
  have e₁ : ∫⁻ t, (A t + B t + C t + D * E t) ∂μ =
      ∫⁻ t, (A t + B t + C t) ∂μ + ∫⁻ t, D * E t ∂μ :=
    lintegral_add_left' ((hA.add hB).add hC) _
  have e₂ : ∫⁻ t, (A t + B t + C t) ∂μ = ∫⁻ t, (A t + B t) ∂μ + ∫⁻ t, C t ∂μ :=
    lintegral_add_left' (hA.add hB) _
  have e₃ : ∫⁻ t, (A t + B t) ∂μ = ∫⁻ t, A t ∂μ + ∫⁻ t, B t ∂μ := lintegral_add_left' hA _
  have e₄ : ∫⁻ t, D * E t ∂μ = D * ∫⁻ t, E t ∂μ := lintegral_const_mul' _ _ hD
  calc ∫⁻ t, Y t ∂μ ≤ ∫⁻ t, (A t + B t + C t + D * E t) ∂μ := lintegral_mono_ae h
    _ = _ := by rw [e₁, e₂, e₃, e₄]

private theorem pair_assemble {X Y a b c d e f g h D x y : ℝ≥0∞}
    (hX : X ≤ a + b + c + D * d) (hY : Y ≤ e + f + g + D * h) (hc : c ≤ x) (hg : g ≤ y) :
    X + Y ≤ (a + e) + (b + f) + D * (d + h) + (x + y) :=
  calc X + Y ≤ (a + b + c + D * d) + (e + f + g + D * h) := add_le_add hX hY
    _ ≤ (a + b + x + D * d) + (e + f + y + D * h) := by gcongr
    _ = (a + e) + (b + f) + D * (d + h) + (x + y) := by ring

/-- `L²` piece of the `e₁` error for a first-order word (weight `t^p · t`). -/
private theorem lintegral_weighted_err_L2_le {κ w T a₁ K : ℝ} (hκw : κ < w) (hT : 0 < T)
    (ha₁ : 0 ≤ a₁) (hK : 0 ≤ K) :
    (∫⁻ t in Ioc 0 T, (ENNReal.ofReal (t ^ (-(1 - w) / 2)) * (ENNReal.ofReal (t ^ (1 : ℝ)) *
        ENNReal.ofReal (a₁ * K * t ^ (-((2 + κ) / 2))))) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (a₁ * K * Real.sqrt (T ^ (w - κ) / (w - κ))) := by
  have haK : 0 ≤ a₁ * K := mul_nonneg ha₁ hK
  have hβ : (-1 : ℝ) < w - κ - 1 := by linarith
  have hQ : 0 ≤ T ^ (w - κ) / (w - κ) := div_nonneg (Real.rpow_nonneg hT.le _) (by linarith)
  have hx : -(1 - w) / 2 + (1 + -((2 + κ) / 2)) = (w - κ - 1) / 2 := by ring
  have hpt : ∀ t ∈ Ioc (0 : ℝ) T, (ENNReal.ofReal (t ^ (-(1 - w) / 2)) *
      (ENNReal.ofReal (t ^ (1 : ℝ)) * ENNReal.ofReal (a₁ * K * t ^ (-((2 + κ) / 2))))) ^ (2 : ℝ) =
      ENNReal.ofReal ((a₁ * K) ^ 2) * ENNReal.ofReal (t ^ (w - κ - 1)) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hsq : (t ^ ((w - κ - 1) / 2)) ^ 2 = t ^ (w - κ - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
      congr 1
      push_cast
      ring
    have hr : (a₁ * K * t ^ ((w - κ - 1) / 2)) ^ 2 = (a₁ * K) ^ 2 * t ^ (w - κ - 1) := by
      rw [← hsq]
      ring
    rw [ofReal_weight_mul_err ht0, ofReal_weight_mul_err ht0, hx,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg haK (Real.rpow_nonneg ht0.le _))
        (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_two, hr, ENNReal.ofReal_mul (sq_nonneg _)]
  have hY : ENNReal.ofReal (a₁ * K * Real.sqrt (T ^ (w - κ) / (w - κ))) ^ 2 =
      ENNReal.ofReal ((a₁ * K) ^ 2 * (T ^ (w - κ) / (w - κ))) := by
    rw [← ENNReal.ofReal_pow (mul_nonneg haK (Real.sqrt_nonneg _))]
    congr 1
    calc (a₁ * K * Real.sqrt (T ^ (w - κ) / (w - κ))) ^ 2
        = (a₁ * K) ^ 2 * Real.sqrt (T ^ (w - κ) / (w - κ)) ^ 2 := by ring
      _ = (a₁ * K) ^ 2 * (T ^ (w - κ) / (w - κ)) := by rw [Real.sq_sqrt hQ]
  refine ennreal_rpow_half_le (le_of_eq ?_)
  calc ∫⁻ t in Ioc 0 T, (ENNReal.ofReal (t ^ (-(1 - w) / 2)) * (ENNReal.ofReal (t ^ (1 : ℝ)) *
        ENNReal.ofReal (a₁ * K * t ^ (-((2 + κ) / 2))))) ^ (2 : ℝ)
      = ∫⁻ t in Ioc 0 T, ENNReal.ofReal ((a₁ * K) ^ 2) * ENNReal.ofReal (t ^ (w - κ - 1)) :=
        setLIntegral_congr_fun measurableSet_Ioc hpt
    _ = ENNReal.ofReal ((a₁ * K) ^ 2) * ∫⁻ t in Ioc 0 T, ENNReal.ofReal (t ^ (w - κ - 1)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal ((a₁ * K) ^ 2 * (T ^ (w - κ) / (w - κ))) := by
        rw [lintegral_Ioc_ofReal_rpow hβ hT, show w - κ - 1 + 1 = w - κ by ring,
          ← ENNReal.ofReal_mul (sq_nonneg _)]
    _ = _ := hY.symm

/-- `L¹` piece of the `e₁` error for a first-order word (weight `t^p · t^{1/2}`). -/
private theorem lintegral_weighted_err_L1_eq {κ w T a₁ K : ℝ} (hκw : κ < w) (hT : 0 < T)
    (ha₁ : 0 ≤ a₁) (hK : 0 ≤ K) :
    ∫⁻ t in Ioc 0 T, ENNReal.ofReal (t ^ (-(1 - w) / 2)) * (ENNReal.ofReal (t ^ (1 / 2 : ℝ)) *
        ENNReal.ofReal (a₁ * K * t ^ (-((2 + κ) / 2)))) =
      ENNReal.ofReal (a₁ * K * (T ^ ((w - κ) / 2) / ((w - κ) / 2))) := by
  have haK : 0 ≤ a₁ * K := mul_nonneg ha₁ hK
  have hβ : (-1 : ℝ) < (w - κ) / 2 - 1 := by linarith
  have hx : -(1 - w) / 2 + (1 / 2 + -((2 + κ) / 2)) = (w - κ) / 2 - 1 := by ring
  calc ∫⁻ t in Ioc 0 T, ENNReal.ofReal (t ^ (-(1 - w) / 2)) *
        (ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * ENNReal.ofReal (a₁ * K * t ^ (-((2 + κ) / 2))))
      = ∫⁻ t in Ioc 0 T, ENNReal.ofReal (a₁ * K) * ENNReal.ofReal (t ^ ((w - κ) / 2 - 1)) :=
        setLIntegral_congr_fun measurableSet_Ioc fun t ht => by
          rw [ofReal_weight_mul_err ht.1, ofReal_weight_mul_err ht.1, hx,
            ENNReal.ofReal_mul haK]
    _ = ENNReal.ofReal (a₁ * K) * ∫⁻ t in Ioc 0 T, ENNReal.ofReal (t ^ ((w - κ) / 2 - 1)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := by
        rw [lintegral_Ioc_ofReal_rpow hβ hT, show (w - κ) / 2 - 1 + 1 = (w - κ) / 2 by ring,
          ← ENNReal.ofReal_mul haK]

/-- **Weighted first-order word, profile form** (`κ < w < 1`). Internal conditional helper:
the time-weighted `L²_t + L¹_t` pair of a rough profile bounded by two directional smooth
profiles, a `t^{-(2+κ)/2}` error, and a `t^{-κ/2}` multiple of the smooth order-zero profile. -/
private theorem weightedWordPair_le_of_pointwise_le_add_mul {κ w T a₁ a₂ K : ℝ} (hκw : κ < w)
    (hw : w < 1) (hT : 0 < T) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hK : 0 ≤ K)
    {R P₀ P₁ Z : ℝ → ℝ≥0∞}
    (hP₀ : AEMeasurable P₀ (volume.restrict (Ioc 0 T)))
    (hP₁ : AEMeasurable P₁ (volume.restrict (Ioc 0 T)))
    (hZ : AEMeasurable Z (volume.restrict (Ioc 0 T)))
    (hR : ∀ t ∈ Ioc (0 : ℝ) T, R t ≤ P₀ t + P₁ t +
      ENNReal.ofReal (a₁ * K * t ^ (-((2 + κ) / 2))) +
      ENNReal.ofReal (a₂ * K * t ^ (-(κ / 2))) * Z t) :
    (∫⁻ t in Ioc 0 T, (ENNReal.ofReal (t ^ (-(1 - w) / 2)) *
        (ENNReal.ofReal (t ^ (1 : ℝ)) * R t)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
        ∫⁻ t in Ioc 0 T, ENNReal.ofReal (t ^ (-(1 - w) / 2)) *
          (ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * R t) ≤
      ((∫⁻ t in Ioc 0 T, (ENNReal.ofReal (t ^ (-(1 - w) / 2)) *
          (ENNReal.ofReal (t ^ (1 : ℝ)) * P₀ t)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
        ∫⁻ t in Ioc 0 T, ENNReal.ofReal (t ^ (-(1 - w) / 2)) *
          (ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * P₀ t)) +
      ((∫⁻ t in Ioc 0 T, (ENNReal.ofReal (t ^ (-(1 - w) / 2)) *
          (ENNReal.ofReal (t ^ (1 : ℝ)) * P₁ t)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
        ∫⁻ t in Ioc 0 T, ENNReal.ofReal (t ^ (-(1 - w) / 2)) *
          (ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * P₁ t)) +
      ENNReal.ofReal (a₂ * K * T ^ ((1 - κ) / 2)) *
        ((∫⁻ t in Ioc 0 T, (ENNReal.ofReal (t ^ (-(1 - w) / 2)) *
            (ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * Z t)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
          ∫⁻ t in Ioc 0 T, ENNReal.ofReal (t ^ (-(1 - w) / 2)) *
            (ENNReal.ofReal (t ^ (0 : ℝ)) * Z t)) +
      (ENNReal.ofReal (a₁ * K * Real.sqrt (T ^ (w - κ) / (w - κ))) +
        ENNReal.ofReal (a₁ * K * (T ^ ((w - κ) / 2) / ((w - κ) / 2)))) := by
  have hκ1 : κ < 1 := hκw.trans hw
  have hmeas : ∀ (c : ℝ) (F : ℝ → ℝ≥0∞), AEMeasurable F (volume.restrict (Ioc 0 T)) →
      AEMeasurable (fun t : ℝ => ENNReal.ofReal (t ^ (-(1 - w) / 2)) *
        (ENNReal.ofReal (t ^ c) * F t)) (volume.restrict (Ioc 0 T)) :=
    fun c F hF => (measurable_id.pow_const _).ennreal_ofReal.aemeasurable.mul
      ((measurable_id.pow_const c).ennreal_ofReal.aemeasurable.mul hF)
  have hE : AEMeasurable (fun t : ℝ => ENNReal.ofReal (a₁ * K * t ^ (-((2 + κ) / 2))))
      (volume.restrict (Ioc 0 T)) :=
    (measurable_const.mul (measurable_id.pow_const _)).ennreal_ofReal.aemeasurable
  have h₁ := lintegral_rpow_two_four_le ENNReal.ofReal_ne_top (hmeas 1 P₀ hP₀)
    (hmeas 1 P₁ hP₁) (hmeas 1 _ hE) (hmeas (1 / 2) Z hZ)
    (ae_restrict_Ioc_of_forall fun t ht => weighted_le_of_le_add_mul hκ1 ha₂ hK ht
      (by norm_num : (1 : ℝ) = 1 / 2 + 1 / 2) (hR t ht))
  have h₂ := lintegral_four_le ENNReal.ofReal_ne_top (hmeas (1 / 2) P₀ hP₀)
    (hmeas (1 / 2) P₁ hP₁) (hmeas (1 / 2) _ hE)
    (ae_restrict_Ioc_of_forall fun t ht => weighted_le_of_le_add_mul hκ1 ha₂ hK ht
      (by norm_num : (1 / 2 : ℝ) = 0 + 1 / 2) (hR t ht))
  exact pair_assemble h₁ h₂ (lintegral_weighted_err_L2_le hκw hT ha₁ hK)
    (lintegral_weighted_err_L1_eq hκw hT ha₁ hK).le

private theorem norm_oneFormVal_le_norm_zero_add_norm_one {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (v : OneFormVal W) : ‖v‖ ≤ ‖v 0‖ + ‖v 1‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  nlinarith [norm_nonneg (v 0), norm_nonneg (v 1)]

/-- Directional supremum: one rough direction is bounded by both smooth directions plus the
`e₁` error and the `e₂` multiple of the smooth order-zero supremum. -/
private theorem iSup_word_single_le_of_covariantGradient_le (S : YMHSetting n 𝔤 V)
    {A₀ A₁ : Torus2 → OneFormVal 𝔤} {u₀ u₁ : Torus2 → 𝔤} {e₁ e₂ : ℝ} (he₂ : 0 ≤ e₂)
    (h : ∀ x, ‖covariantGradient S.bracket A₁ u₁ x‖ ≤
      ‖covariantGradient S.bracket A₀ u₀ x‖ + e₁ + e₂ * ‖u₀ x‖) (i : Fin 2) :
    (⨆ x : Torus2, ENNReal.ofReal ‖covariantDerivativeWord S.bracket A₁ u₁ [i] x‖) ≤
      (⨆ x : Torus2, ENNReal.ofReal ‖covariantDerivativeWord S.bracket A₀ u₀ [0] x‖) +
        (⨆ x : Torus2, ENNReal.ofReal ‖covariantDerivativeWord S.bracket A₀ u₀ [1] x‖) +
        ENNReal.ofReal e₁ + ENNReal.ofReal e₂ *
          (⨆ x : Torus2, ENNReal.ofReal ‖covariantDerivativeWord S.bracket A₀ u₀ [] x‖) := by
  refine iSup_le fun x => ?_
  have hi : ‖covariantDerivativeWord S.bracket A₁ u₁ [i] x‖ ≤
      ‖covariantGradient S.bracket A₁ u₁ x‖ :=
    PiLp.norm_apply_le (covariantGradient S.bracket A₁ u₁ x) i
  have h₀ : ‖covariantGradient S.bracket A₀ u₀ x‖ ≤
      ‖covariantDerivativeWord S.bracket A₀ u₀ [0] x‖ +
        ‖covariantDerivativeWord S.bracket A₀ u₀ [1] x‖ :=
    norm_oneFormVal_le_norm_zero_add_norm_one (covariantGradient S.bracket A₀ u₀ x)
  have hx : ‖covariantDerivativeWord S.bracket A₁ u₁ [i] x‖ ≤
      ‖covariantDerivativeWord S.bracket A₀ u₀ [0] x‖ +
        ‖covariantDerivativeWord S.bracket A₀ u₀ [1] x‖ + e₁ +
        e₂ * ‖covariantDerivativeWord S.bracket A₀ u₀ [] x‖ :=
    hi.trans ((h x).trans (add_le_add (add_le_add h₀ le_rfl) le_rfl))
  calc ENNReal.ofReal ‖covariantDerivativeWord S.bracket A₁ u₁ [i] x‖
      ≤ ENNReal.ofReal (‖covariantDerivativeWord S.bracket A₀ u₀ [0] x‖ +
          ‖covariantDerivativeWord S.bracket A₀ u₀ [1] x‖ + e₁ +
          e₂ * ‖covariantDerivativeWord S.bracket A₀ u₀ [] x‖) := ENNReal.ofReal_le_ofReal hx
    _ ≤ ENNReal.ofReal ‖covariantDerivativeWord S.bracket A₀ u₀ [0] x‖ +
          ENNReal.ofReal ‖covariantDerivativeWord S.bracket A₀ u₀ [1] x‖ +
          ENNReal.ofReal e₁ + ENNReal.ofReal e₂ *
            ENNReal.ofReal ‖covariantDerivativeWord S.bracket A₀ u₀ [] x‖ := by
        rw [← ENNReal.ofReal_mul he₂]
        exact ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_add_le.trans
          (add_le_add ENNReal.ofReal_add_le le_rfl)) le_rfl)
    _ ≤ _ := add_le_add (add_le_add (add_le_add (le_iSup_of_le x le_rfl)
          (le_iSup_of_le x le_rfl)) le_rfl) (mul_le_mul' le_rfl (le_iSup_of_le x le_rfl))

/-- **Weighted first-order curvature word** (`κ < w < 1`, direction `i`). Internal conditional
helper in terms of the frozen `weightedTwoFormSup`: the `e₂` product is controlled by
`a₂ K T^{(1-κ)/2}` times the smooth order-zero summand of the weighted norm. -/
theorem weightedCurvatureWordPair_le_of_covariantGradient_le (S : YMHSetting n 𝔤 V)
    (B₀ B₁ : ℝ → Torus2 → OneFormVal 𝔤) {κ w T a₁ a₂ K : ℝ} (hκw : κ < w) (hw : w < 1)
    (hT : 0 < T) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hK : 0 ≤ K)
    (hm₀ : AEMeasurable (fun t : ℝ => ⨆ x : Torus2, ENNReal.ofReal
      ‖covariantDerivativeWord S.bracket (B₀ t) (fun z => curvature S (B₀ t) z 0 1) [] x‖)
      (volume.restrict (Ioc 0 T)))
    (hmd : ∀ d : Fin 2, AEMeasurable (fun t : ℝ => ⨆ x : Torus2, ENNReal.ofReal
      ‖covariantDerivativeWord S.bracket (B₀ t) (fun z => curvature S (B₀ t) z 0 1) [d] x‖)
      (volume.restrict (Ioc 0 T)))
    (h : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      ‖covariantGradient S.bracket (B₁ t) (fun y => curvature S (B₁ t) y 0 1) x‖ ≤
        ‖covariantGradient S.bracket (B₀ t) (fun y => curvature S (B₀ t) y 0 1) x‖ +
          a₁ * K * t ^ (-((2 + κ) / 2)) +
          a₂ * K * t ^ (-(κ / 2)) * ‖curvature S (B₀ t) x 0 1‖)
    (i : Fin 2) :
    (∫⁻ t in Ioc 0 T, weightedTwoFormSup S B₁
        (fun t x j k => (t ^ (-(1 - w) / 2)) • curvature S (B₁ t) x j k) [i] 1 0 t ^ (2 : ℝ)) ^
        (1 / 2 : ℝ) +
        ∫⁻ t in Ioc 0 T, weightedTwoFormSup S B₁
          (fun t x j k => (t ^ (-(1 - w) / 2)) • curvature S (B₁ t) x j k) [i] (1 / 2) 0 t ≤
      ((∫⁻ t in Ioc 0 T, weightedTwoFormSup S B₀
          (fun t x j k => (t ^ (-(1 - w) / 2)) • curvature S (B₀ t) x j k) [0] 1 0 t ^ (2 : ℝ)) ^
          (1 / 2 : ℝ) +
        ∫⁻ t in Ioc 0 T, weightedTwoFormSup S B₀
          (fun t x j k => (t ^ (-(1 - w) / 2)) • curvature S (B₀ t) x j k) [0] (1 / 2) 0 t) +
      ((∫⁻ t in Ioc 0 T, weightedTwoFormSup S B₀
          (fun t x j k => (t ^ (-(1 - w) / 2)) • curvature S (B₀ t) x j k) [1] 1 0 t ^ (2 : ℝ)) ^
          (1 / 2 : ℝ) +
        ∫⁻ t in Ioc 0 T, weightedTwoFormSup S B₀
          (fun t x j k => (t ^ (-(1 - w) / 2)) • curvature S (B₀ t) x j k) [1] (1 / 2) 0 t) +
      ENNReal.ofReal (a₂ * K * T ^ ((1 - κ) / 2)) *
        ((∫⁻ t in Ioc 0 T, weightedTwoFormSup S B₀
            (fun t x j k => (t ^ (-(1 - w) / 2)) • curvature S (B₀ t) x j k) [] (1 / 2) 0 t ^
              (2 : ℝ)) ^ (1 / 2 : ℝ) +
          ∫⁻ t in Ioc 0 T, weightedTwoFormSup S B₀
            (fun t x j k => (t ^ (-(1 - w) / 2)) • curvature S (B₀ t) x j k) [] 0 0 t) +
      (ENNReal.ofReal (a₁ * K * Real.sqrt (T ^ (w - κ) / (w - κ))) +
        ENNReal.ofReal (a₁ * K * (T ^ ((w - κ) / 2) / ((w - κ) / 2)))) := by
  have hW : ∀ (B : ℝ → Torus2 → OneFormVal 𝔤) (word : List (Fin 2)) (c t : ℝ), 0 ≤ t →
      weightedTwoFormSup S B (fun t x j k => (t ^ (-(1 - w) / 2)) • curvature S (B t) x j k)
          word c 0 t =
        ENNReal.ofReal (t ^ (-(1 - w) / 2)) * (ENNReal.ofReal (t ^ c) *
          ⨆ x : Torus2, ENNReal.ofReal
            ‖covariantDerivativeWord S.bracket (B t) (fun z => curvature S (B t) z 0 1) word x‖) :=
              by
    intro B word c t ht
    rw [weightedTwoFormSup_rpow_smul_curvature S B _ word c ht]
    simp only [weightedTwoFormSup, sub_zero, twoFormNorm_twoFormDerivativeWord_curvature]
  have hI : ∀ (B : ℝ → Torus2 → OneFormVal 𝔤) (word : List (Fin 2)) (c : ℝ),
      ∫⁻ t in Ioc 0 T, weightedTwoFormSup S B
          (fun t x j k => (t ^ (-(1 - w) / 2)) • curvature S (B t) x j k) word c 0 t =
        ∫⁻ t in Ioc 0 T, ENNReal.ofReal (t ^ (-(1 - w) / 2)) * (ENNReal.ofReal (t ^ c) *
          ⨆ x : Torus2, ENNReal.ofReal
            ‖covariantDerivativeWord S.bracket (B t) (fun z => curvature S (B t) z 0 1) word x‖) :=
    fun B word c => setLIntegral_congr_fun measurableSet_Ioc fun t ht => hW B word c t ht.1.le
  have hI2 : ∀ (B : ℝ → Torus2 → OneFormVal 𝔤) (word : List (Fin 2)) (c : ℝ),
      ∫⁻ t in Ioc 0 T, weightedTwoFormSup S B
          (fun t x j k => (t ^ (-(1 - w) / 2)) • curvature S (B t) x j k) word c 0 t ^ (2 : ℝ) =
        ∫⁻ t in Ioc 0 T, (ENNReal.ofReal (t ^ (-(1 - w) / 2)) * (ENNReal.ofReal (t ^ c) *
          ⨆ x : Torus2, ENNReal.ofReal
            ‖covariantDerivativeWord S.bracket (B t) (fun z => curvature S (B t) z 0 1) word x‖)) ^
          (2 : ℝ) :=
    fun B word c => setLIntegral_congr_fun measurableSet_Ioc fun t ht => by
      rw [hW B word c t ht.1.le]
  rw [hI2, hI2, hI2, hI2, hI, hI, hI, hI]
  exact weightedWordPair_le_of_pointwise_le_add_mul hκw hw hT ha₁ ha₂ hK (hmd 0) (hmd 1) hm₀
    (fun t ht => iSup_word_single_le_of_covariantGradient_le S
      (mul_nonneg (mul_nonneg ha₂ hK) (Real.rpow_nonneg ht.1.le _)) (h t ht) i)

/-! ### Weighted order-zero word and the order-one weighted curvature norm -/

/-- Only the total power of `t` in weight × error matters (`t > 0`). -/
private theorem ofReal_weight_mul_err_shift {t : ℝ} (ht : 0 < t) (p c c' b β β' : ℝ)
    (h : c + β = c' + β') :
    ENNReal.ofReal (t ^ p) * (ENNReal.ofReal (t ^ c) * ENNReal.ofReal (b * t ^ β)) =
      ENNReal.ofReal (t ^ p) * (ENNReal.ofReal (t ^ c') * ENNReal.ofReal (b * t ^ β')) := by
  rw [ofReal_weight_mul_err ht c β b, ofReal_weight_mul_err ht c' β' b, h]

/-- **Weighted order-zero word, profile form** (`κ < w`). Internal conditional helper. The
error integrals are the first-order ones after the shift `(1/2, -(1+κ)/2) ↦ (1, -(2+κ)/2)`
and `(0, -(1+κ)/2) ↦ (1/2, -(2+κ)/2)`. -/
private theorem weightedZeroPair_le_of_pointwise_le_add {κ w T a₀ K : ℝ} (hκw : κ < w)
    (hT : 0 < T) (ha₀ : 0 ≤ a₀) (hK : 0 ≤ K) {R P : ℝ → ℝ≥0∞}
    (hP : AEMeasurable P (volume.restrict (Ioc 0 T)))
    (hR : ∀ t ∈ Ioc (0 : ℝ) T, R t ≤ P t + ENNReal.ofReal (a₀ * K * t ^ (-((1 + κ) / 2)))) :
    (∫⁻ t in Ioc 0 T, (ENNReal.ofReal (t ^ (-(1 - w) / 2)) *
        (ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * R t)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
        ∫⁻ t in Ioc 0 T, ENNReal.ofReal (t ^ (-(1 - w) / 2)) *
          (ENNReal.ofReal (t ^ (0 : ℝ)) * R t) ≤
      ((∫⁻ t in Ioc 0 T, (ENNReal.ofReal (t ^ (-(1 - w) / 2)) *
          (ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * P t)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
        ∫⁻ t in Ioc 0 T, ENNReal.ofReal (t ^ (-(1 - w) / 2)) *
          (ENNReal.ofReal (t ^ (0 : ℝ)) * P t)) +
      (ENNReal.ofReal (a₀ * K * Real.sqrt (T ^ (w - κ) / (w - κ))) +
        ENNReal.ofReal (a₀ * K * (T ^ ((w - κ) / 2) / ((w - κ) / 2)))) := by
  have hmeas : ∀ (c : ℝ) (F : ℝ → ℝ≥0∞), AEMeasurable F (volume.restrict (Ioc 0 T)) →
      AEMeasurable (fun t : ℝ => ENNReal.ofReal (t ^ (-(1 - w) / 2)) *
        (ENNReal.ofReal (t ^ c) * F t)) (volume.restrict (Ioc 0 T)) :=
    fun c F hF => (measurable_id.pow_const _).ennreal_ofReal.aemeasurable.mul
      ((measurable_id.pow_const c).ennreal_ofReal.aemeasurable.mul hF)
  have hE : AEMeasurable (fun t : ℝ => ENNReal.ofReal (a₀ * K * t ^ (-((1 + κ) / 2))))
      (volume.restrict (Ioc 0 T)) :=
    (measurable_const.mul (measurable_id.pow_const _)).ennreal_ofReal.aemeasurable
  have hle : ∀ c : ℝ, ∀ t ∈ Ioc (0 : ℝ) T,
      ENNReal.ofReal (t ^ (-(1 - w) / 2)) * (ENNReal.ofReal (t ^ c) * R t) ≤
        ENNReal.ofReal (t ^ (-(1 - w) / 2)) * (ENNReal.ofReal (t ^ c) * P t) +
          ENNReal.ofReal (t ^ (-(1 - w) / 2)) *
            (ENNReal.ofReal (t ^ c) * ENNReal.ofReal (a₀ * K * t ^ (-((1 + κ) / 2)))) := by
    intro c t ht
    rw [← mul_add, ← mul_add]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (hR t ht))
  have h₂ : (∫⁻ t in Ioc 0 T, (ENNReal.ofReal (t ^ (-(1 - w) / 2)) *
        (ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * R t)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      (∫⁻ t in Ioc 0 T, (ENNReal.ofReal (t ^ (-(1 - w) / 2)) *
        (ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * P t)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
      (∫⁻ t in Ioc 0 T, (ENNReal.ofReal (t ^ (-(1 - w) / 2)) *
        (ENNReal.ofReal (t ^ (1 / 2 : ℝ)) *
          ENNReal.ofReal (a₀ * K * t ^ (-((1 + κ) / 2))))) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    refine le_trans (ENNReal.rpow_le_rpow (setLIntegral_mono' measurableSet_Ioc fun t ht =>
      ENNReal.rpow_le_rpow (hle _ t ht) (by norm_num)) (by norm_num)) ?_
    exact ENNReal.lintegral_Lp_add_le (p := 2) (hmeas (1 / 2) _ hP) (hmeas (1 / 2) _ hE)
      (by norm_num)
  have h₁ : ∫⁻ t in Ioc 0 T, ENNReal.ofReal (t ^ (-(1 - w) / 2)) *
        (ENNReal.ofReal (t ^ (0 : ℝ)) * R t) ≤
      (∫⁻ t in Ioc 0 T, ENNReal.ofReal (t ^ (-(1 - w) / 2)) *
        (ENNReal.ofReal (t ^ (0 : ℝ)) * P t)) +
      ∫⁻ t in Ioc 0 T, ENNReal.ofReal (t ^ (-(1 - w) / 2)) *
        (ENNReal.ofReal (t ^ (0 : ℝ)) * ENNReal.ofReal (a₀ * K * t ^ (-((1 + κ) / 2)))) := by
    refine le_trans (setLIntegral_mono' measurableSet_Ioc fun t ht => hle 0 t ht) ?_
    exact (lintegral_add_left' (hmeas 0 P hP) _).le
  have hE₂ : (∫⁻ t in Ioc 0 T, (ENNReal.ofReal (t ^ (-(1 - w) / 2)) *
        (ENNReal.ofReal (t ^ (1 / 2 : ℝ)) *
          ENNReal.ofReal (a₀ * K * t ^ (-((1 + κ) / 2))))) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (a₀ * K * Real.sqrt (T ^ (w - κ) / (w - κ))) := by
    refine le_trans (le_of_eq ?_) (lintegral_weighted_err_L2_le hκw hT ha₀ hK)
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [ofReal_weight_mul_err_shift ht.1 (-(1 - w) / 2) (1 / 2) 1 (a₀ * K) (-((1 + κ) / 2))
      (-((2 + κ) / 2)) (by ring)]
  have hE₁ : ∫⁻ t in Ioc 0 T, ENNReal.ofReal (t ^ (-(1 - w) / 2)) *
        (ENNReal.ofReal (t ^ (0 : ℝ)) * ENNReal.ofReal (a₀ * K * t ^ (-((1 + κ) / 2)))) =
      ENNReal.ofReal (a₀ * K * (T ^ ((w - κ) / 2) / ((w - κ) / 2))) := by
    rw [← lintegral_weighted_err_L1_eq hκw hT ha₀ hK]
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [ofReal_weight_mul_err_shift ht.1 (-(1 - w) / 2) 0 (1 / 2) (a₀ * K) (-((1 + κ) / 2))
      (-((2 + κ) / 2)) (by ring)]
  exact (add_le_add (h₂.trans (add_le_add le_rfl hE₂))
    (h₁.trans (add_le_add le_rfl hE₁.le))).trans_eq (add_add_add_comm _ _ _ _)

/-- **Weighted order-zero curvature word** (`κ < w`). Internal conditional helper in terms of
the frozen `weightedTwoFormSup`, under the pointwise curvature comparison (TeX L6302–6303). -/
private theorem weightedCurvatureZeroPair_le_of_norm_curvature_le (S : YMHSetting n 𝔤 V)
    (B₀ B₁ : ℝ → Torus2 → OneFormVal 𝔤) {κ w T a₀ K : ℝ} (hκw : κ < w) (hT : 0 < T)
    (ha₀ : 0 ≤ a₀) (hK : 0 ≤ K)
    (hm₀ : AEMeasurable (fun t : ℝ => ⨆ x : Torus2, ENNReal.ofReal
      ‖covariantDerivativeWord S.bracket (B₀ t) (fun z => curvature S (B₀ t) z 0 1) [] x‖)
      (volume.restrict (Ioc 0 T)))
    (h : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      ‖curvature S (B₁ t) x 0 1‖ ≤ ‖curvature S (B₀ t) x 0 1‖ + a₀ * K * t ^ (-((1 + κ) / 2))) :
    (∫⁻ t in Ioc 0 T, weightedTwoFormSup S B₁
        (fun t x j k => (t ^ (-(1 - w) / 2)) • curvature S (B₁ t) x j k) [] (1 / 2) 0 t ^
          (2 : ℝ)) ^ (1 / 2 : ℝ) +
        ∫⁻ t in Ioc 0 T, weightedTwoFormSup S B₁
          (fun t x j k => (t ^ (-(1 - w) / 2)) • curvature S (B₁ t) x j k) [] 0 0 t ≤
      ((∫⁻ t in Ioc 0 T, weightedTwoFormSup S B₀
          (fun t x j k => (t ^ (-(1 - w) / 2)) • curvature S (B₀ t) x j k) [] (1 / 2) 0 t ^
            (2 : ℝ)) ^ (1 / 2 : ℝ) +
        ∫⁻ t in Ioc 0 T, weightedTwoFormSup S B₀
          (fun t x j k => (t ^ (-(1 - w) / 2)) • curvature S (B₀ t) x j k) [] 0 0 t) +
      (ENNReal.ofReal (a₀ * K * Real.sqrt (T ^ (w - κ) / (w - κ))) +
        ENNReal.ofReal (a₀ * K * (T ^ ((w - κ) / 2) / ((w - κ) / 2)))) := by
  have hW : ∀ (B : ℝ → Torus2 → OneFormVal 𝔤) (word : List (Fin 2)) (c t : ℝ), 0 ≤ t →
      weightedTwoFormSup S B (fun t x j k => (t ^ (-(1 - w) / 2)) • curvature S (B t) x j k)
          word c 0 t =
        ENNReal.ofReal (t ^ (-(1 - w) / 2)) * (ENNReal.ofReal (t ^ c) *
          ⨆ x : Torus2, ENNReal.ofReal
            ‖covariantDerivativeWord S.bracket (B t) (fun z => curvature S (B t) z 0 1) word x‖) :=
              by
    intro B word c t ht
    rw [weightedTwoFormSup_rpow_smul_curvature S B _ word c ht]
    simp only [weightedTwoFormSup, sub_zero, twoFormNorm_twoFormDerivativeWord_curvature]
  have hI : ∀ (B : ℝ → Torus2 → OneFormVal 𝔤) (word : List (Fin 2)) (c : ℝ),
      ∫⁻ t in Ioc 0 T, weightedTwoFormSup S B
          (fun t x j k => (t ^ (-(1 - w) / 2)) • curvature S (B t) x j k) word c 0 t =
        ∫⁻ t in Ioc 0 T, ENNReal.ofReal (t ^ (-(1 - w) / 2)) * (ENNReal.ofReal (t ^ c) *
          ⨆ x : Torus2, ENNReal.ofReal
            ‖covariantDerivativeWord S.bracket (B t) (fun z => curvature S (B t) z 0 1) word x‖) :=
    fun B word c => setLIntegral_congr_fun measurableSet_Ioc fun t ht => hW B word c t ht.1.le
  have hI2 : ∀ (B : ℝ → Torus2 → OneFormVal 𝔤) (word : List (Fin 2)) (c : ℝ),
      ∫⁻ t in Ioc 0 T, weightedTwoFormSup S B
          (fun t x j k => (t ^ (-(1 - w) / 2)) • curvature S (B t) x j k) word c 0 t ^ (2 : ℝ) =
        ∫⁻ t in Ioc 0 T, (ENNReal.ofReal (t ^ (-(1 - w) / 2)) * (ENNReal.ofReal (t ^ c) *
          ⨆ x : Torus2, ENNReal.ofReal
            ‖covariantDerivativeWord S.bracket (B t) (fun z => curvature S (B t) z 0 1) word x‖)) ^
          (2 : ℝ) :=
    fun B word c => setLIntegral_congr_fun measurableSet_Ioc fun t ht => by
      rw [hW B word c t ht.1.le]
  rw [hI2, hI2, hI, hI]
  refine weightedZeroPair_le_of_pointwise_le_add hκw hT ha₀ hK hm₀
    fun t ht => iSup_le fun x => ?_
  have hx : ‖covariantDerivativeWord S.bracket (B₁ t) (fun z => curvature S (B₁ t) z 0 1) [] x‖ ≤
      ‖covariantDerivativeWord S.bracket (B₀ t) (fun z => curvature S (B₀ t) z 0 1) [] x‖ +
        a₀ * K * t ^ (-((1 + κ) / 2)) := by
    simpa only [covariantDerivativeWord] using h t ht x
  exact (ENNReal.ofReal_le_ofReal hx).trans
    (ENNReal.ofReal_add_le.trans (add_le_add (le_iSup_of_le x le_rfl) le_rfl))

/-- Smooth closed slab: the order-zero and both directional sup profiles are measurable. -/
private theorem aemeasurable_iSup_norm_curvatureWord_of_isYMFlowOn (S : YMHSetting n 𝔤 V)
    {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B) :
    AEMeasurable (fun t : ℝ => ⨆ x : Torus2, ENNReal.ofReal
      ‖covariantDerivativeWord S.bracket (B t) (fun z => curvature S (B t) z 0 1) [] x‖)
      (volume.restrict (Ioc 0 T)) ∧
    ∀ d : Fin 2, AEMeasurable (fun t : ℝ => ⨆ x : Torus2, ENNReal.ofReal
      ‖covariantDerivativeWord S.bracket (B t) (fun z => curvature S (B t) z 0 1) [d] x‖)
      (volume.restrict (Ioc 0 T)) := by
  have hFLift := Proofs.contDiffOn_curvature_torusLift S hT (m := (⊤ : ℕ∞)) (B := B)
    (by simpa using hB.1) 0 1
  have hFCont : Continuous (fun q : Icc (0 : ℝ) T × Torus2 => curvature S (B q.1) q.2 0 1) :=
    continuous_torusLift_slab (f := fun t x => curvature S (B t) x 0 1)
      hFLift.continuousOn
  have hDCont (d : Fin 2) : Continuous (fun q : Icc (0 : ℝ) T × Torus2 =>
      covD S.bracket (B q.1) d (fun y => curvature S (B q.1) y 0 1) q.2) :=
    continuous_torusLift_slab
      (f := fun t x => covD S.bracket (B t) d (fun y => curvature S (B t) y 0 1) x)
      (Proofs.contDiffOn_covD_torusLift S.bracket hT (m := (⊤ : ℕ∞)) (B := B)
        (u := fun r y => curvature S (B r) y 0 1) (by simpa using hB.1)
        (by simpa using hFLift) d).continuousOn
  have hWord (word : List (Fin 2)) (hcont : ∀ x : Torus2, ContinuousOn (fun r =>
      ‖covariantDerivativeWord S.bracket (B r) (fun z => curvature S (B r) z 0 1) word x‖)
      (Icc 0 T)) :
      AEMeasurable (fun t : ℝ => ⨆ x : Torus2, ENNReal.ofReal
        ‖covariantDerivativeWord S.bracket (B t) (fun z => curvature S (B t) z 0 1) word x‖)
        (volume.restrict (Ioc 0 T)) := by
    have hM := aemeasurable_weightedTwoFormSup_of_continuousOn (S := S) (B := B)
      (G := fun t => curvature S (B t)) (w := word) (c := 0) (s₀ := 0) (a := 0) (b := T)
      (fun x => by simpa only [twoFormNorm_twoFormDerivativeWord_curvature] using hcont x)
    simpa only [weightedTwoFormSup, twoFormNorm_twoFormDerivativeWord_curvature,
      Real.rpow_zero, ENNReal.ofReal_one, one_mul] using
      hM.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  refine ⟨hWord [] fun x => ?_, fun d => hWord [d] fun x => ?_⟩
  · simp only [covariantDerivativeWord]
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hFCont.comp (continuous_id.prodMk continuous_const)).norm
  · simp only [covariantDerivativeWord]
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((hDCont d).comp (continuous_id.prodMk continuous_const)).norm

/-- At order one, `curvNorm` over `Ioc` is the `[]` pair plus the `[0]` and `[1]` pairs. -/
private theorem curvNorm_one_eq (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (G : ℝ → Torus2 → Fin 2 → Fin 2 → 𝔤) (T : ℝ) :
    curvNorm S B G 0 T 1 =
      ((∫⁻ t in Ioc 0 T, weightedTwoFormSup S B G [] (1 / 2) 0 t ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
          ∫⁻ t in Ioc 0 T, weightedTwoFormSup S B G [] 0 0 t) +
        (((∫⁻ t in Ioc 0 T, weightedTwoFormSup S B G [0] 1 0 t ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
            ∫⁻ t in Ioc 0 T, weightedTwoFormSup S B G [0] (1 / 2) 0 t) +
          ((∫⁻ t in Ioc 0 T, weightedTwoFormSup S B G [1] 1 0 t ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
            ∫⁻ t in Ioc 0 T, weightedTwoFormSup S B G [1] (1 / 2) 0 t)) := by
  have h0 : covariantDerivativeWords 0 = [[]] := rfl
  have h1 : covariantDerivativeWords 1 = [[0], [1]] := rfl
  have e1 : (((1 : ℕ) : ℝ) + 1) / 2 = 1 := by norm_num
  have e2 : ((1 : ℕ) : ℝ) / 2 = 1 / 2 := by norm_num
  rw [curvNorm_eq_Ioc, Finset.sum_range_succ, Finset.sum_range_one, h0, h1]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Nat.cast_zero, zero_add, zero_div, e1, e2]

private theorem order_one_assemble {Z₁ X₀ X₁ Z₀ Y₀ Y₁ D E₀ E₁ : ℝ≥0∞}
    (hZ : Z₁ ≤ Z₀ + E₀) (hX₀ : X₀ ≤ Y₀ + Y₁ + D * Z₀ + E₁)
    (hX₁ : X₁ ≤ Y₀ + Y₁ + D * Z₀ + E₁) :
    Z₁ + (X₀ + X₁) ≤ (2 + 2 * D) * (Z₀ + (Y₀ + Y₁)) + (E₀ + 2 * E₁) :=
  calc Z₁ + (X₀ + X₁)
      ≤ (Z₀ + E₀) + ((Y₀ + Y₁ + D * Z₀ + E₁) + (Y₀ + Y₁ + D * Z₀ + E₁)) :=
        add_le_add hZ (add_le_add hX₀ hX₁)
    _ ≤ (Z₀ + E₀) + ((Y₀ + Y₁ + D * Z₀ + E₁) + (Y₀ + Y₁ + D * Z₀ + E₁)) +
          (Z₀ + 2 * D * (Y₀ + Y₁)) := le_self_add
    _ = (2 + 2 * D) * (Z₀ + (Y₀ + Y₁)) + (E₀ + 2 * E₁) := by ring

/-- **Weighted order-one curvature norm under the rough comparison** (`κ < w < 1`).
Internal conditional helper (TeX L13412–13423). -/
theorem curvNorm_weightedCurvature_one_le_of_pointwise_le (S : YMHSetting n 𝔤 V)
    {κ w T a₀ a₁ a₂ K : ℝ} (hκw : κ < w) (hw : w < 1) (hT : 0 < T) (ha₀ : 0 ≤ a₀)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hK : 0 ≤ K) {B₀ B₁ : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B₀)
    (hF : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      ‖curvature S (B₁ t) x 0 1‖ ≤ ‖curvature S (B₀ t) x 0 1‖ + a₀ * K * t ^ (-((1 + κ) / 2)))
    (hD : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      ‖covariantGradient S.bracket (B₁ t) (fun y => curvature S (B₁ t) y 0 1) x‖ ≤
        ‖covariantGradient S.bracket (B₀ t) (fun y => curvature S (B₀ t) y 0 1) x‖ +
          a₁ * K * t ^ (-((2 + κ) / 2)) +
          a₂ * K * t ^ (-(κ / 2)) * ‖curvature S (B₀ t) x 0 1‖) :
    curvNorm S B₁ (fun t x i j => (t ^ (-(1 - w) / 2)) • curvature S (B₁ t) x i j) 0 T 1 ≤
      (2 + 2 * ENNReal.ofReal (a₂ * K * T ^ ((1 - κ) / 2))) *
          curvNorm S B₀ (fun t x i j => (t ^ (-(1 - w) / 2)) • curvature S (B₀ t) x i j) 0 T 1 +
        ((ENNReal.ofReal (a₀ * K * Real.sqrt (T ^ (w - κ) / (w - κ))) +
            ENNReal.ofReal (a₀ * K * (T ^ ((w - κ) / 2) / ((w - κ) / 2)))) +
          2 * (ENNReal.ofReal (a₁ * K * Real.sqrt (T ^ (w - κ) / (w - κ))) +
            ENNReal.ofReal (a₁ * K * (T ^ ((w - κ) / 2) / ((w - κ) / 2))))) := by
  obtain ⟨hm₀, hmd⟩ := aemeasurable_iSup_norm_curvatureWord_of_isYMFlowOn S hT hB
  have hZ := weightedCurvatureZeroPair_le_of_norm_curvature_le S B₀ B₁ (w := w) hκw hT ha₀ hK
    hm₀ hF
  have hX := weightedCurvatureWordPair_le_of_covariantGradient_le S B₀ B₁ hκw hw hT ha₁ ha₂ hK
    hm₀ hmd hD
  rw [curvNorm_one_eq, curvNorm_one_eq]
  exact order_one_assemble hZ (hX 0) (hX 1)

/-- The final prefactor `T^{(1-w)/2}` turns the explicit errors into `K T^{(1-κ)/2}` times
constants in `κ, w`. Internal conditional helper. -/
theorem rpow_mul_curvNorm_weightedCurvature_one_le_of_pointwise_le (S : YMHSetting n 𝔤 V)
    {κ w T a₀ a₁ a₂ K : ℝ} (hκw : κ < w) (hw : w < 1) (hT : 0 < T) (ha₀ : 0 ≤ a₀)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hK : 0 ≤ K) {B₀ B₁ : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B₀)
    (hF : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      ‖curvature S (B₁ t) x 0 1‖ ≤ ‖curvature S (B₀ t) x 0 1‖ + a₀ * K * t ^ (-((1 + κ) / 2)))
    (hD : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      ‖covariantGradient S.bracket (B₁ t) (fun y => curvature S (B₁ t) y 0 1) x‖ ≤
        ‖covariantGradient S.bracket (B₀ t) (fun y => curvature S (B₀ t) y 0 1) x‖ +
          a₁ * K * t ^ (-((2 + κ) / 2)) +
          a₂ * K * t ^ (-(κ / 2)) * ‖curvature S (B₀ t) x 0 1‖) :
    ENNReal.ofReal (T ^ ((1 - w) / 2)) *
        curvNorm S B₁ (fun t x i j => (t ^ (-(1 - w) / 2)) • curvature S (B₁ t) x i j) 0 T 1 ≤
      (2 + 2 * ENNReal.ofReal (a₂ * K * T ^ ((1 - κ) / 2))) *
          (ENNReal.ofReal (T ^ ((1 - w) / 2)) *
            curvNorm S B₀ (fun t x i j => (t ^ (-(1 - w) / 2)) • curvature S (B₀ t) x i j)
              0 T 1) +
        ENNReal.ofReal ((a₀ + 2 * a₁) * K * T ^ ((1 - κ) / 2) *
          ((Real.sqrt (w - κ))⁻¹ + 2 / (w - κ))) := by
  have hs0 : 0 ≤ Real.sqrt (T ^ (w - κ) / (w - κ)) := Real.sqrt_nonneg _
  have hq0 : 0 ≤ T ^ ((w - κ) / 2) / ((w - κ) / 2) :=
    div_nonneg (Real.rpow_nonneg hT.le _) (by linarith)
  have hT2 : T ^ (w - κ) = (T ^ ((w - κ) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]
    congr 1
    push_cast
    ring
  have hsq : Real.sqrt (T ^ (w - κ) / (w - κ)) =
      T ^ ((w - κ) / 2) * (Real.sqrt (w - κ))⁻¹ := by
    rw [hT2, div_eq_mul_inv ((T ^ ((w - κ) / 2)) ^ 2) (w - κ), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (Real.rpow_nonneg hT.le _), Real.sqrt_inv]
  have hq : T ^ ((w - κ) / 2) / ((w - κ) / 2) = T ^ ((w - κ) / 2) * (2 / (w - κ)) := by
    rw [div_div_eq_mul_div, mul_div_assoc]
  have hTT : T ^ ((1 - w) / 2) * T ^ ((w - κ) / 2) = T ^ ((1 - κ) / 2) := by
    rw [← Real.rpow_add hT]
    congr 1
    ring
  have hReal : T ^ ((1 - w) / 2) * ((a₀ + 2 * a₁) * K *
        (Real.sqrt (T ^ (w - κ) / (w - κ)) + T ^ ((w - κ) / 2) / ((w - κ) / 2))) =
      (a₀ + 2 * a₁) * K * T ^ ((1 - κ) / 2) * ((Real.sqrt (w - κ))⁻¹ + 2 / (w - κ)) := by
    rw [hsq, hq, ← hTT]
    ring
  have hE : (ENNReal.ofReal (a₀ * K * Real.sqrt (T ^ (w - κ) / (w - κ))) +
        ENNReal.ofReal (a₀ * K * (T ^ ((w - κ) / 2) / ((w - κ) / 2)))) +
      2 * (ENNReal.ofReal (a₁ * K * Real.sqrt (T ^ (w - κ) / (w - κ))) +
        ENNReal.ofReal (a₁ * K * (T ^ ((w - κ) / 2) / ((w - κ) / 2)))) =
      ENNReal.ofReal ((a₀ + 2 * a₁) * K *
        (Real.sqrt (T ^ (w - κ) / (w - κ)) + T ^ ((w - κ) / 2) / ((w - κ) / 2))) := by
    have h0s := mul_nonneg (mul_nonneg ha₀ hK) hs0
    have h0q := mul_nonneg (mul_nonneg ha₀ hK) hq0
    have h1s := mul_nonneg (mul_nonneg ha₁ hK) hs0
    have h1q := mul_nonneg (mul_nonneg ha₁ hK) hq0
    rw [← ENNReal.ofReal_add h0s h0q, ← ENNReal.ofReal_add h1s h1q,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_add (add_nonneg h0s h0q)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (add_nonneg h1s h1q))]
    congr 1
    ring
  have hPE : ENNReal.ofReal (T ^ ((1 - w) / 2)) *
      ((ENNReal.ofReal (a₀ * K * Real.sqrt (T ^ (w - κ) / (w - κ))) +
        ENNReal.ofReal (a₀ * K * (T ^ ((w - κ) / 2) / ((w - κ) / 2)))) +
      2 * (ENNReal.ofReal (a₁ * K * Real.sqrt (T ^ (w - κ) / (w - κ))) +
        ENNReal.ofReal (a₁ * K * (T ^ ((w - κ) / 2) / ((w - κ) / 2))))) =
      ENNReal.ofReal ((a₀ + 2 * a₁) * K * T ^ ((1 - κ) / 2) *
        ((Real.sqrt (w - κ))⁻¹ + 2 / (w - κ))) := by
    rw [hE, ← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _), hReal]
  refine (mul_le_mul' le_rfl (curvNorm_weightedCurvature_one_le_of_pointwise_le S hκw hw hT
    ha₀ ha₁ ha₂ hK hB hF hD)).trans ?_
  rw [mul_add (ENNReal.ofReal (T ^ ((1 - w) / 2))), hPE]
  exact add_le_add (mul_left_comm _ _ _).le le_rfl

/-- The same bound fed by the rough construction's pointwise comparison
(`exists_rough_yangMills_on_admissible_horizon`, its `hCurv` conjunct). Internal helper. -/
theorem rpow_mul_curvNorm_weightedCurvature_one_le_of_rough_comparison (S : YMHSetting n 𝔤 V)
    {κ w T K : ℝ} (hκw : κ < w) (hw : w < 1) (hT : 0 < T) (hK : 0 ≤ K)
    {B B₁ : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    (hpt : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      ‖curvature S (B₁ t) x 0 1‖ ≤ ‖curvature S (B t) x 0 1‖ +
          (2 + ‖S.bracket.toContinuousBilinearMap‖) * ((2 * K) * t ^ (-((1 + κ) / 2))) ∧
        ‖covariantGradient S.bracket (B₁ t) (fun y => curvature S (B₁ t) y 0 1) x‖ ≤
          ‖covariantGradient S.bracket (B t) (fun y => curvature S (B t) y 0 1) x‖ +
            2 * ((2 + 4 * ‖S.bracket.toContinuousBilinearMap‖ +
              ‖S.bracket.toContinuousBilinearMap‖ ^ 2) * ((2 * K) * t ^ (-((2 + κ) / 2)))) +
            2 * (‖S.bracket.toContinuousBilinearMap‖ * ((2 * K) * t ^ (-(κ / 2)))) *
              ‖curvature S (B t) x 0 1‖) :
    ENNReal.ofReal (T ^ ((1 - w) / 2)) *
        curvNorm S B₁ (fun t x i j => (t ^ (-(1 - w) / 2)) • curvature S (B₁ t) x i j) 0 T 1 ≤
      (2 + 2 * ENNReal.ofReal (2 * ‖S.bracket.toContinuousBilinearMap‖ * 2 * K *
          T ^ ((1 - κ) / 2))) *
          (ENNReal.ofReal (T ^ ((1 - w) / 2)) *
            curvNorm S B (fun t x i j => (t ^ (-(1 - w) / 2)) • curvature S (B t) x i j) 0 T 1) +
        ENNReal.ofReal (((2 + ‖S.bracket.toContinuousBilinearMap‖) * 2 +
            2 * (2 * (2 + 4 * ‖S.bracket.toContinuousBilinearMap‖ +
              ‖S.bracket.toContinuousBilinearMap‖ ^ 2) * 2)) * K * T ^ ((1 - κ) / 2) *
          ((Real.sqrt (w - κ))⁻¹ + 2 / (w - κ))) :=
  rpow_mul_curvNorm_weightedCurvature_one_le_of_pointwise_le S hκw hw hT
    (a₀ := (2 + ‖S.bracket.toContinuousBilinearMap‖) * 2)
    (a₁ := 2 * (2 + 4 * ‖S.bracket.toContinuousBilinearMap‖ +
      ‖S.bracket.toContinuousBilinearMap‖ ^ 2) * 2)
    (a₂ := 2 * ‖S.bracket.toContinuousBilinearMap‖ * 2) (by positivity) (by positivity)
    (by positivity) hK hB
    (fun t ht x => (hpt t ht x).1.trans_eq (by ring))
    (fun t ht x => (hpt t ht x).2.trans_eq (by ring))

end YangMillsGlobal

end
