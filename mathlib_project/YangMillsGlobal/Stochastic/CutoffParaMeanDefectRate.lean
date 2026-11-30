/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffParaMeanDefectFour

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.Abel
import YangMillsGlobal.LocalTheory.WeightedSpaces

/-! # The cutoff rate of the subtracted paracontrolled mean -/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace TensorProduct Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

universe uΩ

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Point" => (ℝ × Torus2)
local notation "Y₂" => (NoiseSpace 𝔤 V ⊗[ℝ] NoiseSpace 𝔤 V)

private noncomputable abbrev paraRateTimeMeasure (T : ℝ) : Measure ℝ :=
  volume.restrict (Icc 0 T)

private noncomputable abbrev paraRateProductMeasure (T : ℝ) : Measure Point :=
  (paraRateTimeMeasure T).prod (volume : Measure Torus2)

private noncomputable abbrev paraRateMixedNorm {E : Type*} [NormedAddCommGroup E]
    (T q : ℝ) (f : ℝ → Torus2 → E) : ℝ≥0∞ :=
  eLpNorm (fun t => eLpNorm (f t) ⊤ volume) (ENNReal.ofReal q) (paraRateTimeMeasure T)

private theorem paraRate_log_memLp {q : ℝ} (hq : 0 < q) :
    MemLp Real.log (ENNReal.ofReal q) (paraRateTimeMeasure 1) := by
  let d : ℝ := 1 / (2 * q)
  have hd : 0 < d := div_pos zero_lt_one (mul_pos zero_lt_two hq)
  have hdq : -d * q = -(1 / 2 : ℝ) := by dsimp only [d]; field_simp
  have hm : AEStronglyMeasurable Real.log (paraRateTimeMeasure 1) :=
    Real.measurable_log.aestronglyMeasurable
  refine (integrable_norm_rpow_iff hm (by simp [hq]) ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_ofReal hq.le]
  have hP : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hP' : Integrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (paraRateTimeMeasure 1) := by
    rw [paraRateTimeMeasure, ← restrict_Ioc_eq_restrict_Icc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hP
  refine (hP'.const_mul (d⁻¹ ^ q)).mono'
    ((Real.measurable_log.norm.pow_const q).aestronglyMeasurable) ?_
  have htime : ∀ᵐ t ∂paraRateTimeMeasure 1, t ∈ Ioc (0 : ℝ) 1 := by
    rw [paraRateTimeMeasure, ← restrict_Ioc_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [htime] with t ht
  have ha : ‖Real.log t‖ ≤ t ^ (-d) / d := by
    rw [Real.norm_of_nonpos (Real.log_nonpos ht.1.le ht.2)]
    exact neg_le.mp (by simpa only [neg_div] using Real.neg_rpow_div_le_log ht.1.le hd)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  calc
    _ ≤ (t ^ (-d) / d) ^ q := Real.rpow_le_rpow (norm_nonneg _) ha hq.le
    _ = d⁻¹ ^ q * t ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg ht.1.le _) (inv_nonneg.mpr hd.le),
        ← Real.rpow_mul ht.1.le, hdq, mul_comm]

private theorem paraRate_constSpace_norm {E : Type*} [NormedAddCommGroup E]
    {T q : ℝ} (f : ℝ → E) (hf : AEStronglyMeasurable f (paraRateTimeMeasure T)) :
    paraRateMixedNorm T q (fun t _ => f t) =
      eLpNorm f (ENNReal.ofReal q) (paraRateTimeMeasure T) := by
  have h (t : ℝ) : eLpNorm (fun _ : Torus2 => f t) ⊤ volume = ‖f t‖ₑ := by
    rw [eLpNorm_const _ ENNReal.top_ne_zero (NeZero.ne (volume : Measure Torus2))]
    simp
  simp only [paraRateMixedNorm, h]
  exact eLpNorm_enorm f hf

private noncomputable def paraRateFlatLimit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : ℝ → ℝ) (v : E) (i l : Fin 2) (t : ℝ) (_x : Torus2) : E :=
  ((if i = l then (4 : ℝ)⁻¹ else 0) * (b t + (8 * Real.pi)⁻¹ * Real.log t)) • v

private theorem paraRate_flatLimit_control {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℝ → ℝ} (hb : MemLp b ⊤ (volume.restrict (Ici 0))) {q : ℝ} (hq : 0 < q) (v : E) :
    ∃ B > (0 : ℝ), ∀ {T : ℝ}, T ≤ 1 → ∀ i l : Fin 2,
      AEStronglyMeasurable (Function.uncurry (paraRateFlatLimit b v i l))
        (paraRateProductMeasure T) ∧
      paraRateMixedNorm T q (paraRateFlatLimit b v i l) ≤ ENNReal.ofReal B := by
  let G (t : ℝ) := b t + (8 * Real.pi)⁻¹ * Real.log t
  let p := ENNReal.ofReal q
  have hμ : paraRateTimeMeasure 1 ≤ volume.restrict (Ici 0) :=
    Measure.restrict_mono Icc_subset_Ici_self le_rfl
  have hb' : MemLp b p (paraRateTimeMeasure 1) := (hb.mono_measure hμ).mono_exponent le_top
  have hG : MemLp G p (paraRateTimeMeasure 1) :=
    hb'.add ((paraRate_log_memLp hq).const_mul (8 * Real.pi)⁻¹)
  let M := eLpNorm G p (paraRateTimeMeasure 1)
  have hM : M ≠ ⊤ := hG.eLpNorm_ne_top
  let B := 1 + M.toReal * ‖v‖
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro T hT i l
  let a : ℝ := if i = l then (4 : ℝ)⁻¹ else 0
  have ha : a ∈ Icc 0 1 := by dsimp only [a]; split_ifs <;> norm_num
  let μ := paraRateTimeMeasure T
  have hμ' : μ ≤ paraRateTimeMeasure 1 := Measure.restrict_mono (Icc_subset_Icc_right hT) le_rfl
  have hm : AEStronglyMeasurable G μ := hG.aestronglyMeasurable.mono_measure hμ'
  let f (t : ℝ) := (a * G t) • v
  have hf : AEStronglyMeasurable f μ :=
    (hm.const_mul a).smul (aestronglyMeasurable_const (b := v))
  refine ⟨hf.comp_fst, ?_⟩
  change paraRateMixedNorm T q (fun t _ => f t) ≤ _
  rw [paraRate_constSpace_norm f hf]
  have he : ∀ t, ‖f t‖ₑ ≤ ‖(‖v‖ • G) t‖ₑ := by
    intro t
    rw [← ofReal_norm, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    change ‖(a * G t) • v‖ ≤ ‖‖v‖ * G t‖
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ha.1,
      abs_norm, mul_comm ‖v‖]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) ha.2) (norm_nonneg _)
  calc
    _ ≤ eLpNorm (‖v‖ • G) p μ := eLpNorm_mono_enorm hf he
    _ ≤ eLpNorm (‖v‖ • G) p (paraRateTimeMeasure 1) := eLpNorm_mono_measure _ hμ'
    _ = ENNReal.ofReal (M.toReal * ‖v‖) := by
      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_norm]
      change ENNReal.ofReal ‖v‖ * M = _
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hM, mul_comm]
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)

private theorem paraRate_ae_time (T : ℝ) :
    ∀ᵐ p ∂paraRateProductMeasure T, p.1 ∈ Ioc 0 T := by
  have h : ∀ᵐ t ∂paraRateTimeMeasure T, t ∈ Ioc 0 T := by
    rw [paraRateTimeMeasure, ← restrict_Ioc_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioc
  exact Measure.quasiMeasurePreserving_fst.ae h

private theorem paraRate_covariant_limit {E : Type*} [NormedAddCommGroup E]
    {T q A : ℝ} (hT : 0 < T) (hq : 0 < q) (hA : 0 ≤ A)
    (r : ℕ → ℝ → Torus2 → E) (b : ℕ → ℝ) (hb : ∀ m, 0 ≤ b m)
    (hm : ∀ m, AEStronglyMeasurable (Function.uncurry (r m)) (paraRateProductMeasure T))
    (hlim : ∀ t ∈ Ioc 0 T, ∀ x, ∃ g : E, Tendsto (fun m => r m t x) atTop (𝓝 g) ∧
      ∀ m, T ^ (1 / q) * ‖r m t x - g‖ ≤ A * b m) :
    ∃ g : ℝ → Torus2 → E,
      AEStronglyMeasurable (Function.uncurry g) (paraRateProductMeasure T) ∧
      ∀ m, paraRateMixedNorm T q (r m - g) ≤ ENNReal.ofReal (A * b m) := by
  classical
  choose z hz hbound using fun t : Ioc (0 : ℝ) T => hlim t.1 t.2
  let g (t : ℝ) (x : Torus2) := if ht : t ∈ Ioc 0 T then z ⟨t, ht⟩ x else 0
  have hg : AEStronglyMeasurable (Function.uncurry g) (paraRateProductMeasure T) := by
    apply aestronglyMeasurable_of_tendsto_ae atTop hm
    filter_upwards [paraRate_ae_time T] with p hp
    simpa only [Function.uncurry, g, dite_eq_left hp] using hz ⟨p.1, hp⟩ p.2
  refine ⟨g, hg, fun m => para_mixed_le_scaled hT hq (mul_nonneg hA (hb m)) (r m - g)
    ((hm m).sub hg) fun t ht x => ?_⟩
  simpa only [Pi.sub_apply, g, dite_eq_left ht] using hbound ⟨t, ht⟩ x m

private theorem paraRate_parameters :
    ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), kappaOf ϰ ∈ Ioo 0 (1 / 8) ∧
      kappaOf ϰ ≤ thetaOf ϰ ∧ thetaOf ϰ ≤ 1 / 2 := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < (1 / 8))] with ϰ h
  have h₁ : ϰ ≤ 1 := h.2.le.trans (by norm_num)
  have hk : kappaOf ϰ ≤ ϰ := pow_le_of_le_one h.1.le h₁ (by decide : (64 : ℕ) ≠ 0)
  have hθ : thetaOf ϰ ≤ ϰ := pow_le_of_le_one h.1.le h₁ (by decide : (16 : ℕ) ≠ 0)
  exact ⟨⟨pow_pos h.1 _, hk.trans_lt h.2⟩,
    pow_le_pow_of_le_one h.1.le h₁ (by decide : (16 : ℕ) ≤ 64),
    hθ.trans (h.2.le.trans (by norm_num))⟩

private theorem paraRate_admissible_mono {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}
    {Ω : Type uΩ} [MeasurableSpace Ω] (I : Inputs S χ Ω) {C₀ ϰ T₀ T₁ : ℝ}
    (hI : I.Admissible C₀ ϰ T₀) (hT : T₀ ≤ T₁) : I.Admissible C₀ ϰ T₁ :=
  ⟨hI.1, hI.2.1, ⟨hI.2.2.1.1, hI.2.2.1.2.trans hT⟩, hI.2.2.2⟩

private theorem paraRate_assemble {E : Type*} [NormedAddCommGroup E]
    {T q L C₁ C₂ D B : ℝ} (hq : 1 ≤ q) (hL : 1 ≤ L)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (M R H : ℕ → ℝ → Torus2 → E) (g J : ℝ → Torus2 → E) (e : ℕ → ℝ)
    (he : ∀ m, e m ∈ Icc 0 1) (hMean : ∀ m, M m = R m + (H m + J))
    (hRm : ∀ m, AEStronglyMeasurable (Function.uncurry (R m)) (paraRateProductMeasure T))
    (hHm : ∀ m, AEStronglyMeasurable (Function.uncurry (H m)) (paraRateProductMeasure T))
    (hg : AEStronglyMeasurable (Function.uncurry g) (paraRateProductMeasure T))
    (hJ : AEStronglyMeasurable (Function.uncurry J) (paraRateProductMeasure T)) :
    let N := paraRateMixedNorm (E := E) T q
    (⨆ m, N (R m)) ≤ ENNReal.ofReal (C₁ * L) →
    (∀ m, N (R m - g) ≤ ENNReal.ofReal (C₂ * L * e m)) →
    (∀ m, N (H m) ≤ ENNReal.ofReal (D * e m)) →
    N J ≤ ENNReal.ofReal B →
    ∃ f : ℝ → Torus2 → E,
      (∀ m, AEStronglyMeasurable (Function.uncurry (M m)) (paraRateProductMeasure T)) ∧
      AEStronglyMeasurable (Function.uncurry f) (paraRateProductMeasure T) ∧
      (⨆ m, N (M m)) ≤ ENNReal.ofReal ((C₁ + C₂ + D + B) * L) ∧
      ∀ m, N (M m - f) ≤ ENNReal.ofReal ((C₁ + C₂ + D + B) * L * e m) := by
  intro N hRsup hgRate hHnorm hJnorm
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  let f := g + J
  have hf : AEStronglyMeasurable (Function.uncurry f) (paraRateProductMeasure T) := hg.add hJ
  have hSum (m : ℕ) :
      AEStronglyMeasurable (Function.uncurry (H m + J)) (paraRateProductMeasure T) :=
    (hHm m).add hJ
  have hMm (m : ℕ) : AEStronglyMeasurable (Function.uncurry (M m)) (paraRateProductMeasure T) := by
    rw [hMean]
    exact (hRm m).add (hSum m)
  refine ⟨f, hMm, hf, iSup_le fun m => ?_, fun m => ?_⟩
  · rw [hMean]
    have hRnorm : N (R m) ≤ ENNReal.ofReal (C₁ * L) :=
      (le_iSup (fun k => N (R k)) m).trans hRsup
    have h1 := para_mixed_add_le (T := T) hq (hRm m) (hSum m)
    have h2 := para_mixed_add_le (T := T) hq (hHm m) hJ
    calc
      _ ≤ N (R m) + (N (H m) + N J) := h1.trans (add_le_add le_rfl h2)
      _ ≤ ENNReal.ofReal (C₁ * L) + (ENNReal.ofReal (D * e m) + ENNReal.ofReal B) :=
        add_le_add hRnorm (add_le_add (hHnorm m) hJnorm)
      _ = ENNReal.ofReal (C₁ * L + (D * e m + B)) := by
        rw [ENNReal.ofReal_add (mul_nonneg hC₁ hL₀) (add_nonneg (mul_nonneg hD (he m).1) hB),
          ENNReal.ofReal_add (mul_nonneg hD (he m).1) hB]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have h1 := mul_le_of_le_one_right hD (he m).2
        have h2 := le_mul_of_one_le_right (add_nonneg hD hB) hL
        nlinarith only [h1, h2, mul_nonneg hC₂ hL₀])
  · have heq : M m - f = (R m - g) + H m := by
      rw [hMean]
      dsimp only [f]
      abel
    rw [heq]
    have hrm : AEStronglyMeasurable (Function.uncurry (R m - g)) (paraRateProductMeasure T) :=
      (hRm m).sub hg
    calc
      _ ≤ N (R m - g) + N (H m) := para_mixed_add_le (T := T) hq hrm (hHm m)
      _ ≤ ENNReal.ofReal (C₂ * L * e m) + ENNReal.ofReal (D * e m) :=
        add_le_add (hgRate m) (hHnorm m)
      _ = ENNReal.ofReal (C₂ * L * e m + D * e m) := by
        rw [ENNReal.ofReal_add (mul_nonneg (mul_nonneg hC₂ hL₀) (he m).1) (mul_nonneg hD (he m).1)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        rw [← add_mul]
        apply mul_le_mul_of_nonneg_right _ (he m).1
        have h1 := le_mul_of_one_le_right hD hL
        nlinarith only [h1, mul_nonneg hC₁ hL₀, mul_nonneg hB hL₀])

section Fields

variable {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ} {Ω : Type uΩ} [MeasurableSpace Ω]

private noncomputable def paraRateFlatField
    (I : Inputs S χ Ω) (ϰ : ℝ) (i l : Fin 2) (n₀ m : ℕ) (t : ℝ) (x : Torus2) : Y₂ :=
  let ε := ((2 : ℝ) ^ m)⁻¹
  (flatExplicitResonantCovariance I.ρ χ (thetaOf ϰ) ε n₀ t x i l -
    (if i = l then (sigmaSq I.ρ ε + cRho I.ρ ε) / 4 else 0)) • noiseCovarianceTensor 𝔤 V

private noncomputable def paraRateCovariantField
    (I : Inputs S χ Ω) (ϰ : ℝ) (i l : Fin 2) (n₀ m : ℕ) : ℝ → Torus2 → Y₂ :=
  paraMeanDefect I ϰ i l m - paraRateFlatField I ϰ i l n₀ m

private noncomputable def paraRateFlatError
    (I : Inputs S χ Ω) (ϰ : ℝ) (b : ℝ → ℝ) (i l : Fin 2) (n₀ m : ℕ) (t : ℝ) (x : Torus2) : Y₂ :=
  let ε := ((2 : ℝ) ^ m)⁻¹
  (flatExplicitResonantCovariance I.ρ χ (thetaOf ϰ) ε n₀ t x i l -
    (if i = l then (4 : ℝ)⁻¹ else 0) *
      (sigmaSq I.ρ ε + cRho I.ρ ε + b t + (8 * Real.pi)⁻¹ * Real.log t)) • noiseCovarianceTensor 𝔤 V

private theorem paraRate_mean_split
    (I : Inputs S χ Ω) (ϰ : ℝ) (b : ℝ → ℝ) (i l : Fin 2) (n₀ m : ℕ) :
    paraMeanDefect I ϰ i l m = paraRateCovariantField I ϰ i l n₀ m +
      (paraRateFlatError I ϰ b i l n₀ m + paraRateFlatLimit b (noiseCovarianceTensor 𝔤 V) i l) := by
  have h :
      paraRateFlatField I ϰ i l n₀ m =
        paraRateFlatError I ϰ b i l n₀ m + paraRateFlatLimit b (noiseCovarianceTensor 𝔤 V) i l := by
    funext t x
    simp only [paraRateFlatField, paraRateFlatError, paraRateFlatLimit, Pi.add_apply]
    rw [← add_smul]
    congr 1
    split_ifs <;> ring
  rw [← h, paraRateCovariantField, sub_add_cancel]

end Fields

private theorem paraRate_covariant_control (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128), ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ),
        ∀ {Ω : Type uΩ} [MeasurableSpace Ω] (I : Inputs S χ Ω),
          I.Admissible C₀ ϰ T₀ → ∀ i l : Fin 2, ∀ n₀ : ℕ, lowDyadicScale I.T = (2 : ℝ) ^ n₀ →
            let κ := kappaOf ϰ
            let N := paraRateMixedNorm (E := Y₂) I.T (8 / κ)
            let L := I.T ^ (-3 * deltaLossOf ϰ)
            let R := paraRateCovariantField I ϰ i l n₀
            (∀ m, AEStronglyMeasurable (Function.uncurry (R m)) (paraRateProductMeasure I.T)) ∧
            (⨆ m, N (R m)) ≤ ENNReal.ofReal (C₁ * L) ∧
            ∃ g : ℝ → Torus2 → Y₂,
              AEStronglyMeasurable (Function.uncurry g) (paraRateProductMeasure I.T) ∧
              ∀ m, N (R m - g) ≤ ENNReal.ofReal (C₂ * L * (((2 : ℝ) ^ m)⁻¹) ^ (κ / 8)) := by
  have hRem := remainingCovariantRate.{uΩ} S hχ
  have hLim := paraCovariantBandSum_exists_limit.{uΩ} S hχ
  unfold RemainingCovariantRate UniformBound at hRem
  unfold UniformBound at hLim
  filter_upwards [hRem, hLim, eventually_paraMeanDefect_eq_band_sum.{uΩ} S hχ]
    with C₀ hRem hLim hId
  filter_upwards [hRem, hLim, hId, paraRate_parameters] with ϰ hRem hLim hId hParam
  obtain ⟨T₁, hT₁, C₁, hC₁, hRem⟩ := hRem
  obtain ⟨T₂, hT₂, C₂, hC₂, hLim⟩ := hLim
  obtain ⟨T₃, hT₃, hId⟩ := hId
  obtain ⟨hκ, _, hθ₁⟩ := hParam
  refine ⟨min T₁ (min T₂ T₃), ⟨lt_min hT₁.1 (lt_min hT₂.1 hT₃.1),
    (min_le_left _ _).trans hT₁.2⟩, C₁, hC₁, C₂, hC₂, ?_⟩
  intro Ω _ I hI i l n₀ hn₀ κ N L R
  have hI₁ := paraRate_admissible_mono I hI (min_le_left T₁ (min T₂ T₃))
  have hI₂ := paraRate_admissible_mono I hI ((min_le_right T₁ (min T₂ T₃)).trans (min_le_left _ _))
  have hI₃ := paraRate_admissible_mono I hI ((min_le_right T₁ (min T₂ T₃)).trans (min_le_right _ _))
  have hT := hI.2.2.1.1
  have hT₁' : I.T ≤ 1 := hI₁.2.2.1.2.trans (hT₁.2.trans (by norm_num))
  have hκ₁ : κ < 1 := hκ.2.trans (by norm_num)
  have hRc : MixedNormControl I.T (8 / κ) R (C₁ * L) (C₁ * L) (κ / 8) :=
    hRem I hI₁ i l n₀ hn₀
  obtain ⟨hRm, hRsup, _⟩ := hRc
  have hPoint (t : ℝ) (ht : t ∈ Ioc 0 I.T) (x : Torus2) (m : ℕ) :
      R m t x = paraCovariantBandSum I ϰ m i l (t, x) := by
    have h := hId I hI₃ hκ.1 hκ₁ hθ₁ m i l (t, x) ht
    simp only [R, paraRateCovariantField, paraRateFlatField, Pi.sub_apply]
    rw [h, paraFlatResonant_eq_capped_sum S hI.2.2.2.1 hχ hn₀ hθ₁ m i l (t, x)
      ⟨ht.1.le, ht.2.trans hT₁'⟩]
    exact add_sub_cancel_right _ _
  let e (m : ℕ) := (((2 : ℝ) ^ m)⁻¹) ^ (κ / 8)
  have he₀ (m : ℕ) : 0 ≤ e m := by dsimp only [e]; positivity
  refine ⟨hRm, hRsup, paraRate_covariant_limit hT (div_pos (by norm_num) hκ.1)
    (mul_nonneg hC₂.le (Real.rpow_nonneg hT.le _)) R e he₀ hRm ?_⟩
  intro t ht x
  obtain ⟨z, hz, hrate⟩ := hLim I hI₂ i l (t, x) ⟨ht.1.le, ht.2⟩
  refine ⟨z, hz.congr' (Eventually.of_forall fun m => (hPoint t ht x m).symm), fun m => ?_⟩
  rw [hPoint t ht x m]
  exact hrate m

/-- Internal (#106). The renormalized paracontrolled mean defects are jointly measurable, bounded
by `C·T^{−3δ}` in `L^{8/κ}_t L^∞_x`, and converge to a measurable limit at the rate
`C·T^{−3δ}·(2^{−m})^{κ/8}`. -/
theorem cutoffParaMeanDefect_rate (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (_hχ : χ ∈ dyadicCutoffClass) :
    UniformBound S χ (fun I ϰ C =>
      let q := 8 / kappaOf ϰ
      let N := fun g : ℝ → Torus2 → Y₂ =>
        eLpNorm (fun t => eLpNorm (g t) ⊤ volume)
          (ENNReal.ofReal q) (volume.restrict (Icc 0 I.T))
      ∀ i l : Fin 2, ∃ f : ℝ → Torus2 → Y₂,
        (∀ m, AEStronglyMeasurable (Function.uncurry (paraMeanDefect I ϰ i l m))
          ((volume.restrict (Icc 0 I.T)).prod (volume : Measure Torus2))) ∧
        AEStronglyMeasurable (Function.uncurry f)
          ((volume.restrict (Icc 0 I.T)).prod (volume : Measure Torus2)) ∧
        (⨆ m, N (paraMeanDefect I ϰ i l m)) ≤
          ENNReal.ofReal (C * I.T ^ (-3 * deltaLossOf ϰ)) ∧
        ∀ m : ℕ, N (paraMeanDefect I ϰ i l m - f) ≤
          ENNReal.ofReal (C * I.T ^ (-3 * deltaLossOf ϰ) *
            (((2 : ℝ) ^ m)⁻¹) ^ (kappaOf ϰ / 8))) := by
  unfold UniformBound
  filter_upwards [paraRate_covariant_control S _hχ] with C₀ hCov
  filter_upwards [hCov, paraRate_parameters] with ϰ hCov hParam
  obtain ⟨T₀, hT₀, C₁, hC₁, C₂, hC₂, hCov⟩ := hCov
  obtain ⟨hκ, hκθ, hθ₁⟩ := hParam
  let κ := kappaOf ϰ
  let q := 8 / κ
  let ν := κ / 16
  have hq : 1 < q := (lt_div_iff₀ hκ.1).2 (by linarith [hκ.2])
  have hq₀ := zero_lt_one.trans hq
  have hθ : 0 < thetaOf ϰ := hκ.1.trans_le hκθ
  have hν : 0 < ν := div_pos hκ.1 (by norm_num)
  have hνq : ν < 1 / q := by
    dsimp only [q, ν]
    rw [one_div, inv_div]
    linarith [hκ.1]
  have hνθ : ν < thetaOf ϰ := (show ν < κ by dsimp only [ν]; linarith [hκ.1]).trans_le hκθ
  obtain ⟨Cflat, hCflat, b, hb, hFlat⟩ := exists_uniform_flatParaMeanDefect_rate (F := Y₂)
    _hχ hθ (hθ₁.trans_lt (by norm_num)) hq hν hνq hνθ
  let σ := noiseCovarianceTensor 𝔤 V
  obtain ⟨B, hB, hCorrection⟩ := paraRate_flatLimit_control hb hq₀ σ
  let D := Cflat * ‖σ‖
  have hD : 0 ≤ D := mul_nonneg hCflat.le (norm_nonneg σ)
  let C := C₁ + C₂ + D + B
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨T₀, hT₀, C, hC, ?_⟩
  intro Ω _ I hI _ N i l
  have hT := hI.2.2.1.1
  have hT' := hI.2.2.1.2.trans hT₀.2
  have hT₁ : I.T ≤ 1 := hT'.trans (by norm_num)
  obtain ⟨n₀, hn₀⟩ := exists_lowDyadicScale_eq_two_pow hT hT'
  let L := I.T ^ (-3 * deltaLossOf ϰ)
  have hδ : 0 ≤ deltaLossOf ϰ := by unfold deltaLossOf; positivity
  have hL : 1 ≤ L := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hT hT₁
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hδ)
  let e (m : ℕ) := (((2 : ℝ) ^ m)⁻¹) ^ (κ / 8)
  have he (m : ℕ) : e m ∈ Icc 0 1 := by
    refine ⟨by dsimp only [e]; positivity, Real.rpow_le_one (by positivity) ?_
      (div_nonneg hκ.1.le (by norm_num))⟩
    exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  let M := paraMeanDefect I ϰ i l
  let R := paraRateCovariantField I ϰ i l n₀
  let H := paraRateFlatError I ϰ b i l n₀
  let J := paraRateFlatLimit b σ i l
  obtain ⟨hRm, hRsup, g, hg, hgRate⟩ := hCov I hI i l n₀ hn₀
  have hH (m : ℕ) :
      AEStronglyMeasurable (Function.uncurry (H m)) (paraRateProductMeasure I.T) ∧
      N (H m) ≤ ENNReal.ofReal (D * e m) := by
    have h := hFlat hT hT' hn₀ hI.2.2.2.1 m i l σ
    refine ⟨h.1, h.2.trans_eq ?_⟩
    congr 1
    have hn : 2 * ν = κ / 8 := by dsimp only [ν]; ring
    rw [hn]
    dsimp only [D, e]
    ring
  obtain ⟨hJ, hJnorm⟩ := hCorrection hT₁ i l
  exact paraRate_assemble hq.le hL hC₁.le hC₂.le hD hB.le M R H g J e he
    (paraRate_mean_split I ϰ b i l n₀) hRm (fun m => (hH m).1) hg hJ
    hRsup hgRate (fun m => (hH m).2) hJnorm

end YangMillsGlobal.Proofs.CutoffEnhancement

end
