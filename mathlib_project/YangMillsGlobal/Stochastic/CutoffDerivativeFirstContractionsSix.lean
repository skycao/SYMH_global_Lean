/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffDerivativeFirstContractionsFive

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.WeightedSpaces
import YangMillsGlobal.Stochastic.CutoffLinearModSolNorm
import YangMillsGlobal.Stochastic.CutoffVarianceDefect

/-! # Resonant summation for the first two cubic contractions -/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace TensorProduct Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

variable {n : ℕ} {𝔤 V Ω : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y
local notation "d" => (fun j : ℕ => (2 : ℝ) ^ j)

private theorem mean_admissible_mono (I : Inputs S χ Ω) {C₀ ϰ T₀ U : ℝ}
    (hI : I.Admissible C₀ ϰ T₀) (h : T₀ ≤ U) : I.Admissible C₀ ϰ U :=
  ⟨hI.1, hI.2.1, ⟨hI.2.2.1.1, hI.2.2.1.2.trans h⟩, hI.2.2.2⟩

private theorem mean_small_parameters {ϰ : ℝ} (hϰ : 0 < ϰ) (hϰ' : ϰ ≤ 1 / 2) :
    0 < thetaOf ϰ ∧ thetaOf ϰ ≤ 1 / 8 ∧
      0 ≤ kappaOf ϰ ∧ kappaOf ϰ ≤ thetaOf ϰ / 32 := by
  have h₁ : ϰ ≤ 1 := hϰ'.trans (by norm_num)
  have ht : ϰ ^ (16 : ℕ) ≤ ϰ ^ (3 : ℕ) :=
    pow_le_pow_of_le_one hϰ.le h₁ (by decide)
  have hk : ϰ ^ (48 : ℕ) ≤ ϰ ^ (5 : ℕ) :=
    pow_le_pow_of_le_one hϰ.le h₁ (by decide)
  have ht' := pow_le_pow_left₀ hϰ.le hϰ' 3
  have hk' := pow_le_pow_left₀ hϰ.le hϰ' 5
  norm_num at ht' hk'
  refine ⟨pow_pos hϰ _, ht.trans ht', pow_nonneg hϰ.le _, ?_⟩
  unfold kappaOf thetaOf
  rw [show (64 : ℕ) = 16 + 48 by decide, pow_add]
  have h := mul_le_mul_of_nonneg_left (hk.trans hk') (pow_nonneg hϰ.le 16)
  linarith only [h]

private theorem mean_lowScale_rpow_le {T e : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 128)
    (he : 0 ≤ e) :
    lowDyadicScale T ^ (-e) ≤ ((2 : ℝ) ^ e * (32 : ℝ) ^ (e / 2)) * T ^ (e / 2) := by
  have hmax := isGreatest_lowDyadicScale hT hT'
  obtain ⟨j, hj⟩ := hmax.1.1
  have hlo : 0 < lowDyadicScale T := hj ▸ pow_pos (by norm_num) _
  have hnext : (32 * T) ^ (-(1 / 2 : ℝ)) ≤ 2 * lowDyadicScale T := by
    by_contra! h
    have hp : 2 * lowDyadicScale T ∈
        {N : ℝ | N ∈ range d ∧ N ≤ (32 * T) ^ (-(1 / 2 : ℝ))} :=
      ⟨⟨j + 1, by
        change (2 : ℝ) ^ j = lowDyadicScale T at hj
        change (2 : ℝ) ^ (j + 1) = _
        rw [pow_succ, hj, mul_comm]⟩, h.le⟩
    linarith [hmax.2 hp]
  have h₀ : 0 < 32 * T := by positivity
  have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos h₀ _) hnext (neg_nonpos.mpr he)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hlo.le,
    ← Real.rpow_mul h₀.le, show -(1 / 2 : ℝ) * -e = e / 2 by ring,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 32) hT.le] at h
  have htwo : 0 ≤ (2 : ℝ) ^ e := Real.rpow_nonneg (by norm_num) _
  have h' := mul_le_mul_of_nonneg_left h htwo
  rwa [← mul_assoc ((2 : ℝ) ^ e), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    add_neg_cancel, Real.rpow_zero, one_mul, ← mul_assoc] at h'

private noncomputable def meanBandWeight {T θ : ℝ} (κ : ℝ) (j : Resonance T θ) : ℝ≥0∞ :=
  ENNReal.ofReal ((d j.val.1) ^ (-(2 - 4 * κ)) * (d j.val.2) ^ (1 + κ))

private theorem meanBandWeight_le {T θ κ : ℝ} (hlo : 0 < lowDyadicScale T)
    (hθ : 0 < θ) (hθ' : θ ≤ 1 / 8) (hκ : κ ≤ θ / 32) (j : Resonance T θ) :
    meanBandWeight κ j ≤ ENNReal.ofReal (lowDyadicScale T ^ (-(1 - 7 * θ / 4))) *
      (ENNReal.ofReal ((2 : ℝ) ^ (-θ / 8)) ^ j.val.1 *
        ENNReal.ofReal ((2 : ℝ) ^ (-θ / 8)) ^ j.val.2) := by
  let K := d j.val.1
  let L := d j.val.2
  let e := 1 - 7 * θ / 4
  let ν := θ / 8
  have hK : 0 < K := pow_pos (by norm_num) _
  have hL : 0 < L := pow_pos (by norm_num) _
  have hK₁ : 1 ≤ K := one_le_pow₀ (by norm_num)
  have hL₁ : 1 ≤ L := one_le_pow₀ (by norm_num)
  have he : 0 ≤ e := by dsimp only [e]; linarith
  have hExp : 1 + κ + ν ≤ (1 - θ) * (1 + 3 * θ / 2) := by
    dsimp only [ν]
    nlinarith [mul_le_mul_of_nonneg_left hθ' hθ.le]
  have hRes : L ^ (1 - θ) ≤ K := (lt_of_not_ge j.property.2.2.1).le
  have hRes' := Real.rpow_le_rpow (Real.rpow_nonneg hL.le _) hRes
    (show 0 ≤ 1 + 3 * θ / 2 by linarith)
  rw [← Real.rpow_mul hL.le] at hRes'
  have hL' : L ^ (1 + κ + ν) ≤ K ^ (1 + 3 * θ / 2) :=
    (Real.rpow_le_rpow_of_exponent_le hL₁ hExp).trans hRes'
  have hD (i : ℕ) : ENNReal.ofReal ((d i) ^ (-ν)) =
      ENNReal.ofReal ((2 : ℝ) ^ (-θ / 8)) ^ i := by
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) _),
      ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_natCast_mul (by norm_num)]
    congr 2
    dsimp only [ν]
    ring
  rw [← hD j.val.1, ← hD j.val.2]
  change ENNReal.ofReal (K ^ (-(2 - 4 * κ)) * L ^ (1 + κ)) ≤
    ENNReal.ofReal (lowDyadicScale T ^ (-e)) *
      (ENNReal.ofReal (K ^ (-ν)) * ENNReal.ofReal (L ^ (-ν)))
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hK.le _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hlo.le _)]
  apply ENNReal.ofReal_le_ofReal
  have hL'' : L ^ (1 + κ) ≤ K ^ (1 + 3 * θ / 2) * L ^ (-ν) := by
    rw [show 1 + κ = (1 + κ + ν) + -ν by ring, Real.rpow_add hL]
    exact mul_le_mul_of_nonneg_right hL' (Real.rpow_nonneg hL.le _)
  calc
    _ ≤ K ^ (-(2 - 4 * κ)) * (K ^ (1 + 3 * θ / 2) * L ^ (-ν)) :=
      mul_le_mul_of_nonneg_left hL'' (Real.rpow_nonneg hK.le _)
    _ = K ^ (-(2 - 4 * κ) + (1 + 3 * θ / 2)) * L ^ (-ν) := by
      rw [← mul_assoc, ← Real.rpow_add hK (-(2 - 4 * κ)) (1 + 3 * θ / 2)]
    _ ≤ K ^ (-e - ν) * L ^ (-ν) :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hK₁ (by dsimp only [e, ν]; linarith))
        (Real.rpow_nonneg hL.le _)
    _ = K ^ (-e) * (K ^ (-ν) * L ^ (-ν)) := by
      rw [sub_eq_add_neg, Real.rpow_add hK, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hlo j.property.1 (neg_nonpos.mpr he)) (by positivity)

private theorem meanBandWeight_sum {θ κ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1 / 8)
    (hκ : κ ≤ θ / 32) :
    ∃ A > (0 : ℝ), ∀ T : ℝ, 0 < T → T ≤ 1 / 128 →
      (∑' j : Resonance T θ, meanBandWeight κ j) ≤
        ENNReal.ofReal (A * T ^ ((1 - 7 * θ / 4) / 2)) := by
  let e := 1 - 7 * θ / 4
  let b := ENNReal.ofReal ((2 : ℝ) ^ (-θ / 8))
  have he : 0 ≤ e := by dsimp only [e]; linarith
  have hb : b < 1 := ENNReal.ofReal_lt_one.2
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  let G := ∑' j : ℕ, b ^ j
  have hG : G < ⊤ := tsum_geometric_lt_top.2 hb
  have hG₀ : 0 < G := by
    have h := le_tsum (fun j : ℕ => b ^ j) 0
    exact zero_lt_one.trans_le (by simpa only [pow_zero] using h)
  have hG₂ : ENNReal.ofReal (G.toReal * G.toReal) = G * G := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hG.ne]
  let A := (2 : ℝ) ^ e * (32 : ℝ) ^ (e / 2) * (G.toReal * G.toReal)
  have hA : 0 < A := by
    have := ENNReal.toReal_pos hG₀.ne' hG.ne
    dsimp only [A]
    positivity
  refine ⟨A, hA, fun T hT hT' => ?_⟩
  obtain ⟨j₀, hj₀⟩ := exists_lowDyadicScale_eq_two_pow hT hT'
  have hlo : 0 < lowDyadicScale T := by rw [hj₀]; positivity
  let f (j : ℕ × ℕ) := b ^ j.1 * b ^ j.2
  have hf : (∑' j, f j) = G * G := by
    rw [tsum_prod' (f := f)]
    simp only [f, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, G]
  calc
    _ ≤ ∑' j : Resonance T θ, ENNReal.ofReal (lowDyadicScale T ^ (-e)) * f j.val :=
      tsum_le_tsum fun j => meanBandWeight_le hlo hθ hθ' hκ j
    _ ≤ ENNReal.ofReal (lowDyadicScale T ^ (-e)) * (G * G) := by
      rw [ENNReal.tsum_mul_left, ← hf]
      exact mul_le_mul_right (tsum_comp_le_tsum_of_injective Subtype.val_injective f) _
    _ ≤ ENNReal.ofReal (((2 : ℝ) ^ e * (32 : ℝ) ^ (e / 2)) * T ^ (e / 2)) * (G * G) :=
      mul_le_mul_left (ENNReal.ofReal_le_ofReal (mean_lowScale_rpow_le hT hT' he)) _
    _ = _ := by
      rw [← hG₂, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp only [A]
      ring

private theorem mean_rawScale_time_le {T ϰ : ℝ} (hT : 0 < T) (hT' : T ≤ 1)
    (hϰ : 0 < ϰ) (hϰ' : ϰ ≤ 1 / 2) :
    T ^ thetaOf ϰ * (T ^ (-deltaLossOf ϰ)) ^ 4 * T ^ (-(1 - 2 * kappaOf ϰ) / 2) *
        T ^ ((1 - 7 * thetaOf ϰ / 4) / 2) * T ^ (-(lambda1Of ϰ / 2)) ≤
      T ^ (-(3 * lambda1Of ϰ / 2)) := by
  have h₁ : ϰ ≤ 1 := hϰ'.trans (by norm_num)
  have h₂ : ϰ ^ (2 : ℕ) ≤ 1 / 4 := by nlinarith [sq_nonneg (1 / 2 - ϰ)]
  have h₄ : ϰ ^ (4 : ℕ) ≤ ϰ ^ (2 : ℕ) / 4 := by
    nlinarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg ϰ)]
  have hd : deltaLossOf ϰ ≤ lambda1Of ϰ / 4 :=
    (pow_le_pow_of_le_one hϰ.le h₁ (by decide : (4 : ℕ) ≤ 256)).trans h₄
  have ⟨hθ, _, hκ, _⟩ := mean_small_parameters hϰ hϰ'
  rw [← Real.rpow_mul_natCast hT.le]
  simp_rw [← Real.rpow_add hT]
  apply Real.rpow_le_rpow_of_exponent_ge hT hT'
  push_cast
  linarith

private noncomputable def meanSlabSup {E : Type*} [NormedAddCommGroup E]
    (T : ℝ) (f : ℝ → Torus2 → E) : ℝ≥0∞ :=
  ⨆ t ∈ Ioc 0 T, ⨆ x : Torus2, ‖f t x‖ₑ

private theorem meanSlabSup_le {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {f : ℝ → Torus2 → E} {B : ℝ≥0∞}
    (h : ∀ t ∈ Ioc 0 T, ∀ x, ‖f t x‖ₑ ≤ B) : meanSlabSup T f ≤ B :=
  iSup_le fun t => iSup_le fun ht => iSup_le fun x => h t ht x

private theorem meanSlabSup_point {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} (f : ℝ → Torus2 → E) {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    ‖f t x‖ₑ ≤ meanSlabSup T f :=
  le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le x le_rfl))

private theorem mean_aesm_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {f : ℝ → Torus2 → E}
    (hf : ContinuousOn (Function.uncurry f) (Ioc 0 T ×ˢ univ)) :
    AEStronglyMeasurable (Function.uncurry f) ((volume.restrict (Icc 0 T)).prod volume) := by
  let D := Ioc (0 : ℝ) T ×ˢ (univ : Set Torus2)
  have hD : MeasurableSet D := measurableSet_Ioc.prod MeasurableSet.univ
  have he := MeasurableEmbedding.subtype_coe hD
  have hm := (continuousOn_iff_continuous_domRestrict.1 hf).stronglyMeasurable
  have hF := he.stronglyMeasurable_extend hm (stronglyMeasurable_const (b := (0 : E)))
  rw [← restrict_Ioc_eq_restrict_Icc]
  refine hF.aestronglyMeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
    with p hp
  exact he.injective.extend_apply _ _ (⟨p, hp, mem_univ _⟩ : D)

private theorem mean_timeReg_le_uniform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T θ r : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hr : 1 ≤ r)
    {f : ℝ → Torus2 → E} (hf : ContinuousOn (Function.uncurry f) (Ioc 0 T ×ˢ univ))
    {B : ℝ≥0∞} (hB : B < ⊤) (hU : meanSlabSup T f ≤ B) :
    timeRegLrENorm T (-θ) (ENNReal.ofReal r) f ≤
      (2 * (volume (univ : Set Torus2)) ^ (1 / r)) * ENNReal.ofReal (T ^ θ) * B := by
  let μ := (volume : Measure ℝ).restrict (Icc 0 T)
  let ν : Measure Torus2 := volume
  let q := 1 / θ
  let N (t : ℝ) := eLpNorm (f t) ⊤ ν
  have hq : 1 ≤ q := (le_div_iff₀ hθ).2 (by simpa using hθ₁)
  have hqa : 1 / q ≤ -(-θ) := by simp [q]
  have hm := mean_aesm_of_continuousOn hf
  have hDom : ∀ᵐ t ∂μ, ‖N t‖ₑ ≤ B := by
    rw [show μ = (volume : Measure ℝ).restrict (Ioc 0 T) from restrict_Ioc_eq_restrict_Icc.symm]
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    have hs : Continuous (f t) := hf.comp_continuous
      (continuous_const.prodMk continuous_id) (fun x => ⟨ht, mem_univ x⟩)
    rw [enorm_eq_self, show N t = eLpNorm (f t) ⊤ ν from rfl,
      eLpNorm_exponent_top hs.stronglyMeasurable.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_enorm_bound
      (ae_of_all _ fun x => (meanSlabSup_point f ht x).trans hU)
  have hN : eLpNorm N (ENNReal.ofReal q) μ ≤ B * ENNReal.ofReal (T ^ θ) := by
    have hNM : AEStronglyMeasurable N μ := aestronglyMeasurable_cutoffVariance_spatialNorm hm
    have hh := eLpNorm_le_of_ae_enorm_bound hNM hDom (p := ENNReal.ofReal q)
    have hv : μ univ = ENNReal.ofReal T := by simp [μ, Real.volume_Icc]
    rw [hv, ENNReal.toReal_ofReal (zero_le_one.trans hq), show q⁻¹ = θ by simp [q],
      ENNReal.ofReal_rpow_of_nonneg hT.le hθ.le] at hh
    exact hh
  have h := timeRegLrENorm_le_cutoffVariance_mixedNorm hT₁ hq (neg_lt_zero.mpr hθ) hqa
    (ENNReal.ofReal r) hm (hN.trans_lt (ENNReal.mul_lt_top hB ENNReal.ofReal_lt_top))
  rw [ENNReal.toReal_ofReal (zero_le_one.trans hr)] at h
  refine h.trans ((mul_le_mul_right (mul_le_mul_left hN _) _).trans_eq ?_)
  rw [one_div]
  ac_rfl

private theorem mean_tendsto_tsum {J : Type*} (D : ℕ × ℕ → J → ℝ≥0∞)
    (w : J → ℝ≥0∞) (hw : (∑' j, w j) ≠ ⊤) (hD : ∀ mm j, D mm j ≤ w j)
    (hJ : ∀ j, Tendsto (fun mm => D mm j) atTop (𝓝 0)) :
    Tendsto (fun mm => ∑' j, D mm j) atTop (𝓝 0) := by
  let : MeasurableSpace J := ⊤
  have hw' : (∫⁻ j, w j ∂Measure.count) ≠ ⊤ := by rwa [lintegral_count]
  have hc := tendsto_lintegral_filter_of_dominated_convergence
    (μ := Measure.count) (F := D) (f := fun _ => 0) w
    (.of_forall fun _ => Measurable.of_discrete)
    (.of_forall fun mm => ae_of_all _ (hD mm)) hw' (ae_of_all _ hJ)
  simpa only [lintegral_count, lintegral_zero] using hc

private theorem mean_fst_tendsto : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop :=
  tendsto_atTop.2 fun j => (eventually_ge_atTop (j, j)).mono fun _ h => h.1

private theorem mean_snd_tendsto : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop :=
  tendsto_atTop.2 fun j => (eventually_ge_atTop (j, j)).mono fun _ h => h.2

private theorem mean_finiteSum_cauchy {J E : Type*} [NormedAddCommGroup E] {T : ℝ}
    (s : ℕ → Finset J) (F : ℕ → J → ℝ → Torus2 → E) (w : J → ℝ≥0∞)
    (hw : (∑' j, w j) ≠ ⊤)
    (hF : ∀ m j, meanSlabSup T (F m j) ≤ w j)
    (hmem : ∀ j, ∀ᶠ m in atTop, j ∈ s m)
    (hlim : ∀ j, Tendsto (fun mm : ℕ × ℕ =>
      meanSlabSup T (F mm.1 j - F mm.2 j)) atTop (𝓝 0)) :
    Tendsto (fun mm : ℕ × ℕ =>
      meanSlabSup T ((∑ j ∈ s mm.1, F mm.1 j) - ∑ j ∈ s mm.2, F mm.2 j)) atTop (𝓝 0) := by
  classical
  let U (m : ℕ) (j : J) := if j ∈ s m then F m j else 0
  let D (mm : ℕ × ℕ) (j : J) := meanSlabSup T (U mm.1 j - U mm.2 j)
  have hU (m : ℕ) (j : J) : meanSlabSup T (U m j) ≤ w j := by
    by_cases hj : j ∈ s m
    · simpa only [U, ite_eq_left hj] using hF m j
    · rw [show U m j = 0 from ite_eq_right hj]
      exact meanSlabSup_le (fun _ _ _ => by simp)
  have hD (mm : ℕ × ℕ) (j : J) : D mm j ≤ 2 * w j := by
    refine meanSlabSup_le fun t ht x => ?_
    rw [two_mul]
    exact enorm_sub_le.trans (add_le_add
      ((meanSlabSup_point (U mm.1 j) ht x).trans (hU mm.1 j))
      ((meanSlabSup_point (U mm.2 j) ht x).trans (hU mm.2 j)))
  have hDlim (j : J) : Tendsto (fun mm => D mm j) atTop (𝓝 0) := by
    apply (hlim j).congr'
    filter_upwards [mean_fst_tendsto.eventually (hmem j), mean_snd_tendsto.eventually (hmem j)]
      with mm h₁ h₂
    simp only [D, U, ite_eq_left h₁, ite_eq_left h₂]
  have hw₂ : (∑' j, 2 * w j) ≠ ⊤ := by
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (by norm_num) hw
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (mean_tendsto_tsum D (fun j => 2 * w j) hw₂ hD hDlim)
    (.of_forall fun _ => zero_le) (.of_forall fun mm => ?_)
  let v := s mm.1 ∪ s mm.2
  have hExtend (m : ℕ) (hm : s m ⊆ v) :
      ∑ j ∈ s m, F m j = ∑ j ∈ v, U m j := by
    calc
      _ = ∑ j ∈ s m, U m j := Finset.sum_congr rfl fun j hj => (ite_eq_left hj).symm
      _ = _ := Finset.sum_subset hm fun j _ hj => ite_eq_right hj
  rw [hExtend _ Finset.subset_union_left, hExtend _ Finset.subset_union_right,
    ← Finset.sum_sub_distrib]
  refine meanSlabSup_le fun t ht x => ?_
  simp only [Finset.sum_apply]
  exact (enorm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ =>
    meanSlabSup_point (U mm.1 j - U mm.2 j) ht x).trans (sum_le_tsum v))

private theorem mean_linearBand_plateau (I : Inputs S χ Ω)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : I.ρ ∈ mollifierClass)
    (ϰ : ℝ) (ω : Ω) {m j : ℕ} (hj : j + 3 ≤ m) :
    (I.D ϰ ω m).ansatz.linear j = (I.D ϰ ω (j + 3)).ansatz.linear j := by
  funext t x
  simp_rw [cutoffLinear_eq_raw I hχ hρ]
  simp only [cutoffLinearConn, cutoffLinearHiggs,
    cutoffLinearBlock_eq_unregulated _ _ hχ hρ hj,
    cutoffLinearBlock_eq_unregulated _ _ hχ hρ (le_refl (j + 3))]

private theorem meanBand_mem_eventually {T θ : ℝ} (j : Resonance T θ) :
    ∀ᶠ m : ℕ in atTop, j ∈ resonances T θ m := by
  filter_upwards [eventually_ge_atTop (max j.val.1 j.val.2)] with m hm
  have h₁ := (le_max_left j.val.1 j.val.2).trans hm
  have h₂ := (le_max_right j.val.1 j.val.2).trans hm
  classical
  simp only [resonances, Finset.mem_preimage, Finset.mem_product, Finset.mem_range]
  exact ⟨by omega, by omega⟩

private theorem mean_solBlock_le_modNorm (I : Inputs S χ Ω) (ϰ : ℝ)
    (U : ℕ → ℝ → Torus2 → Y) (j : ℕ) (hj : lowDyadicScale I.T ≤ d j) :
    solBlockNorm (yAct S) I.B I.T (-kappaOf ϰ) 0 (d j) (U j) ≤
      modSolNorm (yAct S) I.B ϰ I.T (-kappaOf ϰ) U :=
  (le_self_add (a := solBlockNorm (yAct S) I.B I.T (-kappaOf ϰ) 0 (d j) (U j))).trans
    (le_iSup_of_le j (le_iSup_of_le hj le_rfl))

private theorem mean_derivative_sup_le (I : Inputs S χ Ω) (ϰ : ℝ)
    (U : ℕ → ℝ → Torus2 → Y) (j : ℕ) (hj : lowDyadicScale I.T ≤ d j) (l : Fin 2) :
    meanSlabSup I.T (fun t x => covD (yAct S) (I.B t) l (U j t) x) ≤
      ENNReal.ofReal ((d j) ^ (kappaOf ϰ + 1)) *
        modSolNorm (yAct S) I.B ϰ I.T (-kappaOf ϰ) U := by
  let w : List (Option (Fin 2)) := [some l]
  have hw : parabolicOrder w = 1 := rfl
  have hWord : meanSlabSup I.T (fun t x => covD (yAct S) (I.B t) l (U j t) x) =
      weightedWordSup (yAct S) I.B I.T 0 (U j) w := by
    simp only [meanSlabSup, weightedWordSup, neg_zero, zero_div, Real.rpow_zero,
      ENNReal.ofReal_one, one_mul, w, spaceTimeDerivativeWord]
  rw [hWord]
  have h := weightedWordSup_le_scaled_solBlockNorm (yAct S) I.B
    (T := I.T) (α := -kappaOf ϰ) (η := 0) (pow_pos (by norm_num : (0 : ℝ) < 2) j)
    (U j) w (hw.le.trans (by decide))
  simpa only [hw, Nat.cast_one, neg_neg] using h.trans
    (mul_le_mul_right (mean_solBlock_le_modNorm I ϰ U j hj) _)

private theorem mean_moment_scale {T ϰ v C A B p : ℝ} (hT : 0 < T) (hT' : T ≤ 1)
    (hϰ : 0 < ϰ) (hϰ' : ϰ ≤ 1 / 2) (hv : 0 ≤ v) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hp : 0 ≤ p) :
    ENNReal.ofReal v * ENNReal.ofReal (T ^ thetaOf ϰ) *
        ENNReal.ofReal (C * (T ^ (-deltaLossOf ϰ)) ^ 4 * T ^ (-(1 - 2 * kappaOf ϰ) / 2)) *
        ENNReal.ofReal (A * T ^ ((1 - 7 * thetaOf ϰ / 4) / 2)) *
        ENNReal.ofReal (rawScale T ϰ B 1 * p ^ (1 / 2 : ℝ)) ≤
      ENNReal.ofReal (rawScale T ϰ (1 + v * C * A * B) 3 * p ^ (1 / 2 : ℝ)) := by
  unfold rawScale
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat]
  rw [← ENNReal.ofReal_mul hv, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  let D := v * C * A * B
  let W := T ^ thetaOf ϰ * (T ^ (-deltaLossOf ϰ)) ^ 4 * T ^ (-(1 - 2 * kappaOf ϰ) / 2) *
    T ^ ((1 - 7 * thetaOf ϰ / 4) / 2) * T ^ (-(lambda1Of ϰ / 2))
  calc
    _ = D * W * p ^ (1 / 2 : ℝ) := by dsimp only [D, W]; ring
    _ ≤ (1 + D) * T ^ (-(3 * lambda1Of ϰ / 2)) * p ^ (1 / 2 : ℝ) := by
      have hD : 0 ≤ D := by dsimp only [D]; positivity
      have hW : W ≤ T ^ (-(3 * lambda1Of ϰ / 2)) := mean_rawScale_time_le hT hT' hϰ hϰ'
      have hD' : D ≤ 1 + D := le_add_of_nonneg_left zero_le_one
      gcongr

/-- Internal. The resonant first–second contraction has the supremum moment
at the cubic scale and is almost surely Cauchy in the tensor time norm. -/
theorem cutoffContraction12_moment_and_cauchy
    (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hQ : IsYEquivariant S Q)
    (hTrace : ∑ a, Q (stdOrthonormalBasis ℝ Y a) (stdOrthonormalBasis ℝ Y a) = 0) :
    UniformBound S χ (fun I ϰ C =>
      ∀ k l : Fin 2,
        let N := timeNorm I ϰ (-thetaOf ϰ)
        let M := rawScale I.T ϰ C 3
        Moment I.P (fun ω => ⨆ m, N (contraction12 I ϰ Q k l ω m)) 1 M ∧
          ∀ᵐ ω ∂I.P, Tendsto (fun mm : ℕ × ℕ =>
            N (contraction12 I ϰ Q k l ω mm.1 -
              contraction12 I ϰ Q k l ω mm.2)) atTop (𝓝 0)) := by
  classical
  unfold UniformBound
  filter_upwards [cutoffContraction12_band_pointwise_bound S hχ Q hQ hTrace,
    cutoffQuadraticWeightedMean_duhamel_bound S hχ Q hQ hTrace,
    cutoffQuadraticWeightedMean_duhamel_cauchy S hχ Q hQ hTrace,
    cutoffContraction12_eq_meanTriple S hχ,
    cutoffContraction12_timeNorm_aemeasurable S hχ Q hQ hTrace,
    cutoffLinearModSolNorm_control S hχ] with C₀ hBand hDuh hLim hEq hMeas hLin
  have hSmall : ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), ϰ ∈ Ioo 0 (1 / 2) :=
    Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [hBand, hDuh, hLim, hEq, hMeas, hLin, hSmall]
    with ϰ hBand hDuh hLim hEq hMeas hLin hϰ
  obtain ⟨T₁, hT₁, C, hC, hBand⟩ := hBand
  obtain ⟨T₂, hT₂, _, _, hDuh⟩ := hDuh
  obtain ⟨T₃, hT₃, _, _, hLim⟩ := hLim
  obtain ⟨T₄, hT₄, _, _, hEq⟩ := hEq
  obtain ⟨T₅, hT₅, _, _, hMeas⟩ := hMeas
  obtain ⟨T₆, hT₆, B, hB, hLin⟩ := hLin
  let θ := thetaOf ϰ
  let κ := kappaOf ϰ
  obtain ⟨hθ, hθ₀, _, hκ⟩ := mean_small_parameters hϰ.1 hϰ.2.le
  have hθ₁ : θ ≤ 1 / 2 := hθ₀.trans (by norm_num)
  have hr : 1 ≤ rOf ϰ := one_le_rOf hϰ.1 (hϰ.2.le.trans (by norm_num))
  obtain ⟨A, hA, hMass⟩ := meanBandWeight_sum hθ hθ₀ hκ
  let V := 2 * (volume (univ : Set Torus2)) ^ (1 / rOf ϰ)
  have hV : V ≠ ⊤ := ENNReal.mul_ne_top (by norm_num)
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _))
  let R := 1 + V.toReal * C * A * B
  have hR : 0 < R := by dsimp only [R]; positivity
  let T₀ := min (min (min T₁ T₂) (min T₃ T₄)) (min T₅ T₆)
  have h₁ : T₀ ≤ T₁ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have h₂ : T₀ ≤ T₂ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have h₃ : T₀ ≤ T₃ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₄ : T₀ ≤ T₄ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have h₅ : T₀ ≤ T₅ := (min_le_right _ _).trans (min_le_left _ _)
  have h₆ : T₀ ≤ T₆ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨T₀, ⟨lt_min (lt_min (lt_min hT₁.1 hT₂.1) (lt_min hT₃.1 hT₄.1))
    (lt_min hT₅.1 hT₆.1), h₁.trans hT₁.2⟩, R, hR, ?_⟩
  intro Ω _ I hI k l N M
  let : IsProbabilityMeasure I.P := hI.1
  have hT := hI.2.2.1.1
  have hT₀ := hI.2.2.1.2.trans (h₁.trans hT₁.2)
  have hT' : I.T ≤ 1 := hT₀.trans (by norm_num)
  let X := contraction12 I ϰ Q k l
  let J := Resonance I.T θ
  let s := resonances I.T θ
  let U (ω : Ω) (m : ℕ) := (I.D ϰ ω m).ansatz.linear
  let L (ω : Ω) (m : ℕ) := modSolNorm (yAct S) I.B ϰ I.T (-κ) (U ω m)
  let Lsup (ω : Ω) := ⨆ m, L ω m
  -- The linear cutoff supremum already incorporates the five-cutoff plateau
  -- at each linear band.
  have hL := (hLin I (mean_admissible_mono I hI h₆)).1
  have hLsup : ∀ᵐ ω ∂I.P, Lsup ω < ⊤ := by
    refine ae_lt_top' hL.1 ?_
    have h := eLpNorm_le_eLpNorm_of_exponent_le (μ := I.P) (f := Lsup)
      (by norm_num : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 : ℝ))
    rw [eLpNorm_one_eq_lintegral_enorm hL.1.aestronglyMeasurable] at h
    simp only [enorm_eq_self] at h
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.trans (hL.2 2 le_rfl))
  let D (m : ℕ) (j : J) := dyadicDuhamel (yKernel I.q I.p) χ (d j.val.1)
    (cutoffQuadraticForcingMean I Q k m)
  let W (ω : Ω) (m : ℕ) (j : J) (t : ℝ) (x : Torus2) :=
    covD (yAct S) (I.B t) l (U ω m j.val.2 t) x
  let F (ω : Ω) (m : ℕ) (j : J) (t : ℝ) (x : Torus2) :=
    D m j t x ⊗ₜ[ℝ] W ω m j t x
  have hXF (ω : Ω) (m : ℕ) (t : ℝ) (ht : t ∈ Ioc 0 I.T) (x : Torus2) :
      X ω m t x = (∑ j ∈ s m, F ω m j) t x := by
    change contraction12 I ϰ Q k l ω m t x = _
    rw [hEq I (mean_admissible_mono I hI h₄) Q k l m ω t ht x,
      cutoffDerivativeMeanTriple_eq_cutoffSum I hχ hI.2.2.2.1 hθ₁]
    simp only [Finset.sum_apply, s]
    rfl
  let w := meanBandWeight (T := I.T) (θ := θ) κ
  let G := ENNReal.ofReal (C * (I.T ^ (-deltaLossOf ϰ)) ^ 4 * I.T ^ (-(1 - 2 * κ) / 2))
  have hWsum : (∑' j : J, w j) ≤ ENNReal.ofReal (A * I.T ^ ((1 - 7 * θ / 4) / 2)) :=
    hMass I.T hT hT₀
  have hFbound (ω : Ω) (m : ℕ) (j : J) :
      meanSlabSup I.T (F ω m j) ≤ (G * Lsup ω) * w j := by
    apply meanSlabSup_le
    intro t ht x
    refine (hBand I (mean_admissible_mono I hI h₁) k l m j ω t ht x).trans ?_
    change ENNReal.ofReal (_ * (d j.val.1) ^ (-(2 - 4 * κ)) * (d j.val.2) ^ (1 + κ)) *
      L ω m ≤ _
    rw [mul_assoc, ENNReal.ofReal_mul (by positivity)]
    refine (mul_le_mul_right (le_iSup (L ω) m) _).trans_eq ?_
    dsimp only [w, G, meanBandWeight, κ, Lsup]
    ac_rfl
  have hXbound (ω : Ω) (m : ℕ) :
      meanSlabSup I.T (X ω m) ≤ (G * Lsup ω) * ∑' j : J, w j := by
    apply meanSlabSup_le
    intro t ht x
    rw [hXF ω m t ht x]
    simp only [Finset.sum_apply]
    calc
      _ ≤ ∑ j ∈ s m, ‖F ω m j t x‖ₑ := enorm_sum_le _ _
      _ ≤ ∑ j ∈ s m, (G * Lsup ω) * w j := Finset.sum_le_sum fun j _ =>
        (meanSlabSup_point (F ω m j) ht x).trans (hFbound ω m j)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_right (sum_le_tsum (s m)) _
  have hCont (ω : Ω) (hω : Lsup ω < ⊤) (m : ℕ) :
      ContinuousOn (Function.uncurry (X ω m)) (Ioc 0 I.T ×ˢ univ) := by
    have hf (j : J) : ContinuousOn (Function.uncurry (F ω m j)) (Ioc 0 I.T ×ˢ univ) := by
      have hNL := (hDuh I (mean_admissible_mono I hI h₂) k m j.val.1 j.property.1).1.ne
      have hS := hNL
      rw [nlBlockNorm_eq_of_integrableOn _ _ _ _ _ (integrableOn_of_nlBlockNorm_ne_top hNL)] at hS
      have hDc : ContinuousOn (Function.uncurry (D m j)) (Ioc 0 I.T ×ˢ univ) :=
        ((isParabolicC10On_of_solBlockNorm_ne_top hS) [] (by decide)).1
      have hS' := (mean_solBlock_le_modNorm I ϰ (U ω m) j.val.2 j.property.2.1).trans
        (le_iSup (L ω) m)
      let word : List (Option (Fin 2)) := [some l]
      have hword : parabolicOrder word ≤ 10 := show (1 : ℕ) ≤ 10 by decide
      have hWc : ContinuousOn (Function.uncurry (W ω m j)) (Ioc 0 I.T ×ˢ univ) :=
        ((isParabolicC10On_of_solBlockNorm_ne_top (hS'.trans_lt hω).ne) word hword).1
      exact TensorProduct.continuous_tmul.comp_continuousOn (hDc.prodMk hWc)
    refine (continuousOn_finsetSum (s m) (fun j _ => hf j)).congr ?_
    intro z hz
    simpa only [Function.uncurry, Finset.sum_apply] using hXF ω m z.1 hz.1 z.2
  have hNmeas : AEMeasurable (fun ω => ⨆ m, N (X ω m)) I.P :=
    AEMeasurable.iSup (hMeas I (mean_admissible_mono I hI h₅) k l)
  refine ⟨⟨hNmeas, ?_⟩, ?_⟩
  · intro p hp
    let H := V * ENNReal.ofReal (I.T ^ θ) * G * ∑' j : J, w j
    have hDom : (fun ω => ⨆ m, N (X ω m)) ≤ᵐ[I.P] fun ω => H * Lsup ω := by
      filter_upwards [hLsup] with ω hω
      apply iSup_le
      intro m
      have hf : (G * Lsup ω) * (∑' j : J, w j) < ⊤ :=
        ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω)
          (hWsum.trans_lt ENNReal.ofReal_lt_top)
      refine (mean_timeReg_le_uniform hT hT' hθ (hθ₁.trans (by norm_num)) hr
        (hCont ω hω m) hf (hXbound ω m)).trans_eq ?_
      dsimp only [H, V]
      ac_rfl
    refine (eLpNorm_mono_enorm_ae (g := fun ω => H * Lsup ω) hNmeas.aestronglyMeasurable
      (hDom.mono fun _ h => by simpa only [enorm_eq_self] using h)).trans ?_
    rw [eLpNorm_const_mul_ennreal hL.1.aestronglyMeasurable]
    refine (mul_le_mul_right (hL.2 p hp) H).trans ?_
    simp only [Nat.cast_one]
    refine (mul_le_mul_left (mul_le_mul_right hWsum (V * ENNReal.ofReal (I.T ^ θ) * G)) _).trans ?_
    rw [← ENNReal.ofReal_toReal hV]
    exact mean_moment_scale hT hT' hϰ.1 hϰ.2.le ENNReal.toReal_nonneg hC.le hA.le hB.le
      ((by norm_num : 0 ≤ (2 : ℝ)).trans hp)
  · filter_upwards [hLsup] with ω hω
    have hFin : (∑' j : J, (G * Lsup ω) * w j) ≠ ⊤ := by
      rw [ENNReal.tsum_mul_left]
      exact (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω)
        (hWsum.trans_lt ENNReal.ofReal_lt_top)).ne
    have hFlim (j : J) : Tendsto (fun mm : ℕ × ℕ =>
        meanSlabSup I.T (F ω mm.1 j - F ω mm.2 j)) atTop (𝓝 0) := by
      have hD : Tendsto (fun mm : ℕ × ℕ => meanSlabSup I.T (D mm.1 j - D mm.2 j))
          atTop (𝓝 0) := hLim I (mean_admissible_mono I hI h₃) k j.val.1 j.property.1
      let P := ENNReal.ofReal ((d j.val.2) ^ (κ + 1)) * Lsup ω
      have hP : P ≠ ⊤ := (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω).ne
      have hW : meanSlabSup I.T (W ω (j.val.2 + 3) j) ≤ P :=
        (mean_derivative_sup_le I ϰ (U ω (j.val.2 + 3)) j.val.2 j.property.2.1 l).trans
          (mul_le_mul_right (le_iSup (L ω) (j.val.2 + 3)) _)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [zero_mul] using ENNReal.Tendsto.mul_const hD (Or.inr hP))
        (.of_forall fun _ => zero_le) ?_
      filter_upwards [eventually_ge_atTop (j.val.2 + 3, j.val.2 + 3)] with mm hm
      have hE (m : ℕ) (hm' : j.val.2 + 3 ≤ m) :
          W ω m j = W ω (j.val.2 + 3) j := by
        unfold W U
        rw [mean_linearBand_plateau I hχ hI.2.2.2.1 ϰ ω hm']
      apply meanSlabSup_le
      intro t ht x
      simp only [Pi.sub_apply, F, hE mm.1 hm.1, hE mm.2 hm.2, ← TensorProduct.sub_tmul,
        TensorProduct.enorm_tmul]
      exact mul_le_mul' (meanSlabSup_point (D mm.1 j - D mm.2 j) ht x)
        ((meanSlabSup_point (W ω (j.val.2 + 3) j) ht x).trans hW)
    have hSlab : Tendsto (fun mm : ℕ × ℕ => meanSlabSup I.T (X ω mm.1 - X ω mm.2))
        atTop (𝓝 0) := by
      apply (mean_finiteSum_cauchy s (F ω) (fun j => (G * Lsup ω) * w j)
        hFin (hFbound ω) meanBand_mem_eventually hFlim).congr'
      exact .of_forall fun mm => by
        unfold meanSlabSup
        refine iSup_congr fun t => iSup_congr fun ht => iSup_congr fun x => ?_
        simp only [Pi.sub_apply, hXF ω mm.1 t ht x, hXF ω mm.2 t ht x]
    let H := V * ENNReal.ofReal (I.T ^ θ)
    have hH : H ≠ ⊤ := ENNReal.mul_ne_top hV ENNReal.ofReal_ne_top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using ENNReal.Tendsto.const_mul hSlab (Or.inr hH))
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [hSlab.eventually (Iio_mem_nhds (by simp : (0 : ℝ≥0∞) < ⊤))] with mm hm
    exact mean_timeReg_le_uniform (f := X ω mm.1 - X ω mm.2)
      hT hT' hθ (hθ₁.trans (by norm_num)) hr
      ((hCont ω hω mm.1).sub (hCont ω hω mm.2)) hm le_rfl

private theorem mean_moment_mono {P : Measure Ω} {U : Ω → ℝ≥0∞} {degree : ℕ} {M M' : ℝ}
    (h : Moment P U degree M) (hM : M ≤ M') : Moment P U degree M' :=
  ⟨h.1, fun p hp => (h.2 p hp).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg (by linarith) _)))⟩

/-- Internal (#106; L12050–12133). For `Q` equivariant with zero basis trace, the slot
contractions (12) and (13) of the derivative cubic are controlled in the negative temporal norm at
chaos degree 1, at the cubic scale. -/
theorem cutoffDerivativeContractions12and13_control (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (_hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (_hQ : IsYEquivariant S Q)
    (_hTrace : ∑ a, Q (stdOrthonormalBasis ℝ Y a) (stdOrthonormalBasis ℝ Y a) = 0) :
    UniformBound S χ (fun I ϰ C =>
      ∀ k l : Fin 2, let N := timeNorm I ϰ (-thetaOf ϰ)
      let M := rawScale I.T ϰ C 3
      Control I.P (contraction12 I ϰ Q k l) N 1 M ∧
      Control I.P (contraction13 I ϰ Q k l) N 1 M) := by
  unfold UniformBound
  filter_upwards [cutoffContraction12_moment_and_cauchy S _hχ Q _hQ _hTrace,
    cutoffContraction12_timeNorm_aemeasurable S _hχ Q _hQ _hTrace,
    cutoffContraction13_control S _hχ Q] with C₀ h₁ h₂ h₃
  filter_upwards [h₁, h₂, h₃] with ϰ h₁ h₂ h₃
  obtain ⟨T₁, hT₁, C₁, hC₁, h₁⟩ := h₁
  obtain ⟨T₂, hT₂, _, _, h₂⟩ := h₂
  obtain ⟨T₃, hT₃, C₃, _, h₃⟩ := h₃
  let T₀ := min T₁ (min T₂ T₃)
  let C := max C₁ C₃
  have hT₀ : T₀ ∈ Ioc (0 : ℝ) (1 / 128) :=
    ⟨lt_min hT₁.1 (lt_min hT₂.1 hT₃.1), (min_le_left _ _).trans hT₁.2⟩
  refine ⟨T₀, hT₀, C, hC₁.trans_le (le_max_left _ _), ?_⟩
  intro Ω _ I hI k l N M
  have hT : 0 < I.T := hI.2.2.1.1
  have hM {A : ℝ} (h : A ≤ C) : rawScale I.T ϰ A 3 ≤ M :=
    mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hT.le _)
  obtain ⟨hm₁, hc₁⟩ := h₁ I (mean_admissible_mono I hI (min_le_left _ _)) k l
  have he₁ := h₂ I (mean_admissible_mono I hI ((min_le_right _ _).trans (min_le_left _ _))) k l
  obtain ⟨hm₃, he₃, hc₃⟩ := h₃ I
    (mean_admissible_mono I hI ((min_le_right _ _).trans (min_le_right _ _))) k l
  exact ⟨⟨mean_moment_mono hm₁ (hM (le_max_left _ _)), he₁, hc₁⟩,
    ⟨mean_moment_mono hm₃ (hM (le_max_right _ _)), he₃, hc₃⟩⟩

end YangMillsGlobal.Proofs.CutoffEnhancement
