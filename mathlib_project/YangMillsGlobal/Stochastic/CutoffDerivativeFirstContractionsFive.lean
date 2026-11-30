/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffDerivativeFirstContractionsFour
public import YangMillsGlobal.Stochastic.CutoffQuadraticWeightedMean

import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod
import YangMillsGlobal.Frozen.Section7.WeightedCovariantSchauderOne
import YangMillsGlobal.Frozen.Section7.WeightedCovariantSchauderTwo
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.Stochastic.CylindricalKernelChaining
import YangMillsGlobal.Stochastic.CutoffLinearModSolNorm
import YangMillsGlobal.Stochastic.CutoffLinearMultiplier
import YangMillsGlobal.Stochastic.CutoffVarianceDefect
import YangMillsGlobal.Stochastic.WickTimeHolder

/-! # The time norm of the first two cubic contractions -/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Interval TensorProduct Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

variable {n : ℕ} {𝔤 V Ω : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y
local notation "Z" => ℝ × Torus2
local notation "ιY" => Fin (Module.finrank ℝ Y)

private theorem cross_admissible_mono (I : Inputs S χ Ω) {C₀ ϰ T₀ T₁ : ℝ}
    (hI : I.Admissible C₀ ϰ T₀) (h : T₀ ≤ T₁) : I.Admissible C₀ ϰ T₁ :=
  ⟨hI.1, hI.2.1, ⟨hI.2.2.1.1, hI.2.2.1.2.trans h⟩, hI.2.2.2⟩

/-- Internal. The actual copied tuple has a jointly strongly measurable tensor version.
Its time sections are almost surely integrable on every fixed positive subinterval. -/
theorem cutoffCrossBand_tensor_version (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    UniformBound S χ (fun {Ω} [MeasurableSpace Ω] I ϰ _ =>
      ∀ (k l : Fin 2) (m jK jL jM jN : ℕ),
        ∃ X : Z × Ω → Y₂, StronglyMeasurable X ∧
          (∀ᵐ ω ∂I.P, ∀ v : Z, v.1 ∈ Ioc 0 I.T →
            X (v, ω) = ∫ η, cutoffCrossBandTensor I ϰ Q k l m jK jL jM jN v ω η ∂I.P) ∧
          ∀ (x : Torus2) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ I.T →
            ∀ᵐ ω ∂I.P, IntervalIntegrable (fun t => X ((t, x), ω)) volume a b) := by
  classical
  unfold UniformBound
  filter_upwards [cutoffCrossBand_exists_jointTest S hχ, cutoffCrossBand_interval_moments S hχ Q]
    with C₀ hJ hRows
  obtain ⟨_, _, _, _, hRows⟩ := hRows
  filter_upwards [hJ, hRows] with ϰ hJ hRows
  obtain ⟨T₁, hT₁, C, hC, hJ⟩ := hJ
  obtain ⟨T₂, hT₂, hRows⟩ := hRows
  refine ⟨min T₁ T₂, ⟨lt_min hT₁.1 hT₂.1, (min_le_left _ _).trans hT₁.2⟩, C, hC, ?_⟩
  intro Ω _ I hI k l m jK jL jM jN
  let e : OrthonormalBasis (ιY × ιY) ℝ Y₂ :=
    OrthonormalBasis.tensorProduct (stdOrthonormalBasis ℝ Y) (stdOrthonormalBasis ℝ Y)
  let ℓ (i : ιY × ιY) : Y₂ →L[ℝ] ℝ := innerSL ℝ (e i)
  let U (v : Z) (ω : Ω) := ∫ η, cutoffCrossBandTensor I ϰ Q k l m jK jL jM jN v ω η ∂I.P
  choose W hW hWe using fun i =>
    hJ I (cross_admissible_mono I hI (min_le_left _ _)) Q (ℓ i) k l m jK jL jM jN
  let X (p : Z × Ω) := ∑ i, W i p • e i
  refine ⟨X, Finset.stronglyMeasurable_fun_sum _ (fun i _ =>
    (hW i).stronglyMeasurable.smul stronglyMeasurable_const), ?_, ?_⟩
  · filter_upwards [ae_all_iff.2 hWe] with ω hω v hv
    change ∑ i, W i (v, ω) • e i = U v ω
    simp_rw [fun i => hω i v hv]
    exact e.sum_repr' (U v ω)
  · intro x a b ha hab hb
    have hInt (i : ιY × ιY) :
        ∀ᵐ ω ∂I.P, IntervalIntegrable (fun t => ℓ i (U (t, x) ω)) volume a b := by
      obtain ⟨_, _, h⟩ := hRows I (cross_admissible_mono I hI (min_le_right _ _))
        (ℓ i) k l jK jL jM jN
      exact (h m x a b ha hab hb).1
    filter_upwards [ae_all_iff.2 hInt, ae_all_iff.2 hWe] with ω hIntω hω
    change IntervalIntegrable (fun t => ∑ i, W i ((t, x), ω) • e i) volume a b
    rw [show (fun t => ∑ i, W i ((t, x), ω) • e i) =
      ∑ i, fun t => W i ((t, x), ω) • e i by funext t; rw [Finset.sum_apply] ]
    apply IntervalIntegrable.sum
    intro i _
    have hi := (hIntω i).congr_ae (g := fun t => W i ((t, x), ω)) (by
      rw [uIoc_of_le hab]
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      exact (hω i (t, x) ⟨ha.trans_lt ht.1, ht.2.trans hb⟩).symm)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hi).smul_const (e i))

/-- Internal. The first–third contraction has a jointly strongly measurable tensor
version on the positive terminal cylinder, with integrable time sections. -/
theorem cutoffContraction13_tensor_version (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    UniformBound S χ (fun {Ω} [MeasurableSpace Ω] I ϰ _ =>
      ∀ (k l : Fin 2) (m : ℕ),
        ∃ X : Z × Ω → Y₂, StronglyMeasurable X ∧
          (∀ᵐ ω ∂I.P, ∀ v : Z, v.1 ∈ Ioc 0 I.T → X (v, ω) = contraction13 I ϰ Q k l ω m v.1 v.2) ∧
          ∀ x : Torus2, ∀ᵐ ω ∂I.P, IntervalIntegrable (fun t => X ((t, x), ω)) volume 0 I.T) := by
  classical
  unfold UniformBound
  filter_upwards [cutoffCrossBand_tensor_version S hχ Q, cutoffCross_eq_finset_sum S hχ]
    with C₀ hX hEq
  filter_upwards [hX, hEq] with ϰ hX hEq
  obtain ⟨T₁, hT₁, C, hC, hX⟩ := hX
  obtain ⟨T₂, hT₂, _, _, hEq⟩ := hEq
  refine ⟨min T₁ T₂, ⟨lt_min hT₁.1 hT₂.1, (min_le_left _ _).trans hT₁.2⟩, C, hC, ?_⟩
  intro Ω _ I hI k l m
  let J := Resonance I.T (thetaOf ϰ) × (ℕ × ℕ)
  let A := resonances I.T (thetaOf ϰ) m
  let B := cappedScales I.T (m + 1) ×ˢ cappedScales I.T (m + 1)
  let K : Finset J := A ×ˢ B
  choose X hX hXe hXi using fun j : J =>
    hX I (cross_admissible_mono I hI (min_le_left _ _))
      k l m j.1.1.1 j.1.1.2 j.2.1 j.2.2
  refine ⟨fun p => ∑ j ∈ K, X j p, K.stronglyMeasurable_fun_sum (fun j _ => hX j), ?_, ?_⟩
  · filter_upwards [hEq I (cross_admissible_mono I hI (min_le_right _ _)) Q k l m,
      ae_all_iff.2 hXe] with ω hω hXω v hv
    rw [hω v hv, Finset.sum_product]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => hXω (j, p) v hv
  · intro x
    filter_upwards [ae_all_iff.2 fun j =>
      hXi j x 0 I.T le_rfl hI.2.2.1.1.le le_rfl] with ω hω
    rw [show (fun t => ∑ j ∈ K, X j ((t, x), ω)) =
      ∑ j ∈ K, fun t => X j ((t, x), ω) by funext t; rw [Finset.sum_apply] ]
    exact IntervalIntegrable.sum K fun j _ => hω j

/-- Internal. The actual first–third contraction has a.e. measurable time norm
at each cutoff. -/
theorem cutoffContraction13_timeNorm_aemeasurable (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    UniformBound S χ (fun I ϰ _ =>
      ∀ (k l : Fin 2) (m : ℕ), AEMeasurable
        (fun ω => timeNorm I ϰ (-thetaOf ϰ) (contraction13 I ϰ Q k l ω m)) I.P) := by
  unfold UniformBound
  filter_upwards [cutoffContraction13_tensor_version S hχ Q] with C₀ hVersion
  have hSmall : ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), ϰ ∈ Ioo 0 (1 / 2) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with ϰ hϰ hϰ'
    exact ⟨hϰ, hϰ'⟩
  filter_upwards [hVersion, hSmall, eventually_small_contraction_parameters] with ϰ hVersion hs hϰ
  obtain ⟨T₀, hT₀, C, hC, hVersion⟩ := hVersion
  refine ⟨T₀, hT₀, C, hC, ?_⟩
  intro Ω _ I hI k l m
  let : IsProbabilityMeasure I.P := hI.1
  let : MeasurableSpace Y₂ := borel Y₂
  let : BorelSpace Y₂ := ⟨rfl⟩
  let : SecondCountableTopology Y₂ :=
    (Module.finBasis ℝ Y₂).equivFunL.toHomeomorph.secondCountableTopology
  obtain ⟨X, hXm, hXe, hXi⟩ := hVersion I hI k l m
  have ha : -1 < -thetaOf ϰ := by linarith [hϰ.2.2]
  have ha₀ : -thetaOf ϰ < 0 := neg_lt_zero.mpr (pow_pos hs.1 _)
  have hr : 1 ≤ rOf ϰ := by
    unfold rOf
    exact one_le_zpow_of_nonpos₀ hs.1 (hs.2.le.trans (by norm_num)) (by norm_num)
  have hM := aestronglyMeasurable_timeRegLrENorm_of_joint hI.2.2.1.1
    (hI.2.2.1.2.trans (hT₀.2.trans (by norm_num))) ha ha₀
    (ENNReal.one_le_ofReal.2 hr) ENNReal.ofReal_ne_top hXm.measurable hXi
  refine hM.aemeasurable.congr ?_
  filter_upwards [hXe] with ω hω
  exact timeRegLrENorm_congr_of_neg _ ha₀ (fun t ht => funext fun x => hω (t, x) ht)

private theorem cross_eLpNorm_pow {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    {μ : Measure A} {f : A → E} {p : ℝ} (hp : 0 < p) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p = ∫⁻ z, ‖f z‖ₑ ^ p ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hp).ne'
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul,
    one_div, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]

private theorem cross_eLpNorm_mixed_le {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω × Torus2 → E}
    (hX : Measurable X) {r p : ℝ} (hr : 0 < r) (hrp : r ≤ p) {C : ℝ≥0∞}
    (hC : ∀ x, eLpNorm (fun ω => X (ω, x)) (ENNReal.ofReal p) P ≤ C) :
    eLpNorm (fun ω => eLpNorm (fun x => X (ω, x)) (ENNReal.ofReal r) volume)
      (ENNReal.ofReal p) P ≤ (volume (univ : Set Torus2)) ^ (1 / r) * C := by
  let v := volume (univ : Set Torus2)
  let G (ω : Ω) := eLpNorm (fun x => X (ω, x)) (ENNReal.ofReal p) volume
  let H (ω : Ω) := eLpNorm (fun x => X (ω, x)) (ENNReal.ofReal r) volume
  have hp : 0 < p := hr.trans_le hrp
  have hXm (ω : Ω) : AEStronglyMeasurable (fun x => X (ω, x)) volume :=
    (hX.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hXω (x : Torus2) : AEStronglyMeasurable (fun ω => X (ω, x)) P :=
    (hX.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hm (s : ℝ) (hs : 0 < s) :
      Measurable (fun ω => eLpNorm (fun x => X (ω, x)) (ENNReal.ofReal s) volume) := by
    simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hs).ne'
      ENNReal.ofReal_ne_top (hXm _), ENNReal.toReal_ofReal hs.le]
    exact Measurable.pow_const
      ((hX.enorm.pow_const s).lintegral_prod_right' (ν := (volume : Measure Torus2))) _
  have hBound : (∫⁻ ω, G ω ^ p ∂P) ≤ v * C ^ p := by
    simp_rw [G, cross_eLpNorm_pow hp (hXm _)]
    rw [lintegral_lintegral_swap (hX.enorm.pow_const p).aemeasurable]
    calc
      _ ≤ ∫⁻ _ : Torus2, C ^ p := lintegral_mono fun x =>
        (cross_eLpNorm_pow hp (hXω x)).symm.le.trans (ENNReal.rpow_le_rpow (hC x) hp.le)
      _ = _ := by rw [lintegral_const, mul_comm]
  have hG : eLpNorm G (ENNReal.ofReal p) P ≤ v ^ (1 / p) * C := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hp).ne'
      ENNReal.ofReal_ne_top (hm p hp).aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
    simp only [enorm_eq_self]
    refine (ENNReal.rpow_le_rpow hBound (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      one_div, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one]
  let b := 1 / r - 1 / p
  have hb : 0 ≤ b := sub_nonneg.mpr (one_div_le_one_div_of_le hr hrp)
  have hHG (ω : Ω) : H ω ≤ v ^ b * G ω := by
    rw [mul_comm]
    simpa only [H, G, v, b, ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal hp.le, one_div] using
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hrp) (hXm ω)
  calc
    _ ≤ eLpNorm (fun ω => v ^ b * G ω) (ENNReal.ofReal p) P :=
      eLpNorm_mono_enorm (hm r hr).aestronglyMeasurable
        (fun ω => by simpa only [enorm_eq_self] using hHG ω)
    _ = _ * eLpNorm G (ENNReal.ofReal p) P :=
      eLpNorm_const_mul_ennreal (hm p hp).aestronglyMeasurable
    _ ≤ _ := (mul_le_mul_right hG _).trans_eq (by
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ hb (by positivity)]
      congr 2
      dsimp only [b]
      ring)

private theorem cross_tensor_primitive_moment {P : Measure Ω} {X : Z × Ω → Y₂}
    (hX : StronglyMeasurable X) {a b : ℝ} (hab : a ≤ b) (x : Torus2)
    (hInt : ∀ᵐ ω ∂P, IntervalIntegrable (fun t => X ((t, x), ω)) volume a b)
    {p : ℝ} (hp : 1 ≤ p) {C : ℝ≥0∞}
    (hC : ∀ ℓ : Y₂ →L[ℝ] ℝ, ‖ℓ‖ ≤ 1 →
      eLpNorm (fun ω => ∫ t in a..b, ℓ (X ((t, x), ω))) (ENNReal.ofReal p) P ≤ C) :
    eLpNorm (fun ω => ∫ t in a..b, X ((t, x), ω)) (ENNReal.ofReal p) P ≤
      (Fintype.card (ιY × ιY) : ℝ≥0∞) * C := by
  classical
  let : CompleteSpace Y₂ := FiniteDimensional.complete ℝ Y₂
  let e : OrthonormalBasis (ιY × ιY) ℝ Y₂ :=
    OrthonormalBasis.tensorProduct (stdOrthonormalBasis ℝ Y) (stdOrthonormalBasis ℝ Y)
  let ℓ (i : ιY × ιY) : Y₂ →L[ℝ] ℝ := innerSL ℝ (e i)
  let G (ω : Ω) := ∫ t in a..b, X ((t, x), ω)
  let J (i : ιY × ιY) (ω : Ω) := ℓ i (G ω) • e i
  have hm : StronglyMeasurable G := by
    simp_rw [G, intervalIntegral.integral_of_le hab]
    exact (hX.comp_measurable
      ((measurable_snd.prodMk measurable_const).prodMk measurable_fst)).integral_prod_right'
      (ν := volume.restrict (Ioc a b))
  have hJ (i : ιY × ιY) : eLpNorm (J i) (ENNReal.ofReal p) P ≤ C := by
    have hEq : (fun ω => ℓ i (G ω)) =ᵐ[P] fun ω => ∫ t in a..b, ℓ i (X ((t, x), ω)) := by
      filter_upwards [hInt] with ω hω
      dsimp only [G]
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      exact (ℓ i).integral_comp_comm ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hω)
        |>.symm
    have hj : StronglyMeasurable (J i) :=
      ((ℓ i).continuous.comp_stronglyMeasurable hm).smul stronglyMeasurable_const
    refine (eLpNorm_mono_enorm (g := fun ω => ℓ i (G ω)) hj.aestronglyMeasurable
      (fun ω => ?_)).trans ?_
    · dsimp only [J]
      rw [enorm_smul, ← ofReal_norm (e i), e.norm_eq_one, ENNReal.ofReal_one, mul_one]
    · rw [eLpNorm_congr_ae hEq]
      exact hC _ (by simp [ℓ, e.norm_eq_one])
  have hEq : G = ∑ i, J i := by
    funext ω
    rw [Finset.sum_apply]
    exact (e.sum_repr' (G ω)).symm
  change eLpNorm G (ENNReal.ofReal p) P ≤ _
  rw [hEq]
  exact (eLpNorm_sum_le (ENNReal.one_le_ofReal.2 hp)).trans
    ((Finset.sum_le_sum fun i _ => hJ i).trans_eq (by simp [nsmul_eq_mul]))

/-- Internal. Compatible actual tuples have a tensor-valued moment bound in the
prescribed negative time norm. The band decay is at the largest of the four scales. -/
theorem cutoffCrossBand_tensor_timeNorm_moment (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    UniformBound S χ (fun I ϰ C =>
      ∀ (k l : Fin 2) (m jK jL jM jN : ℕ),
        (2 : ℝ) ^ jL ≤ 16 * (2 : ℝ) ^ jK →
        ∀ (α p : ℝ), α ∈ Ioc 0 (thetaOf ϰ) → 2 ≤ p → rOf ϰ ≤ p →
          p⁻¹ < thetaOf ϰ - α →
          let H := max (max ((2 : ℝ) ^ jM) ((2 : ℝ) ^ jL))
            (max ((2 : ℝ) ^ jK) ((2 : ℝ) ^ jN))
          let N (ω : _) := timeNorm I ϰ (-thetaOf ϰ) (fun t x =>
            ∫ η, cutoffCrossBandTensor I ϰ Q k l m jK jL jM jN (t, x) ω η ∂I.P)
          AEMeasurable N I.P ∧ eLpNorm N (ENNReal.ofReal p) I.P ≤
            12 * (Fintype.card (ιY × ιY) : ℝ≥0∞) *
              (volume (univ : Set Torus2)) ^ (1 / rOf ϰ) *
              ENNReal.ofReal (C * (I.T ^ (-deltaLossOf ϰ)) ^ 4 *
                Real.sqrt (p + 2) * H ^ (-2 * α)) *
              (1 - ((2 : ℝ≥0∞)⁻¹) ^ (thetaOf ϰ - α - p⁻¹))⁻¹) := by
  unfold UniformBound
  filter_upwards [cutoffCrossBand_tensor_version S hχ Q, cutoffCrossBand_interval_decay S hχ Q]
    with C₀ hVersion hDecay
  have hSmall : ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), ϰ ∈ Ioo 0 (1 / 2) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with ϰ hϰ hϰ'
    exact ⟨hϰ, hϰ'⟩
  filter_upwards [hVersion, hDecay, hSmall, eventually_small_contraction_parameters]
    with ϰ hVersion hDecay hs hϰ
  obtain ⟨T₁, hT₁, _, _, hVersion⟩ := hVersion
  obtain ⟨T₂, hT₂, C, hC, hDecay⟩ := hDecay
  refine ⟨min T₁ T₂, ⟨lt_min hT₁.1 hT₂.1, (min_le_left _ _).trans hT₁.2⟩, C, hC, ?_⟩
  intro Ω _ I hI k l m jK jL jM jN hBand α p hα hp hrp hgap H N
  let : IsProbabilityMeasure I.P := hI.1
  let : MeasurableSpace Y₂ := borel Y₂
  let : BorelSpace Y₂ := ⟨rfl⟩
  let : SecondCountableTopology Y₂ :=
    (Module.finBasis ℝ Y₂).equivFunL.toHomeomorph.secondCountableTopology
  let : CompleteSpace Y₂ := FiniteDimensional.complete ℝ Y₂
  obtain ⟨X, hXm, hXe, hXi⟩ := hVersion I (cross_admissible_mono I hI (min_le_left _ _))
    k l m jK jL jM jN
  have hT := hI.2.2.1.1
  have hT₀ : I.T ≤ 1 := hI.2.2.1.2.trans ((min_le_left _ _).trans (hT₁.2.trans (by norm_num)))
  have hθ : 0 < thetaOf ϰ := pow_pos hs.1 _
  have hr : 1 ≤ rOf ϰ := one_le_zpow_of_nonpos₀ hs.1
    (hs.2.le.trans (by norm_num)) (by norm_num)
  let U := C * (I.T ^ (-deltaLossOf ϰ)) ^ 4 * Real.sqrt (p + 2) * H ^ (-2 * α)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hInc (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ I.T) :
      eLpNorm (fun ω => eLpNorm (fun x => ∫ t in a..b, X ((t, x), ω))
        (ENNReal.ofReal (rOf ϰ)) volume) (ENNReal.ofReal p) I.P ≤
        ((Fintype.card (ιY × ιY) : ℝ≥0∞) * (volume (univ : Set Torus2)) ^ (1 / rOf ϰ) *
          ENNReal.ofReal U) * ENNReal.ofReal ((b - a) ^ (1 - α)) := by
    have hm : StronglyMeasurable (fun z : Ω × Torus2 => ∫ t in a..b, X ((t, z.2), z.1)) := by
      simp_rw [intervalIntegral.integral_of_le hab]
      exact (hXm.comp_measurable (Measurable.prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
        (measurable_fst.comp measurable_fst))).integral_prod_right'
        (ν := volume.restrict (Ioc a b))
    refine (cross_eLpNorm_mixed_le hm.measurable (zero_lt_one.trans_le hr) hrp (fun x =>
      cross_tensor_primitive_moment hXm hab x (hXi x a b ha hab hb)
        (one_le_two.trans hp) (C := ENNReal.ofReal (U * (b - a) ^ (1 - α)))
        (fun ℓ hℓ => ?_))).trans_eq ?_
    · have he : (fun ω => ∫ t in a..b, ℓ (X ((t, x), ω))) =ᵐ[I.P]
          fun ω => ∫ t in a..b, ℓ (∫ η,
            cutoffCrossBandTensor I ϰ Q k l m jK jL jM jN (t, x) ω η ∂I.P) := by
        filter_upwards [hXe] with ω hω
        apply intervalIntegral.integral_congr_ae_restrict
        rw [uIoc_of_le hab]
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
        exact congrArg ℓ (hω (t, x) ⟨ha.trans_lt ht.1, ht.2.trans hb⟩)
      rw [eLpNorm_congr_ae he]
      refine (hDecay I (cross_admissible_mono I hI (min_le_right _ _)) ℓ k l m jK jL jM jN
        hBand x a b α p ha hab hb ⟨hα.1.le, hα.2.trans hϰ.2.2⟩ hp).trans ?_
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = ‖ℓ‖ * (U * (b - a) ^ (1 - α)) := by dsimp only [U]; ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) hℓ
    · rw [ENNReal.ofReal_mul hU]
      ac_rfl
  have hReg := eLpNorm_timeRegLrENorm_le_of_interval_moments
    (γ := 1 - thetaOf ϰ) (β := 1 - α) hT hT₀ (by linarith [hϰ.2.2])
    (by linarith) (one_le_two.trans hp) (by linarith)
    (ENNReal.one_le_ofReal.2 hr) ENNReal.ofReal_ne_top hXm.measurable
    (fun x => hXi x 0 I.T le_rfl hT.le le_rfl) hInc
  have hSub : 1 - thetaOf ϰ - 1 = -thetaOf ϰ := by ring
  have hGap : 1 - α - (1 - thetaOf ϰ) - p⁻¹ = thetaOf ϰ - α - p⁻¹ := by ring
  simp only [hSub, hGap] at hReg
  have he : (fun ω => timeRegLrENorm I.T (-thetaOf ϰ) (ENNReal.ofReal (rOf ϰ))
      (fun t x => X ((t, x), ω))) =ᵐ[I.P] N := by
    filter_upwards [hXe] with ω hω
    exact timeRegLrENorm_congr_of_neg _ (neg_lt_zero.mpr hθ)
      (fun t ht => funext fun x => hω (t, x) ht)
  refine ⟨hReg.1.aemeasurable.congr he, ?_⟩
  rw [← eLpNorm_congr_ae he]
  exact hReg.2.trans_eq (by dsimp only [U]; ac_rfl)

private theorem cross_ae_slab_of_each_point {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ} {X Y' : Z × Ω → Y₂} (hX : StronglyMeasurable X) (hY : StronglyMeasurable Y')
    (hEq : ∀ v : Z, v.1 ∈ Ioc 0 T → (fun ω => X (v, ω)) =ᵐ[P] fun ω => Y' (v, ω)) :
    ∀ᵐ ω ∂P, (fun v => X (v, ω)) =ᵐ[(volume.restrict (Ioc 0 T)).prod volume]
      fun v => Y' (v, ω) := by
  let : MeasurableSpace Y₂ := borel Y₂
  let : BorelSpace Y₂ := ⟨rfl⟩
  let : SecondCountableTopology Y₂ :=
    (Module.finBasis ℝ Y₂).equivFunL.toHomeomorph.secondCountableTopology
  let μ := (volume.restrict (Ioc 0 T)).prod (volume : Measure Torus2)
  apply (Measure.ae_ae_comm (μ := μ) (ν := P)
    (measurableSet_eq_fun hX.measurable hY.measurable)).1
  exact (Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Ioc)).mono hEq

/-- Internal. The actual copied tensor vanishes on the incompatible band region,
and stabilizes on the terminal slab after its three Wiener plateaux. -/
theorem cutoffCrossBand_tensor_slab_stabilizes (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    UniformBound S χ (fun I ϰ _ =>
      ∀ (k l : Fin 2) (jK jL jM jN : ℕ),
        let μ := (volume.restrict (Ioc 0 I.T)).prod (volume : Measure Torus2)
        let U (m : ℕ) (ω : _) (v : Z) :=
          ∫ η, cutoffCrossBandTensor I ϰ Q k l m jK jL jM jN v ω η ∂I.P
        ((16 * (2 : ℝ) ^ jK < (2 : ℝ) ^ jL) →
          ∀ m : ℕ, ∀ᵐ ω ∂I.P, U m ω =ᵐ[μ] 0) ∧
        ∀ m m' : ℕ, max jL (max jM jN) + 3 ≤ min m m' →
          ∀ᵐ ω ∂I.P, U m ω =ᵐ[μ] U m' ω) := by
  unfold UniformBound
  filter_upwards [cutoffCrossBand_tensor_version S hχ Q, cutoffCrossBand_duhamelFirst S hχ Q,
    eventually_cutoffCrossTestKernel_sq_and_support S hχ Q] with C₀ hVersion hRaw hSupport
  obtain ⟨_, _, _, _, hSupport⟩ := hSupport
  filter_upwards [hVersion, hRaw] with ϰ hVersion hRaw
  obtain ⟨T₁, hT₁, C, hC, hVersion⟩ := hVersion
  obtain ⟨T₂, hT₂, hRaw⟩ := hRaw
  have hT : min T₁ T₂ ∈ Ioc (0 : ℝ) (1 / 128) :=
    ⟨lt_min hT₁.1 hT₂.1, (min_le_left _ _).trans hT₁.2⟩
  refine ⟨min T₁ T₂, hT, C, hC, ?_⟩
  intro Ω _ I hI k l jK jL jM jN μ U
  let : IsProbabilityMeasure I.P := hI.1
  let e : OrthonormalBasis (ιY × ιY) ℝ Y₂ :=
    OrthonormalBasis.tensorProduct (stdOrthonormalBasis ℝ Y) (stdOrthonormalBasis ℝ Y)
  let ℓ (i : ιY × ιY) : Y₂ →L[ℝ] ℝ := innerSL ℝ (e i)
  choose X hm hX _ using fun m =>
    hVersion I (cross_admissible_mono I hI (min_le_left _ _)) k l m jK jL jM jN
  have hSlab : ∀ᵐ v ∂μ, v.1 ∈ Ioc 0 I.T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hTest (v : Z) (hv : v.1 ∈ Ioc 0 I.T) (m : ℕ) (j : ιY × ιY) :=
    (hRaw I (cross_admissible_mono I hI (min_le_right _ _))
      (ℓ j) k l m jK jL jM jN v hv).2
  have hExt (a b : Y₂) (h : ∀ j, ℓ j a = ℓ j b) : a = b := by
    rw [← e.sum_repr' a, ← e.sum_repr' b]
    exact Finset.sum_congr rfl fun j _ => congrArg (fun r : ℝ => r • e j) (h j)
  constructor
  · intro hj m
    have hAt (v : Z) (hv : v.1 ∈ Ioc 0 I.T) :
        (fun ω => X m (v, ω)) =ᵐ[I.P] (0 : Ω → Y₂) := by
      have hZero (j : ιY × ιY) : (fun ω => ℓ j (U m ω v)) =ᵐ[I.P] (0 : Ω → ℝ) := by
        obtain ⟨F, hF, hEq⟩ := hTest v hv m j
        rw [(hSupport I hT.2 hI (ℓ j) k l m jK jL jM jN v hv).2.2 hj] at hF
        have hF₀ : F = 0 := Subtype.ext (Lp.ext
          (hF.trans (Lp.coeFn_zero (E := Y) (p := 2) (μ := (volume : Measure Z))).symm))
        rw [hF₀, map_zero] at hEq
        exact hEq.trans (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := I.P))
      filter_upwards [ae_all_iff.2 hZero, hX m] with ω hω hx
      rw [hx v hv]
      exact hExt _ 0 (fun j => (hω j).trans (map_zero _).symm)
    filter_upwards [cross_ae_slab_of_each_point (hm m) stronglyMeasurable_const hAt, hX m]
      with ω hω hXω
    filter_upwards [hω, hSlab] with v hv ht
    exact (hXω v ht).symm.trans hv
  · intro m m' hj
    have hAt (v : Z) (hv : v.1 ∈ Ioc 0 I.T) :
        (fun ω => X m (v, ω)) =ᵐ[I.P] fun ω => X m' (v, ω) := by
      have hSame (j : ιY × ιY) : (fun ω => ℓ j (U m ω v)) =ᵐ[I.P] fun ω => ℓ j (U m' ω v) := by
        obtain ⟨F, hF, hEq⟩ := hTest v hv m j
        obtain ⟨F', hF', hEq'⟩ := hTest v hv m' j
        have hKernel : cutoffCrossTestKernel I Q (ℓ j) k l m jK jL jM jN v =ᵐ[volume]
            cutoffCrossTestKernel I Q (ℓ j) k l m' jK jL jM jN v :=
          ae_of_all _ (cutoffCrossTestKernel_eq_of_plateau I hχ hI.2.2.2.1 Q (ℓ j) k l
            (hj.trans (min_le_left _ _)) (hj.trans (min_le_right _ _)) v)
        have he : F = F' := Subtype.ext (Lp.ext (hF.trans (hKernel.trans hF'.symm)))
        rw [he] at hEq
        exact hEq.trans hEq'.symm
      filter_upwards [ae_all_iff.2 hSame, hX m, hX m'] with ω hω h₁ h₂
      rw [h₁ v hv, h₂ v hv]
      exact hExt _ _ (fun j => hω j)
    filter_upwards [cross_ae_slab_of_each_point (hm m) (hm m') hAt, hX m, hX m']
      with ω hω h₁ h₂
    filter_upwards [hω, hSlab] with v hv ht
    exact (h₁ v ht).symm.trans (hv.trans (h₂ v ht))

/-- Internal. The moment of the cutoff supremum of a compatible tensor tuple
costs at most the number of cutoffs up to its Wiener plateau. -/
theorem cutoffCrossBand_tensor_timeNorm_sup_moment (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    UniformBound S χ (fun I ϰ C =>
      ∀ (k l : Fin 2) (jK jL jM jN : ℕ),
        (2 : ℝ) ^ jL ≤ 16 * (2 : ℝ) ^ jK →
        ∀ (α p : ℝ), α ∈ Ioc 0 (thetaOf ϰ) → 2 ≤ p → rOf ϰ ≤ p →
          p⁻¹ < thetaOf ϰ - α →
          let H := max (max ((2 : ℝ) ^ jM) ((2 : ℝ) ^ jL))
            (max ((2 : ℝ) ^ jK) ((2 : ℝ) ^ jN))
          let N (m : ℕ) (ω : _) := timeNorm I ϰ (-thetaOf ϰ) (fun t x =>
            ∫ η, cutoffCrossBandTensor I ϰ Q k l m jK jL jM jN (t, x) ω η ∂I.P)
          let A (ω : _) := ⨆ m, N m ω
          (∀ m, AEMeasurable (N m) I.P) ∧
            AEMeasurable A I.P ∧ eLpNorm A (ENNReal.ofReal p) I.P ≤
            ((max jL (max jM jN) + 4 : ℕ) : ℝ≥0∞) *
              (12 * (Fintype.card (ιY × ιY) : ℝ≥0∞) *
                (volume (univ : Set Torus2)) ^ (1 / rOf ϰ) *
                ENNReal.ofReal (C * (I.T ^ (-deltaLossOf ϰ)) ^ 4 *
                  Real.sqrt (p + 2) * H ^ (-2 * α)) *
                (1 - ((2 : ℝ≥0∞)⁻¹) ^ (thetaOf ϰ - α - p⁻¹))⁻¹)) := by
  unfold UniformBound
  filter_upwards [cutoffCrossBand_tensor_timeNorm_moment S hχ Q,
    cutoffCrossBand_tensor_slab_stabilizes S hχ Q] with C₀ hMom hStab
  filter_upwards [hMom, hStab] with ϰ hMom hStab
  obtain ⟨T₁, hT₁, C, hC, hMom⟩ := hMom
  obtain ⟨T₂, hT₂, _, _, hStab⟩ := hStab
  refine ⟨min T₁ T₂, ⟨lt_min hT₁.1 hT₂.1, (min_le_left _ _).trans hT₁.2⟩, C, hC, ?_⟩
  intro Ω _ I hI k l jK jL jM jN hBand α p hα hp hr hgap H N A
  let J := max jL (max jM jN) + 3
  let B := 12 * (Fintype.card (ιY × ιY) : ℝ≥0∞) *
    (volume (univ : Set Torus2)) ^ (1 / rOf ϰ) *
    ENNReal.ofReal (C * (I.T ^ (-deltaLossOf ϰ)) ^ 4 * Real.sqrt (p + 2) * H ^ (-2 * α)) *
    (1 - ((2 : ℝ≥0∞)⁻¹) ^ (thetaOf ϰ - α - p⁻¹))⁻¹
  have hN (m : ℕ) : AEMeasurable (N m) I.P ∧ eLpNorm (N m) (ENNReal.ofReal p) I.P ≤ B :=
    hMom I (cross_admissible_mono I hI (min_le_left _ _)) k l m jK jL jM jN hBand α p
      hα hp hr hgap
  have hA : AEMeasurable A I.P := AEMeasurable.iSup fun m => (hN m).1
  have hPlateau : ∀ᵐ ω ∂I.P, ∀ m, J ≤ m → N m ω = N J ω := by
    apply ae_all_iff.2
    intro m
    by_cases hm : J ≤ m
    · filter_upwards [(hStab I (cross_admissible_mono I hI (min_le_right _ _))
        k l jK jL jM jN).2 m J (le_min hm le_rfl)] with ω hEq _
      exact timeRegLrENorm_congr_slab_ae (neg_lt_zero.mpr (hα.1.trans_le hα.2)) _ hEq
    · exact ae_of_all _ fun _ h => (hm h).elim
  have hDom : A ≤ᵐ[I.P] fun ω => ∑ m ∈ Finset.range (J + 1), N m ω := by
    filter_upwards [hPlateau] with ω hω
    change (⨆ m, N m ω) ≤ _
    apply iSup_le
    intro m
    by_cases hm : J ≤ m
    · rw [hω m hm]
      exact Finset.single_le_sum (f := fun m => N m ω) (fun _ _ => zero_le)
        (Finset.mem_range.2 (Nat.lt_succ_self J))
    · exact Finset.single_le_sum (f := fun m => N m ω) (fun _ _ => zero_le)
        (Finset.mem_range.2 (Nat.lt_succ_of_le (le_of_lt (lt_of_not_ge hm))))
  refine ⟨fun m => (hN m).1, hA, ?_⟩
  calc
    _ ≤ eLpNorm (∑ m ∈ Finset.range (J + 1), N m) (ENNReal.ofReal p) I.P := by
      apply eLpNorm_mono_enorm_ae hA.aestronglyMeasurable
      exact hDom.mono fun ω hω => by simpa only [enorm_eq_self, Finset.sum_apply] using hω
    _ ≤ ∑ m ∈ Finset.range (J + 1), B :=
      (eLpNorm_sum_le (ENNReal.one_le_ofReal.2 (one_le_two.trans hp))).trans
        (Finset.sum_le_sum fun m _ => (hN m).2)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private abbrev BandQuad := (ℕ × ℕ) × (ℕ × ℕ)
private def bandRank (j : BandQuad) : ℕ := max (max j.1.1 j.1.2) (max j.2.1 j.2.2)
private noncomputable def bandScale (j : BandQuad) : ℝ :=
  max (max ((2 : ℝ) ^ j.2.1) ((2 : ℝ) ^ j.1.2))
    (max ((2 : ℝ) ^ j.1.1) ((2 : ℝ) ^ j.2.2))

private noncomputable def bandWeight (α : ℝ) (j : BandQuad) : ℝ≥0∞ :=
  (↑(bandRank j + 4) : ℝ≥0∞) * ENNReal.ofReal (bandScale j ^ (-2 * α))

private theorem bandWeight_summable {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ (∑' j, bandWeight α j) ≤ C := by
  let q := ENNReal.ofReal ((2 : ℝ) ^ (-α / 4))
  let r := q ^ 4
  have hq : q < 1 := ENNReal.ofReal_lt_one.2
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hr : r < 1 := by
    dsimp only [r]
    exact pow_lt_one₀ zero_le hq (by decide)
  have h := tsum_pow_four_max_le hq
  let G := (1 - r)⁻¹
  let K := ((1 - q)⁻¹) ^ 4
  have hG : G ≠ ⊤ := by
    dsimp only [G]
    rw [← ENNReal.tsum_geometric]
    exact (tsum_geometric_lt_top.2 hr).ne
  refine ⟨4 * G * K, ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hG) h.2, ?_⟩
  have hScale (j : BandQuad) :
      ENNReal.ofReal (bandScale j ^ (-2 * α)) = (r ^ bandRank j) ^ 2 := by
    have hm : Monotone (fun i : ℕ => (2 : ℝ) ^ i) := pow_right_mono₀ (by norm_num)
    unfold bandScale bandRank
    simp_rw [← hm.map_max]
    rw [show max (max j.2.1 j.1.2) (max j.1.1 j.2.2) =
      max (max j.1.1 j.1.2) (max j.2.1 j.2.2) by ac_rfl]
    dsimp only [r, q]
    rw [← pow_mul, ← pow_mul, ← ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) _),
      ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_natCast_mul (by norm_num)]
    push_cast
    congr 2
    ring
  have hCount (n : ℕ) : ((n + 1 : ℕ) : ℝ≥0∞) * r ^ n ≤ G := by
    calc
      _ = ∑ _ ∈ Finset.range (n + 1), r ^ n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range (n + 1), r ^ i :=
        Finset.sum_le_sum fun i hi => pow_le_pow_of_le_one zero_le hr.le
          (Nat.le_of_lt_succ (Finset.mem_range.1 hi))
      _ ≤ _ := (sum_le_tsum _).trans_eq (ENNReal.tsum_geometric _)
  calc
    _ ≤ ∑' j : BandQuad, 4 * G * r ^ bandRank j := tsum_le_tsum fun j => by
      let n := bandRank j
      have hCast : ((n + 4 : ℕ) : ℝ≥0∞) ≤ 4 * ((n + 1 : ℕ) : ℝ≥0∞) := by
        exact_mod_cast (show n + 4 ≤ 4 * (n + 1) by omega)
      rw [bandWeight, hScale, pow_two]
      calc
        _ ≤ (4 * ((n + 1 : ℕ) : ℝ≥0∞)) * (r ^ n * r ^ n) := mul_le_mul_left hCast _
        _ = 4 * (((n + 1 : ℕ) : ℝ≥0∞) * r ^ n) * r ^ n := by ac_rfl
        _ ≤ _ := mul_le_mul_left (mul_le_mul_right (hCount n) _) _
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right h.1 _

private theorem cross_tsum_moments {P : Measure Ω} [IsProbabilityMeasure P]
    {F : BandQuad → Ω → ℝ≥0∞} (hF : ∀ j, AEMeasurable (F j) P)
    {b : BandQuad → ℝ≥0∞} {p : ℝ} (hp : 1 ≤ p)
    (hB : ∀ j, eLpNorm (F j) (ENNReal.ofReal p) P ≤ b j) :
    eLpNorm (fun ω => ∑' j, F j ω) (ENNReal.ofReal p) P ≤ ∑' j, b j := by
  let e : ℕ ≃ BandQuad :=
    Nat.pairEquiv.symm.trans (Equiv.prodCongr Nat.pairEquiv.symm Nat.pairEquiv.symm)
  let U (n : ℕ) := (hF (e n)).mk (F (e n))
  have hU (n : ℕ) : F (e n) =ᵐ[P] U n := (hF (e n)).ae_eq_mk
  have hEq : (fun ω => ∑' j, F j ω) =ᵐ[P] fun ω => ∑' n, U n ω := by
    filter_upwards [ae_all_iff.2 hU] with ω hω
    rw [← e.tsum_eq (fun j => F j ω)]
    exact tsum_congr hω
  rw [eLpNorm_congr_ae hEq, ← e.tsum_eq b]
  have h := eLpNorm_tsum_weighted_iSup_ennreal_le (ι := fun _ => Unit)
    (D := fun n _ => U n) (fun n _ => (hF (e n)).measurable_mk) hp
    (fun _ => 1) (fun n => b (e n)) (fun _ => ENNReal.one_ne_top)
    (fun n _ => (eLpNorm_congr_ae (hU n).symm).le.trans (hB (e n)))
  simpa only [iSup_unique, one_mul, Fintype.card_unit, Nat.cast_one, ENNReal.one_rpow] using h

private theorem cross_timeReg_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T a : ℝ) (r : ℝ≥0∞) : timeRegLrENorm T a r (0 : ℝ → Torus2 → E) = 0 := by
  simpa only [zero_smul, enorm_zero, zero_mul] using
    timeRegLrENorm_smul T a r (0 : ℝ) (0 : ℝ → Torus2 → E)

private theorem cross_control_recombine {E : Type*} [AddCommGroup E]
    {P : Measure Ω} [IsProbabilityMeasure P] (N : E → ℝ≥0∞)
    (h0 : N 0 = 0) (hNeg : ∀ y, N (-y) = N y) (hAdd : ∀ y z, N (y + z) ≤ N y + N z)
    (K : ℕ → Finset BandQuad) (U : Ω → ℕ → BandQuad → E)
    (hZero : ∀ ω m j, j ∉ K m → U ω m j = 0) {X : Ω → ℕ → E}
    (hEq : ∀ᵐ ω ∂P, ∀ m, N (X ω m) = N (∑ j ∈ K m, U ω m j))
    (hDiff : ∀ᵐ ω ∂P, ∀ m m', N (X ω m - X ω m') =
      N ((∑ j ∈ K m, U ω m j) - ∑ j ∈ K m', U ω m' j))
    (hX : ∀ m, AEMeasurable (fun ω => N (X ω m)) P)
    (hs : ∀ᵐ ω ∂P, ∀ j, ∃ m₀ : ℕ, ∀ mm : ℕ × ℕ, (m₀, m₀) ≤ mm →
      N (U ω mm.1 j - U ω mm.2 j) = 0)
    {M : ℝ}
    (hm : ∀ j, AEMeasurable (fun ω => ⨆ m, N (U ω m j)) P)
    (hM : ∀ p : ℝ, 2 ≤ p →
      eLpNorm (fun ω => ∑' j, ⨆ m, N (U ω m j)) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (M * p ^ (1 / 2 : ℝ))) :
    Control P X N 1 M := by
  classical
  let W (ω : Ω) (j : BandQuad) := ⨆ m, N (U ω m j)
  let A (ω : Ω) := ∑' j, W ω j
  have hA : AEMeasurable A P := AEMeasurable.tsum hm
  have hFin : ∀ᵐ ω ∂P, A ω ≠ ⊤ := by
    refine (ae_lt_top' hA ?_).mono fun _ h => h.ne
    have hL := eLpNorm_le_eLpNorm_of_exponent_le (μ := P) (f := A)
      (by norm_num : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 : ℝ))
    rw [eLpNorm_one_eq_lintegral_enorm hA.aestronglyMeasurable] at hL
    simp only [enorm_eq_self] at hL
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hL.trans (hM 2 le_rfl))
  have hSum (s : Finset BandQuad) (F : BandQuad → E) :
      N (∑ j ∈ s, F j) ≤ ∑ j ∈ s, N (F j) := by
    induction s using Finset.induction_on with
    | empty => simp [h0]
    | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj]
        exact (hAdd _ _).trans (add_le_add_right ih _)
  have ha : AEMeasurable (fun ω => ⨆ m, N (X ω m)) P := AEMeasurable.iSup hX
  refine ⟨⟨ha, ?_⟩, hX, ?_⟩
  · intro p hp
    have hLe : (fun ω => ⨆ m, N (X ω m)) ≤ᵐ[P] A := by
      filter_upwards [hEq] with ω hω
      refine iSup_le fun m => ?_
      rw [hω m]
      exact (hSum _ _).trans ((Finset.sum_le_sum fun j _ => le_iSup (fun n => N (U ω n j)) m)
        |>.trans (sum_le_tsum (K m)))
    refine (eLpNorm_mono_enorm_ae (g := A) ha.aestronglyMeasurable
      (hLe.mono fun _ h => by simpa only [enorm_eq_self] using h)).trans ?_
    simpa only [Nat.cast_one] using hM p hp
  · filter_upwards [hDiff, hFin, hs] with ω hω hF hs'
    let D (mm : ℕ × ℕ) (j : BandQuad) := N (U ω mm.1 j - U ω mm.2 j)
    have hDom (mm : ℕ × ℕ) (j : BandQuad) : D mm j ≤ 2 * W ω j := by
      calc
        _ ≤ N (U ω mm.1 j) + N (U ω mm.2 j) := by
          dsimp only [D]
          rw [sub_eq_add_neg]
          exact (hAdd _ _).trans_eq (by rw [hNeg])
        _ ≤ W ω j + W ω j :=
          add_le_add (le_iSup (fun n => N (U ω n j)) mm.1)
            (le_iSup (fun n => N (U ω n j)) mm.2)
        _ = _ := (two_mul _).symm
    have hB : (∑' j, 2 * W ω j) ≠ ⊤ := by
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_ne_top (by norm_num) hF
    have hLim := tendsto_tsum_cutoffDifferences_of_plateau D (fun j => 2 * W ω j) hB hDom hs'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
      (.of_forall fun _ => zero_le) (.of_forall fun mm => ?_)
    let s := K mm.1 ∪ K mm.2
    have h₁ : ∑ j ∈ K mm.1, U ω mm.1 j = ∑ j ∈ s, U ω mm.1 j :=
      Finset.sum_subset Finset.subset_union_left fun j _ hj => hZero _ _ _ hj
    have h₂ : ∑ j ∈ K mm.2, U ω mm.2 j = ∑ j ∈ s, U ω mm.2 j :=
      Finset.sum_subset Finset.subset_union_right fun j _ hj => hZero _ _ _ hj
    rw [hω, h₁, h₂, ← Finset.sum_sub_distrib]
    exact (hSum _ _).trans (sum_le_tsum s)

private def cross_bandEmbedding (T θ : ℝ) : Resonance T θ × (ℕ × ℕ) ↪ BandQuad :=
  ⟨fun j => (j.1.val, j.2), fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h))
    (congrArg (fun ab : BandQuad => ab.2) h)⟩

private noncomputable def cross_bandFinset (T θ : ℝ) (m : ℕ) : Finset BandQuad :=
  ((resonances T θ m) ×ˢ (cappedScales T (m + 1) ×ˢ cappedScales T (m + 1))).map
    (cross_bandEmbedding T θ)

private theorem cross_bandFinset_stable (T θ : ℝ) (j : BandQuad) {m m' : ℕ}
    (hm : bandRank j ≤ m) (hm' : bandRank j ≤ m') :
    j ∈ cross_bandFinset T θ m ↔ j ∈ cross_bandFinset T θ m' := by
  suffices ∀ m m' : ℕ, bandRank j ≤ m → bandRank j ≤ m' →
      j ∈ cross_bandFinset T θ m → j ∈ cross_bandFinset T θ m' from
    ⟨this _ _ hm hm', this _ _ hm' hm⟩
  intro a b _ hb ha
  classical
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 ha
  refine Finset.mem_map.2 ⟨i, ?_, rfl⟩
  simp only [Finset.mem_product, cappedScales, Finset.mem_filter, Finset.mem_range] at hi ⊢
  have h₁ := (le_max_left i.1.val.1 i.1.val.2).trans
    (le_max_left (max i.1.val.1 i.1.val.2) (max i.2.1 i.2.2)) |>.trans hb
  have h₂ := (le_max_right i.1.val.1 i.1.val.2).trans
    (le_max_left (max i.1.val.1 i.1.val.2) (max i.2.1 i.2.2)) |>.trans hb
  have h₃ := (le_max_left i.2.1 i.2.2).trans
    (le_max_right (max i.1.val.1 i.1.val.2) (max i.2.1 i.2.2)) |>.trans hb
  have h₄ := (le_max_right i.2.1 i.2.2).trans
    (le_max_right (max i.1.val.1 i.1.val.2) (max i.2.1 i.2.2)) |>.trans hb
  refine ⟨?_, ⟨by omega, hi.2.1.2⟩, ⟨by omega, hi.2.2.2⟩⟩
  simp only [resonances, Finset.mem_preimage, Finset.mem_product, Finset.mem_range]
  exact ⟨by omega, by omega⟩

private theorem cross_wienerRank_le (j : BandQuad) :
    max j.1.2 (max j.2.1 j.2.2) ≤ bandRank j :=
  max_le (le_max_right _ _ |>.trans (le_max_left _ _)) (le_max_right _ _)

private theorem cross_loss_le {T ϰ : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1)
    (hϰ : 0 < ϰ) (hϰ₂ : ϰ < 1 / 2) :
    (T ^ (-deltaLossOf ϰ)) ^ 4 ≤ T ^ (-(3 * lambda1Of ϰ / 2)) := by
  rw [← Real.rpow_mul_natCast hT.le]
  apply Real.rpow_le_rpow_of_exponent_ge hT hT₁
  have hϰ₁ : ϰ ≤ 1 := by linarith
  have ha : ϰ ^ (256 : ℕ) ≤ ϰ ^ (4 : ℕ) :=
    pow_le_pow_of_le_one hϰ.le hϰ₁ (by decide)
  have hb : ϰ ^ (2 : ℕ) ≤ 1 / 4 := by nlinarith [sq_nonneg (1 / 2 - ϰ)]
  have hc : ϰ ^ (4 : ℕ) ≤ ϰ ^ (2 : ℕ) / 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg ϰ)]
  have hd := ha.trans hc
  simp only [deltaLossOf, lambda1Of, Nat.cast_ofNat]
  linarith [sq_nonneg ϰ]

/-- Internal. The first–third contraction is controlled in the tensor-valued time norm. -/
theorem cutoffContraction13_control (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    UniformBound S χ (fun I ϰ C => ∀ k l : Fin 2,
      Control I.P (contraction13 I ϰ Q k l) (timeNorm I ϰ (-thetaOf ϰ)) 1
        (rawScale I.T ϰ C 3)) := by
  classical
  unfold UniformBound
  filter_upwards [cutoffCrossBand_tensor_timeNorm_sup_moment S hχ Q,
    cutoffCrossBand_tensor_slab_stabilizes S hχ Q, cutoffCross_eq_finset_sum S hχ,
    cutoffContraction13_timeNorm_aemeasurable S hχ Q] with C₀ hMom hStab hExpand hMeas
  filter_upwards [hMom, hStab, hExpand, hMeas, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with ϰ hMom hStab hExpand hMeas hϰ hϰ₂
  obtain ⟨T₁, hT₁, C, hC, hMom⟩ := hMom
  obtain ⟨T₂, hT₂, _, _, hStab⟩ := hStab
  obtain ⟨T₃, hT₃, _, _, hExpand⟩ := hExpand
  obtain ⟨T₄, hT₄, _, _, hMeas⟩ := hMeas
  have hϰ : 0 < ϰ := hϰ
  have hϰ₂ : ϰ < 1 / 2 := hϰ₂
  have hθ : 0 < thetaOf ϰ := pow_pos hϰ _
  have hr : 1 ≤ rOf ϰ := one_le_rOf hϰ (by linarith)
  let α := thetaOf ϰ / 2
  have hα : α ∈ Ioc 0 (thetaOf ϰ) := ⟨by dsimp [α]; positivity, by dsimp [α]; linarith⟩
  let p₀ := max (rOf ϰ) (4 / thetaOf ϰ + 2)
  have hp₀ : 2 ≤ p₀ :=
    (le_add_of_nonneg_left (div_nonneg (by norm_num) hθ.le)).trans (le_max_right _ _)
  let b : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹
  have hb : b < 1 := by norm_num [b]
  let g := (1 - b ^ (thetaOf ϰ / 4))⁻¹
  have hg : g ≠ ⊤ := ENNReal.inv_ne_top.2
    (tsub_pos_of_lt (ENNReal.rpow_lt_one hb (by positivity))).ne'
  let A := 12 * (Fintype.card (ιY × ιY) : ℝ≥0∞) *
    (volume (univ : Set Torus2)) ^ (1 / rOf ϰ) * g
  have hA : A ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _))
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_)) hg
    exact measure_ne_top _ _
  obtain ⟨B, hB, hw⟩ := bandWeight_summable hα.1
  let R := 1 + C * Real.sqrt (p₀ + 2) * (A * B).toReal
  have hR : 0 < R := by
    dsimp only [R]
    have := Real.sqrt_nonneg (p₀ + 2)
    positivity
  let T₀ := min (min T₁ T₂) (min T₃ T₄)
  have h₁ : T₀ ≤ T₁ := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : T₀ ≤ T₂ := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : T₀ ≤ T₃ := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : T₀ ≤ T₄ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨T₀, ⟨lt_min (lt_min hT₁.1 hT₂.1) (lt_min hT₃.1 hT₄.1), h₁.trans hT₁.2⟩,
    R, hR, ?_⟩
  intro Ω _ I hI k l
  let : IsProbabilityMeasure I.P := hI.1
  let N := timeNorm I ϰ (-thetaOf ϰ) (F := Y₂)
  let K := cross_bandFinset I.T (thetaOf ϰ)
  let F (ω : Ω) (m : ℕ) (j : BandQuad) (t : ℝ) (x : Torus2) :=
    ∫ η, cutoffCrossBandTensor I ϰ Q k l m j.1.1 j.1.2 j.2.1 j.2.2 (t, x) ω η ∂I.P
  let U (ω : Ω) (m : ℕ) (j : BandQuad) := if j ∈ K m then F ω m j else 0
  let X := contraction13 I ϰ Q k l
  have h0 : N 0 = 0 := cross_timeReg_zero _ _ _
  have hre : 1 ≤ ENNReal.ofReal (rOf ϰ) := ENNReal.one_le_ofReal.2 hr
  have hNeg (y : ℝ → Torus2 → Y₂) : N (-y) = N y := by
    change timeNorm I ϰ (-thetaOf ϰ) (-y) = _
    rw [← neg_one_smul ℝ y]
    simp only [N, timeNorm, timeRegLrENorm_smul, enorm_neg, enorm_one, one_mul]
  have hAdd : ∀ y z, N (y + z) ≤ N y + N z := fun y z =>
    timeRegLrENorm_add_le I.T (-thetaOf ϰ) hre y z
  have hZero (ω : Ω) (m : ℕ) (j : BandQuad) (hj : j ∉ K m) : U ω m j = 0 :=
    ite_eq_right hj
  have hEq : ∀ᵐ ω ∂I.P, ∀ m t, t ∈ Ioc 0 I.T →
      X ω m t = (∑ j ∈ K m, U ω m j) t := by
    filter_upwards [ae_all_iff.2 (hExpand I (cross_admissible_mono I hI h₃) Q k l)]
      with ω hω m t ht
    funext x
    calc
      _ = ∑ j ∈ resonances I.T (thetaOf ϰ) m,
          ∑ p ∈ cappedScales I.T (m + 1) ×ˢ cappedScales I.T (m + 1),
            F ω m (j.val, p) t x := hω m (t, x) ht
      _ = _ := by
        simp only [Finset.sum_apply, K, cross_bandFinset, Finset.sum_map, ← Finset.sum_product']
        apply Finset.sum_congr rfl
        intro j hj
        have hm : cross_bandEmbedding I.T (thetaOf ϰ) j ∈ K m := Finset.mem_map.2 ⟨j, hj, rfl⟩
        exact congrFun (congrFun (ite_eq_left hm).symm t) x
  have hCut : ∀ᵐ ω ∂I.P, ∀ m, N (X ω m) = N (∑ j ∈ K m, U ω m j) :=
    hEq.mono fun ω hω m =>
      timeRegLrENorm_congr_of_neg _ (neg_lt_zero.mpr hθ) (hω m)
  have hDiff : ∀ᵐ ω ∂I.P, ∀ m m', N (X ω m - X ω m') =
      N ((∑ j ∈ K m, U ω m j) - ∑ j ∈ K m', U ω m' j) :=
    hEq.mono fun ω hω m m' =>
      timeRegLrENorm_congr_of_neg _ (neg_lt_zero.mpr hθ)
        (fun t ht => congrArg₂ (· - ·) (hω m t ht) (hω m' t ht))
  have hS (j : BandQuad) :=
    hStab I (cross_admissible_mono I hI h₂) k l j.1.1 j.1.2 j.2.1 j.2.2
  have hPlateau : ∀ᵐ ω ∂I.P, ∀ j : BandQuad, ∃ m₀ : ℕ,
      ∀ mm : ℕ × ℕ, (m₀, m₀) ≤ mm → N (U ω mm.1 j - U ω mm.2 j) = 0 := by
    apply ae_all_iff.2
    intro j
    let μ := (volume.restrict (Ioc 0 I.T)).prod (volume : Measure Torus2)
    have ha : ∀ᵐ ω ∂I.P, ∀ m m' : ℕ, bandRank j + 3 ≤ min m m' →
        Function.uncurry (F ω m j) =ᵐ[μ] Function.uncurry (F ω m' j) := by
      refine ae_all_iff.2 fun m => ae_all_iff.2 fun m' => ?_
      by_cases h : bandRank j + 3 ≤ min m m'
      · exact ((hS j).2 m m' (Nat.add_le_add_right (cross_wienerRank_le j) 3 |>.trans h)).mono
          fun _ he _ => he
      · exact ae_of_all _ fun _ h' => (h h').elim
    refine ha.mono fun ω hω => ?_
    refine ⟨bandRank j + 3, fun mm hmm => ?_⟩
    have hmin : bandRank j + 3 ≤ min mm.1 mm.2 := le_min hmm.1 hmm.2
    have hj₁ : bandRank j ≤ mm.1 := (Nat.le_add_right _ _).trans hmm.1
    have hj₂ : bandRank j ≤ mm.2 := (Nat.le_add_right _ _).trans hmm.2
    have he := cross_bandFinset_stable I.T (thetaOf ϰ) j hj₁ hj₂
    by_cases hm : j ∈ K mm.1
    · have e₁ : U ω mm.1 j = F ω mm.1 j := ite_eq_left hm
      have e₂ : U ω mm.2 j = F ω mm.2 j := ite_eq_left (he.1 hm)
      rw [e₁, e₂]
      apply (timeRegLrENorm_congr_slab_ae (neg_lt_zero.mpr hθ) _ ?_).trans h0
      exact (hω mm.1 mm.2 hmin).mono fun _ hv =>
        sub_eq_zero.mpr hv
    · rw [hZero ω mm.1 j hm, hZero ω mm.2 j (fun h' => hm (he.2 h')), sub_zero, h0]
  let W (j : BandQuad) (ω : Ω) := ⨆ m, N (U ω m j)
  have hN (j : BandQuad) (m : ℕ) :
      AEMeasurable (fun ω => N (F ω m j)) I.P := by
    by_cases hc : (2 : ℝ) ^ j.1.2 ≤ 16 * (2 : ℝ) ^ j.1.1
    · have hp : p₀⁻¹ ≤ thetaOf ϰ / 4 := by
        rw [inv_le_comm₀ (by linarith) (by positivity), inv_div]
        exact (le_add_of_nonneg_right (by norm_num)).trans (le_max_right _ _)
      exact (hMom I (cross_admissible_mono I hI h₁) k l _ _ _ _ hc
        α p₀ hα hp₀ (le_max_left _ _) (by dsimp [α]; linarith)).1 m
    · have he : (fun ω => N (F ω m j)) =ᵐ[I.P] 0 :=
        ((hS j).1 (lt_of_not_ge hc) m).mono fun _ he =>
          (timeRegLrENorm_congr_slab_ae (neg_lt_zero.mpr hθ) _ he).trans h0
      exact aemeasurable_const.congr he.symm
  have hW (j : BandQuad) : AEMeasurable (W j) I.P := by
    refine AEMeasurable.iSup fun m => ?_
    by_cases hm : j ∈ K m
    · simpa only [U, ite_eq_left hm] using hN j m
    · simp only [U, ite_eq_right hm, h0]
      exact aemeasurable_const
  refine cross_control_recombine N h0 hNeg hAdd K U hZero hCut hDiff
    (hMeas I (cross_admissible_mono I hI h₄) k l) hPlateau hW ?_
  intro p hp
  let p' := max p p₀
  have hp' : 2 ≤ p' := hp.trans (le_max_left _ _)
  have hrp' : rOf ϰ ≤ p' := (le_max_left _ _).trans (le_max_right _ _)
  have hInv : p'⁻¹ ≤ thetaOf ϰ / 4 := by
    rw [inv_le_comm₀ (by linarith) (by positivity), inv_div]
    exact (le_add_of_nonneg_right (by norm_num)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  let D := C * (I.T ^ (-deltaLossOf ϰ)) ^ 4 * Real.sqrt (p' + 2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hBand (j : BandQuad) :
      eLpNorm (W j) (ENNReal.ofReal p) I.P ≤ A * ENNReal.ofReal D * bandWeight α j := by
    by_cases hc : (2 : ℝ) ^ j.1.2 ≤ 16 * (2 : ℝ) ^ j.1.1
    · have h := hMom I (cross_admissible_mono I hI h₁) k l j.1.1 j.1.2 j.2.1 j.2.2 hc
          α p' hα hp' hrp' (by dsimp [α]; linarith)
      have hDom (ω : Ω) : W j ω ≤ ⨆ m, N (F ω m j) := by
        apply iSup_le
        intro m
        by_cases hm : j ∈ K m
        · simp only [U, ite_eq_left hm]
          exact le_iSup (fun m => N (F ω m j)) m
        · simp only [U, ite_eq_right hm, h0, zero_le]
      have hG :
          (1 - b ^ (thetaOf ϰ - α - p'⁻¹))⁻¹ ≤ g := by
        apply ENNReal.inv_le_inv.2
        exact tsub_le_tsub_left (ENNReal.rpow_le_rpow_of_exponent_ge hb.le
          (by dsimp [α]; linarith)) _
      have hRank : ((max j.1.2 (max j.2.1 j.2.2) + 4 : ℕ) : ℝ≥0∞) ≤
          (↑(bandRank j + 4) : ℝ≥0∞) := by
        exact_mod_cast Nat.add_le_add_right (cross_wienerRank_le j) 4
      refine (eLpNorm_le_eLpNorm_of_exponent_le
        (ENNReal.ofReal_le_ofReal (le_max_left p p₀))).trans ?_
      refine (eLpNorm_mono_enorm_ae (hW j).aestronglyMeasurable
        (ae_of_all _ (fun ω => by simpa only [enorm_eq_self] using hDom ω))).trans (h.2.2.trans ?_)
      change _ * (12 * _ * _ *
        ENNReal.ofReal (D * bandScale j ^ (-2 * α)) *
        (1 - b ^ (thetaOf ϰ - α - p'⁻¹))⁻¹) ≤ _
      rw [ENNReal.ofReal_mul hD]
      dsimp only [bandWeight, A]
      calc
        _ ≤ _ * (12 * _ * _ * (ENNReal.ofReal D *
            ENNReal.ofReal (bandScale j ^ (-2 * α))) * g) :=
          mul_le_mul' hRank (mul_le_mul_right hG _)
        _ = _ := by ac_rfl
    · have he : W j =ᵐ[I.P] 0 := by
        filter_upwards [ae_all_iff.2 ((hS j).1 (lt_of_not_ge hc))] with ω hω
        change (⨆ m, N (U ω m j)) = 0
        apply le_antisymm (iSup_le fun m => ?_) zero_le
        by_cases hm : j ∈ K m
        · simp only [U, ite_eq_left hm]
          exact ((timeRegLrENorm_congr_slab_ae (neg_lt_zero.mpr hθ) _ (hω m)).trans h0).le
        · simp only [U, ite_eq_right hm, h0, le_rfl]
      rw [eLpNorm_congr_ae he, eLpNorm_zero]
      exact zero_le
  have hT := hI.2.2.1.1
  have hTle : I.T ≤ 1 := (hI.2.2.1.2.trans (h₁.trans hT₁.2)).trans (by norm_num)
  have hSqrt : Real.sqrt (p' + 2) ≤ Real.sqrt (p₀ + 2) * p ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by linarith)]
    apply Real.sqrt_le_sqrt
    dsimp only [p']
    have ha := mul_le_mul_of_nonneg_left (show 2 ≤ p₀ + 2 by linarith)
      (show 0 ≤ p by linarith)
    have hb := mul_le_mul_of_nonneg_left hp (show 0 ≤ p₀ + 2 by linarith)
    have hle : max p p₀ ≤ p * (p₀ + 2) - 2 :=
      max_le (by linarith) (by linarith)
    linarith only [hle]
  let D' := C * I.T ^ (-(3 * lambda1Of ϰ / 2)) * (Real.sqrt (p₀ + 2) * p ^ (1 / 2 : ℝ))
  have hD' : D ≤ D' := by
    dsimp only [D, D']
    gcongr
    exact cross_loss_le hT hTle hϰ hϰ₂
  calc
    _ ≤ ∑' j, A * ENNReal.ofReal D * bandWeight α j :=
      cross_tsum_moments hW (one_le_two.trans hp) hBand
    _ ≤ A * ENNReal.ofReal D * B := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right hw _
    _ ≤ ENNReal.ofReal (D' * (A * B).toReal) := by
      have hD'₀ : 0 ≤ D' := hD.trans hD'
      rw [show ENNReal.ofReal (D' * (A * B).toReal) =
        ENNReal.ofReal D' * (A * B) by
          rw [ENNReal.ofReal_mul hD'₀, ENNReal.ofReal_toReal (ENNReal.mul_ne_top hA hB)] ]
      rw [show A * ENNReal.ofReal D * B = ENNReal.ofReal D * (A * B) by ac_rfl]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hD') _
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      dsimp only [D', R, rawScale]
      push_cast
      have hx : 0 ≤ I.T ^ (-(3 * lambda1Of ϰ / 2)) * p ^ (1 / 2 : ℝ) := by positivity
      have he : C * I.T ^ (-(3 * lambda1Of ϰ / 2)) *
          (Real.sqrt (p₀ + 2) * p ^ (1 / 2 : ℝ)) * (A * B).toReal =
          (C * Real.sqrt (p₀ + 2) * (A * B).toReal) *
            (I.T ^ (-(3 * lambda1Of ϰ / 2)) * p ^ (1 / 2 : ℝ)) := by ring
      rw [he, mul_assoc (1 + _)]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hx

private theorem cutoffMean_aestronglyMeasurable (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ : 0 < kappaOf ϰ)
    (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2) (m : ℕ) (β : ℝ) :
    AEStronglyMeasurable (fun z : Z => z.1 ^ β • cutoffQuadraticForcingMean I Q k m z.1 z.2)
      ((volume.restrict (Ioc 0 I.T)).prod volume) := by
  let e := Prod.map (Subtype.val : Ioc (0 : ℝ) I.T → ℝ) (id : Torus2 → Torus2)
  have he : MeasurableEmbedding e := (MeasurableEmbedding.subtype_coe
    (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) I.T))).prodMap
    (MeasurableEmbedding.id : MeasurableEmbedding (id : Torus2 → Torus2))
  have hG := stronglyMeasurable_weightedCutoffQuadraticForcingMean I hχ hT₀ hκ hκ₁ hI Q k m β
  have heG := he.stronglyMeasurable_extend hG (stronglyMeasurable_const (b := (0 : Y)))
  refine heG.aestronglyMeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
    with z hz
  exact he.injective.extend_apply _ _ (⟨z.1, hz⟩, z.2)

/-- Internal. The weighted trace-zero mean gains two derivatives up to the
time-weight loss in each Duhamel band. -/
theorem cutoffQuadraticWeightedMean_duhamel_bound (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hQ : IsYEquivariant S Q)
    (hTrace : ∑ a, Q (stdOrthonormalBasis ℝ Y a) (stdOrthonormalBasis ℝ Y a) = 0) :
    UniformBound S χ (fun I ϰ C =>
      ∀ (k : Fin 2) (m j : ℕ), lowDyadicScale I.T ≤ (2 : ℝ) ^ j →
        let K := (2 : ℝ) ^ j
        let κ := kappaOf ϰ
        nlBlockNorm (yAct S) I.B (yKernel I.q I.p) χ I.T 0 0 K
          (cutoffQuadraticForcingMean I Q k m) < ⊤ ∧
        ∀ (t : ℝ), t ∈ Ioc 0 I.T → ∀ x : Torus2,
            ‖dyadicDuhamel (yKernel I.q I.p) χ K
              (cutoffQuadraticForcingMean I Q k m) t x‖ₑ ≤
              ENNReal.ofReal (C * (I.T ^ (-deltaLossOf ϰ)) ^ 4 *
              I.T ^ (-(1 - 2 * κ) / 2) * K ^ (-(2 - 4 * κ)))) := by
  unfold UniformBound
  filter_upwards [cutoffQuadraticWeightedMean_bound S hχ Q hQ hTrace,
    Section7Draft.weighted_covariant_schauder_one S] with C₀ hMean hSch
  filter_upwards [hMean, hSch, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with ϰ hMean hSch hϰ hϰ₂
  obtain ⟨T₀, hT₀, C, hC, hMean⟩ := hMean
  let κ := kappaOf ϰ
  have hκ : 0 < κ := pow_pos (show 0 < ϰ from hϰ) _
  have hκ₂ : κ < 1 / 2 := by
    have hp : 0 < ϰ := hϰ
    have hs : ϰ < 1 / 2 := hϰ₂
    have h₁ : ϰ ≤ 1 := by linarith
    exact ((pow_le_pow_of_le_one hp.le h₁ (by decide : 1 ≤ (64 : ℕ))).trans_eq
      (pow_one _)).trans_lt hs
  obtain ⟨D, hSch⟩ := hSch 0 (-4 * κ) 0 (by linarith) (by linarith)
    (by norm_num) le_rfl χ hχ
  let R := (max D 0 + 1) * C / κ
  have hR : 0 < R := by
    dsimp only [R]
    have := le_max_right D (0 : ℝ)
    positivity
  refine ⟨T₀, hT₀, R, hR, ?_⟩
  intro Ω _ I hI k m j hj K _
  let F := cutoffQuadraticForcingMean I Q k m
  let Γ := I.T ^ (-deltaLossOf ϰ)
  let A := C * Γ ^ 3 * I.T ^ (-(1 - 2 * κ) / 2)
  have hT := hI.2.2.1.1
  have hT₁ := hI.2.2.1.2.trans hT₀.2
  have hΓ : 0 < Γ := Real.rpow_pos_of_pos hT _
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hK : 0 < K := pow_pos (by norm_num) _
  let μ := (volume.restrict (Ioc (0 : ℝ) I.T)).prod (volume : Measure Torus2)
  have hMass : ∀ᵐ z ∂μ, z.1 ∈ Ioc 0 I.T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hForce :
      eLpNorm (fun z : Z => z.1 ^ (-(-4 * κ) / 2) • F z.1 z.2) ⊤ μ ≤
        ENNReal.ofReal (A / κ) := by
    have hm := cutoffMean_aestronglyMeasurable I hχ hT₀.2 hκ
      (hκ₂.trans (by norm_num)) hI Q k m (-(-4 * κ) / 2)
    rw [eLpNorm_exponent_top hm]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    filter_upwards [hMass] with z hz
    have hs := (hMean I hI k).1 m z.1 hz z.2
    change ‖z.1 ^ κ • F z.1 z.2‖ ≤ A * |Real.log z.1| at hs
    have hlog : |Real.log z.1| ≤ z.1 ^ (-κ) / κ := by
      rw [abs_of_neg (Real.log_neg hz.1 (hz.2.trans_lt (hT₁.trans_lt (by norm_num))))]
      exact neg_le.mp (by simpa only [neg_div] using Real.neg_rpow_div_le_log hz.1.le hκ)
    rw [← ofReal_norm, show -(-4 * κ) / 2 = κ + κ by ring,
      Real.rpow_add hz.1, mul_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hz.1.le _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ z.1 ^ κ * (A * |Real.log z.1|) :=
        mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hz.1.le _)
      _ ≤ z.1 ^ κ * (A * (z.1 ^ (-κ) / κ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hA) (Real.rpow_nonneg hz.1.le _)
      _ = _ := by
        rw [show z.1 ^ κ * (A * (z.1 ^ (-κ) / κ)) =
              A / κ * (z.1 ^ κ * z.1 ^ (-κ)) by ring,
          ← Real.rpow_add hz.1, add_neg_cancel, Real.rpow_zero, mul_one]
  have hLow : 0 ≤ lowDyadicScale I.T := by
    obtain ⟨j₀, hj₀⟩ := exists_lowDyadicScale_eq_two_pow hT hT₁
    rw [hj₀]
    positivity
  have hPow : lowDyadicScale I.T ^ (0 - (-4 * κ)) ≤ K ^ (0 - (-4 * κ)) :=
    Real.rpow_le_rpow hLow hj (by linarith)
  have hBlock := ((hSch (φ := F) hT hT₁ hI.2.2.2.2.1.1 hI.2.2.2.2.2.2.2.2 hj).1
    I.q hI.2.2.2.2.2.2.1).1 (by linarith : 0 < 2 + -4 * κ)
  change ENNReal.ofReal (K ^ (-(0 : ℝ))) *
    nlBlockNorm (yAct S) I.B (yKernel I.q I.p) χ I.T 0 0 K F ≤ _ at hBlock
  simp only [neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
    zero_sub, neg_mul, neg_neg] at hBlock hPow
  rw [max_eq_left hPow] at hBlock
  have hγ := hI.2.2.2.2.2.1
  have hD : ENNReal.ofReal D ≤ ENNReal.ofReal (max D 0 + 1) :=
    ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  have hBd : nlBlockNorm (yAct S) I.B (yKernel I.q I.p) χ I.T 0 0 K F ≤
      ENNReal.ofReal (max D 0 + 1) * ENNReal.ofReal Γ *
        ENNReal.ofReal (K ^ (4 * κ)) * ENNReal.ofReal (A / κ) :=
    hBlock.trans (by
      simpa only [neg_mul, neg_neg] using
        mul_le_mul' (mul_le_mul_left (mul_le_mul' hD hγ) (ENNReal.ofReal (K ^ (4 * κ)))) hForce)
  refine ⟨hBd.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top)
    ENNReal.ofReal_lt_top), ?_⟩
  intro t ht x
  have hWord := weightedWordSup_dyadicDuhamel_le_scaled_nlBlockNorm
    S I.B (yKernel I.q I.p) χ (T := I.T) (α := 0) (η := 0) hK F [] (by decide)
  have hPoint : ‖dyadicDuhamel (yKernel I.q I.p) χ K F t x‖ₑ ≤
      weightedWordSup (yAct S) I.B I.T 0 (dyadicDuhamel (yKernel I.q I.p) χ K F) [] := by
    simpa only [neg_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
      spaceTimeDerivativeWord, weightedWordSup] using
      (le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le x le_rfl)) :
        _ ≤ weightedWordSup (yAct S) I.B I.T 0 (dyadicDuhamel (yKernel I.q I.p) χ K F) [])
  calc
    _ ≤ ENNReal.ofReal (K ^ (-(2 : ℝ))) *
        (ENNReal.ofReal (max D 0 + 1) * ENNReal.ofReal Γ *
          ENNReal.ofReal (K ^ (4 * κ)) * ENNReal.ofReal (A / κ)) := by
      refine hPoint.trans (hWord.trans ?_)
      norm_num [parabolicOrder]
      exact mul_le_mul_right hBd _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show K ^ (-(2 : ℝ)) * ((max D 0 + 1) * Γ * K ^ (4 * κ) * (A / κ)) =
        (K ^ (-(2 : ℝ)) * K ^ (4 * κ)) * ((max D 0 + 1) * Γ * (A / κ)) by ring,
        ← Real.rpow_add hK]
      dsimp only [A, R, Γ]
      rw [show -(2 : ℝ) + 4 * κ = -(2 - 4 * κ) by ring]
      ring

/-- Internal. At each admissible Duhamel band the deterministic mean is
uniformly Cauchy on the positive terminal slab. -/
theorem cutoffQuadraticWeightedMean_duhamel_cauchy (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hQ : IsYEquivariant S Q)
    (hTrace : ∑ a, Q (stdOrthonormalBasis ℝ Y a) (stdOrthonormalBasis ℝ Y a) = 0) :
    UniformBound S χ (fun I _ϰ _ =>
      ∀ (k : Fin 2) (j : ℕ), lowDyadicScale I.T ≤ (2 : ℝ) ^ j →
        let D (m : ℕ) := dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ j)
          (cutoffQuadraticForcingMean I Q k m)
        Tendsto (fun mm : ℕ × ℕ => ⨆ t ∈ Ioc 0 I.T, ⨆ x : Torus2,
          ‖D mm.1 t x - D mm.2 t x‖ₑ) atTop (𝓝 0)) := by
  unfold UniformBound
  filter_upwards [cutoffQuadraticWeightedMean_bound S hχ Q hQ hTrace,
    cutoffQuadraticWeightedMean_duhamel_bound S hχ Q hQ hTrace,
    Section7Draft.weighted_covariant_schauder_two S] with C₀ hMean hBound hSch
  filter_upwards [hMean, hBound, hSch, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with ϰ hMean hBound hSch hϰ hϰ₂
  obtain ⟨T₁, hT₁, C, hC, hMean⟩ := hMean
  obtain ⟨T₂, hT₂, _, _, hBound⟩ := hBound
  let κ := kappaOf ϰ
  have hϰ : 0 < ϰ := hϰ
  have hϰ₂ : ϰ < 1 / 2 := hϰ₂
  have hκ : 0 < κ := pow_pos hϰ _
  have hκ₂ : κ < 1 / 2 := ((pow_le_pow_of_le_one hϰ.le (by linarith)
    (by decide : 1 ≤ (64 : ℕ))).trans_eq (pow_one _)).trans_lt hϰ₂
  obtain ⟨A, hSch⟩ := hSch 0 (-κ) (-2 * κ) 0 (by linarith) (by linarith)
    (by linarith) (by linarith) (by norm_num) le_rfl 1 le_rfl χ hχ
  let T₀ := min T₁ T₂
  refine ⟨T₀, ⟨lt_min hT₁.1 hT₂.1, (min_le_left _ _).trans hT₁.2⟩, C, hC, ?_⟩
  intro Ω _ I hI k j hj D
  have hI₁ := cross_admissible_mono I hI (min_le_left T₁ T₂)
  have hI₂ := cross_admissible_mono I hI (min_le_right T₁ T₂)
  have hT := hI.2.2.1.1
  have hT' := hI₁.2.2.1.2.trans hT₁.2
  let K := (2 : ℝ) ^ j
  have hK : 0 < K := pow_pos (by norm_num) _
  let F := cutoffQuadraticForcingMean I Q k
  let W (m : ℕ) (t : ℝ) (x : Torus2) := t ^ κ • F m t x
  let G (t : ℝ) (x : Torus2) := t ^ κ •
    ∫ u in (Prod.fst ⁻¹' Ioo (0 : ℝ) t : Set Z), cutoffQuadraticRawTrace I Q k (t, x) u
  let μ := (volume : Measure ℝ).restrict (Ioc 0 I.T)
  let μ' := (volume : Measure ℝ).restrict (Icc 0 I.T)
  let ν : Measure Torus2 := volume
  have hμ : μ = μ' := restrict_Ioc_eq_restrict_Icc
  let q := 2 / κ
  have hq : 1 ≤ q := (le_div_iff₀ hκ).2 (by linarith)
  let M (w : ℝ → Torus2 → Y) := eLpNorm (fun t => eLpNorm (w t) ⊤ ν) (ENNReal.ofReal q) μ'
  have hW (m : ℕ) : AEStronglyMeasurable (Function.uncurry (W m)) (μ'.prod ν) := by
    rw [← hμ]
    exact cutoffMean_aestronglyMeasurable I hχ hT₁.2 hκ (by linarith) hI₁ Q k m κ
  have hG : AEStronglyMeasurable (Function.uncurry G) (μ'.prod ν) := by
    rw [← hμ]
    exact (hMean I hI₁ k).2.1
  have hConv : Tendsto (fun m => M (W m - G)) atTop (𝓝 0) := by
    simpa only [M, ← hμ, Pi.sub_apply] using (hMean I hI₁ k).2.2 q hq
  have hPair : Tendsto (fun mm : ℕ × ℕ => M (W mm.1 - W mm.2)) atTop (𝓝 0) := by
    have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := tendsto_atTop.2 fun a =>
      (eventually_ge_atTop (a, a)).mono fun _ h => h.1
    have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := tendsto_atTop.2 fun a =>
      (eventually_ge_atTop (a, a)).mono fun _ h => h.2
    have hc := (hConv.comp hfst).add (hConv.comp hsnd)
    rw [add_zero] at hc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
      (.of_forall fun _ => zero_le) (.of_forall fun mm => ?_)
    have he : W mm.1 - W mm.2 = (W mm.1 - G) + -(W mm.2 - G) := by abel
    rw [he]
    have hh := cutoffVariance_mixedNorm_add_le (T := I.T)
      (f := W mm.1 - G) (g := -(W mm.2 - G)) hq ((hW mm.1).sub hG) ((hW mm.2).sub hG).neg
    simpa only [M, Function.comp_apply, Pi.neg_apply, eLpNorm_neg] using hh
  have hF (m : ℕ) : Integrable (Function.uncurry (F m)) (μ.prod ν) := by
    let L := C * (I.T ^ (-deltaLossOf ϰ)) ^ 3 * I.T ^ (-(1 - 2 * κ) / 2)
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have ha : Integrable (fun t : ℝ => (L / κ) * t ^ (-2 * κ)) μ := by
      exact ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := I.T)
        (by linarith : -1 < -2 * κ)).1).const_mul _
    have hb : Integrable (fun z : Z => (L / κ) * z.1 ^ (-2 * κ)) (μ.prod ν) :=
      ha.mul_prod (integrable_const (1 : ℝ)) |>.congr (ae_of_all _ fun _ => mul_one _)
    refine hb.mono' ?_ ?_
    · change AEStronglyMeasurable (fun z : Z => F m z.1 z.2) _
      simpa only [Real.rpow_zero, one_smul] using
        cutoffMean_aestronglyMeasurable I hχ hT₁.2 hκ (by linarith) hI₁ Q k m 0
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
        with z hz
      have hM := (hMean I hI₁ k).1 m z.1 hz z.2
      change ‖z.1 ^ κ • F m z.1 z.2‖ ≤ L * |Real.log z.1| at hM
      have hlog : |Real.log z.1| ≤ z.1 ^ (-κ) / κ := by
        rw [abs_of_neg (Real.log_neg hz.1 (hz.2.trans_lt (hT'.trans_lt (by norm_num))))]
        exact neg_le.mp (by simpa only [neg_div] using Real.neg_rpow_div_le_log hz.1.le hκ)
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hz.1.le _)] at hM
      have hM' : ‖F m z.1 z.2‖ ≤ L * |Real.log z.1| / z.1 ^ κ :=
        (le_div_iff₀ (Real.rpow_pos_of_pos hz.1 κ)).2 ((mul_comm _ _).le.trans hM)
      have he : L * (z.1 ^ (-κ) / κ) / z.1 ^ κ = L / κ * z.1 ^ (-2 * κ) := by
        rw [div_eq_mul_inv (L * _), ← Real.rpow_neg hz.1.le,
          show L * (z.1 ^ (-κ) / κ) * z.1 ^ (-κ) =
            L / κ * (z.1 ^ (-κ) * z.1 ^ (-κ)) by ring,
          ← Real.rpow_add hz.1, show -κ + -κ = -2 * κ by ring]
      rw [← he]
      exact hM'.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hL)
        (Real.rpow_nonneg hz.1.le _))
  let Λ := lossFactor S C₀ ϰ I.T I.B
  let B := ENNReal.ofReal (K ^ (-(2 : ℝ))) *
    (ENNReal.ofReal A * Λ *
      ENNReal.ofReal (max (K ^ (0 - -2 * κ)) (lowDyadicScale I.T ^ (0 - -2 * κ))) *
      ENNReal.ofReal (K ^ (-(-κ) + (2 : ℝ))) * (2 * ν univ))
  have hB : B ≠ ⊤ := by
    have hΛ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hI.2.2.2.2.2.1
    dsimp only [B, Λ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΛ)
        ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)))
  have hDom : ∀ᶠ mm : ℕ × ℕ in atTop,
      (⨆ t ∈ Ioc 0 I.T, ⨆ x : Torus2, ‖D mm.1 t x - D mm.2 t x‖ₑ) ≤
        B * M (W mm.1 - W mm.2) := by
    filter_upwards [hPair.eventually (Iio_mem_nhds (by simp : (0 : ℝ≥0∞) < ⊤))] with mm hFin
    let f := F mm.1 - F mm.2
    have hM : M (W mm.1 - W mm.2) < ⊤ := hFin
    have hTime := timeRegLrENorm_le_cutoffVariance_mixedNorm (f := W mm.1 - W mm.2)
      (hT'.trans (by norm_num)) hq (show -κ / 2 < 0 by linarith)
      (by dsimp only [q]; rw [one_div_div, neg_div, neg_neg]) (1 : ℝ≥0∞)
      ((hW mm.1).sub (hW mm.2)) hM
    have hSch' := ((hSch (φ := f) hT hT' hI.2.2.2.2.1.1 hI.2.2.2.2.2.2.2.2 hj).1
      I.q hI.2.2.2.2.2.2.1).1 (by linarith : 0 < 2 + -κ + -2 * κ)
      ((hF mm.1).sub (hF mm.2))
    have he : (fun t x => t ^ (-(-2 * κ) / 2) • f t x) = W mm.1 - W mm.2 := by
      funext t x
      simp only [f, W, Pi.sub_apply, smul_sub, show -(-2 * κ) / 2 = κ by ring]
    simp only [he, neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
      ENNReal.toReal_one, div_one] at hSch' hTime
    have hWord := weightedWordSup_dyadicDuhamel_le_scaled_nlBlockNorm
      S I.B (yKernel I.q I.p) χ (T := I.T) (α := 0) (η := 0) hK f [] (by decide)
    refine iSup_le fun t => iSup_le fun ht => iSup_le fun x => ?_
    have hRow (m : ℕ) := integrableOn_of_nlBlockNorm_ne_top (hBound I hI₂ k m j hj).1.ne t ht x
    have he' : dyadicDuhamel (yKernel I.q I.p) χ K f t x = D mm.1 t x - D mm.2 t x := by
      simpa only [f, D, dyadicDuhamel, Pi.sub_apply, map_sub] using
        (integral_sub (hRow mm.1) (hRow mm.2))
    rw [← he']
    have hPoint : ‖dyadicDuhamel (yKernel I.q I.p) χ K f t x‖ₑ ≤
        weightedWordSup (yAct S) I.B I.T 0 (dyadicDuhamel (yKernel I.q I.p) χ K f) [] := by
      simpa [weightedWordSup, spaceTimeDerivativeWord] using
        (le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le x le_rfl)) :
          _ ≤ weightedWordSup (yAct S) I.B I.T 0 (dyadicDuhamel (yKernel I.q I.p) χ K f) [])
    refine hPoint.trans (hWord.trans ?_)
    simp only [show parabolicOrder ([] : List (Option (Fin 2))) = 0 from rfl,
      Nat.cast_zero, add_zero]
    refine (mul_le_mul_right (hSch'.trans (mul_le_mul_right hTime _)) _).trans_eq ?_
    simp only [B, M, K, Λ, μ', ν, inv_one, ENNReal.rpow_one]
    ac_rfl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using ENNReal.Tendsto.const_mul hPair (Or.inr hB))
    (.of_forall fun _ => zero_le) hDom

private theorem cutoffMean_derivative_word_bound (I : Inputs S χ Ω) (ϰ : ℝ)
    (U : ℕ → ℝ → Torus2 → Y) (l : Fin 2) (j : ℕ) (hj : lowDyadicScale I.T ≤ (2 : ℝ) ^ j)
    {t : ℝ} (ht : t ∈ Ioc 0 I.T) (x : Torus2) :
    ‖covD (yAct S) (I.B t) l (U j t) x‖ₑ ≤
      ENNReal.ofReal (((2 : ℝ) ^ j) ^ (1 + kappaOf ϰ)) *
        modSolNorm (yAct S) I.B ϰ I.T (-kappaOf ϰ) U := by
  let L := (2 : ℝ) ^ j
  have hL : 0 < L := pow_pos (by norm_num) _
  let w : List (Option (Fin 2)) := [some l]
  have hPoint : ‖covD (yAct S) (I.B t) l (U j t) x‖ₑ ≤
      weightedWordSup (yAct S) I.B I.T 0 (U j) w := by
    simpa only [weightedWordSup, neg_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
      w, spaceTimeDerivativeWord] using
      (le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le x le_rfl)) :
        _ ≤ weightedWordSup (yAct S) I.B I.T 0 (U j) w)
  have hw : parabolicOrder w = 1 := rfl
  have hScaled := weightedWordSup_le_scaled_solBlockNorm (yAct S) I.B
    (T := I.T) (α := -kappaOf ϰ) (η := 0) hL (U j) w (hw.le.trans (by decide))
  have hSol : solBlockNorm (yAct S) I.B I.T (-kappaOf ϰ) 0 L (U j) ≤
      modSolNorm (yAct S) I.B ϰ I.T (-kappaOf ϰ) U :=
    (le_self_add (a := solBlockNorm (yAct S) I.B I.T (-kappaOf ϰ) 0 L (U j))).trans
      (le_iSup_of_le j (le_iSup_of_le hj le_rfl))
  refine hPoint.trans (hScaled.trans ?_)
  simp only [neg_neg, hw, Nat.cast_one, add_comm (kappaOf ϰ) 1]
  exact mul_le_mul_right hSol _

/-- Internal. A resonant (12) summand has the deterministic Duhamel decay
and costs one derivative of the surviving linear band. -/
theorem cutoffContraction12_band_pointwise_bound (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hQ : IsYEquivariant S Q)
    (hTrace : ∑ a, Q (stdOrthonormalBasis ℝ Y a) (stdOrthonormalBasis ℝ Y a) = 0) :
    UniformBound S χ (fun I ϰ C =>
      ∀ (k l : Fin 2) (m : ℕ) (j : Resonance I.T (thetaOf ϰ)) (ω : _),
        ∀ (t : ℝ), t ∈ Ioc 0 I.T → ∀ x : Torus2,
          let κ := kappaOf ϰ
          let K := (2 : ℝ) ^ j.val.1
          let L := (2 : ℝ) ^ j.val.2
          let U := (I.D ϰ ω m).ansatz.linear
          ‖dyadicDuhamel (yKernel I.q I.p) χ K (cutoffQuadraticForcingMean I Q k m) t x
            ⊗ₜ[ℝ] covD (yAct S) (I.B t) l (U j.val.2 t) x‖ₑ ≤
            ENNReal.ofReal (C * (I.T ^ (-deltaLossOf ϰ)) ^ 4 *
              I.T ^ (-(1 - 2 * κ) / 2) * K ^ (-(2 - 4 * κ)) * L ^ (1 + κ)) *
                modSolNorm (yAct S) I.B ϰ I.T (-κ) U) := by
  unfold UniformBound
  filter_upwards [cutoffQuadraticWeightedMean_duhamel_bound S hχ Q hQ hTrace] with C₀ hBound
  filter_upwards [hBound] with ϰ hBound
  obtain ⟨T₀, hT₀, C, hC, hBound⟩ := hBound
  refine ⟨T₀, hT₀, C, hC, ?_⟩
  intro Ω _ I hI k l m j ω t ht x κ K L U
  rw [TensorProduct.enorm_tmul]
  refine (mul_le_mul' ((hBound I hI k m j.val.1 j.property.1).2 t ht x)
    (cutoffMean_derivative_word_bound I ϰ U l j.val.2 j.property.2.1 ht x)).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by
    have hT := hI.2.2.1.1
    positivity)]

/-- Internal. The actual first–second contraction has a.e. measurable time norm
at each cutoff. -/
theorem cutoffContraction12_timeNorm_aemeasurable (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hQ : IsYEquivariant S Q)
    (hTrace : ∑ a, Q (stdOrthonormalBasis ℝ Y a) (stdOrthonormalBasis ℝ Y a) = 0) :
    UniformBound S χ (fun I ϰ _ =>
      ∀ (k l : Fin 2) (m : ℕ), AEMeasurable
        (fun ω => timeNorm I ϰ (-thetaOf ϰ) (contraction12 I ϰ Q k l ω m)) I.P) := by
  classical
  unfold UniformBound
  filter_upwards [cutoffContraction12_eq_meanTriple S hχ,
    cutoffQuadraticWeightedMean_duhamel_bound S hχ Q hQ hTrace,
    cutoffContraction12_band_pointwise_bound S hχ Q hQ hTrace,
    cutoffLinearModSolNorm_control S hχ] with C₀ hEq hDuh hBand hLin
  have hSmall : ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), ϰ ∈ Ioo 0 (1 / 2) :=
    Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [hEq, hDuh, hBand, hLin, hSmall, eventually_small_contraction_parameters]
    with ϰ hEq hDuh hBand hLin hsmall hpar
  obtain ⟨T₁, hT₁, _, _, hEq⟩ := hEq
  obtain ⟨T₂, hT₂, C, hC, hDuh⟩ := hDuh
  obtain ⟨T₃, hT₃, A, _, hBand⟩ := hBand
  obtain ⟨T₄, hT₄, _, _, hLin⟩ := hLin
  let T₀ := min (min T₁ T₂) (min T₃ T₄)
  have h₁ : T₀ ≤ T₁ := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : T₀ ≤ T₂ := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : T₀ ≤ T₃ := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : T₀ ≤ T₄ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨T₀, ⟨lt_min (lt_min hT₁.1 hT₂.1) (lt_min hT₃.1 hT₄.1), h₂.trans hT₂.2⟩,
    C, hC, ?_⟩
  intro Ω _ I hI k l m
  let : IsProbabilityMeasure I.P := hI.1
  let : MeasurableSpace Y₂ := borel Y₂
  let : BorelSpace Y₂ := ⟨rfl⟩
  let : SecondCountableTopology Y₂ :=
    (Module.finBasis ℝ Y₂).equivFunL.toHomeomorph.secondCountableTopology
  let J := Resonance I.T (thetaOf ϰ)
  let K := resonances I.T (thetaOf ϰ) m
  let D (j : J) := dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ j.val.1)
    (cutoffQuadraticForcingMean I Q k m)
  let F (j : J) (ω : Ω) (v : Z) := D j v.1 v.2 ⊗ₜ[ℝ]
    covD (yAct S) (I.B v.1) l ((I.D ϰ ω m).ansatz.linear j.val.2 v.1) v.2
  have hV (j : J) : ∃ X : Z × Ω → Y₂, StronglyMeasurable X ∧
      ∀ᵐ ω ∂I.P, ∀ v : Z, v.1 ∈ Ioc 0 I.T → X (v, ω) = F j ω v := by
    let U := {v : Z // v ∈ Ioc 0 I.T ×ˢ (univ : Set Torus2)}
    have hU : MeasurableSet (Ioc 0 I.T ×ˢ (univ : Set Torus2)) :=
      measurableSet_Ioc.prod MeasurableSet.univ
    have hFin := (hDuh I (cross_admissible_mono I hI h₂) k m j.val.1 j.property.1).1.ne
    have hSol := hFin
    rw [nlBlockNorm_eq_of_integrableOn _ _ _ _ _ (integrableOn_of_nlBlockNorm_ne_top hFin)] at hSol
    have hCont : Continuous fun z : U => D j z.val.1 z.val.2 :=
      continuousOn_iff_continuous_domRestrict.1
        ((isParabolicC10On_of_solBlockNorm_ne_top hSol) [] (by decide)).1
    obtain ⟨W, hW, _, hWe⟩ :=
      exists_joint_cutoffLinearWord I hχ hT₂.2 hpar.1 hpar.2.1
        (cross_admissible_mono I hI h₂) m j.val.2 [some l]
    let i (z : U) : Icc (0 : ℝ) I.T × Torus2 :=
      (⟨z.val.1, z.property.1.1.le, z.property.1.2⟩, z.val.2)
    have hi : Measurable i :=
      ((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
        (measurable_snd.comp measurable_subtype_coe)
    let e : U × Ω → Z × Ω := Prod.map Subtype.val id
    have he : MeasurableEmbedding e := (MeasurableEmbedding.subtype_coe hU).prodMap
      (MeasurableEmbedding.id : MeasurableEmbedding (id : Ω → Ω))
    let G (p : U × Ω) := D j p.1.val.1 p.1.val.2 ⊗ₜ[ℝ] W (p.2, i p.1)
    have hG : StronglyMeasurable G := TensorProduct.continuous_tmul.comp_stronglyMeasurable
      ((hCont.stronglyMeasurable.comp_measurable measurable_fst).prodMk
        (hW.comp_measurable (measurable_snd.prodMk (hi.comp measurable_fst))))
    refine ⟨Function.extend e G (fun _ => 0),
      he.stronglyMeasurable_extend hG (stronglyMeasurable_const (b := (0 : Y₂))), ?_⟩
    filter_upwards [hWe] with ω hω v hv
    let z : U := ⟨v, hv, mem_univ _⟩
    change Function.extend e G (fun _ => 0) (e (z, ω)) = _
    rw [he.injective.extend_apply]
    change _ ⊗ₜ[ℝ] W (ω, i z) = F j ω v
    rw [hω (i z)]
    rfl
  choose X hX hXe using hV
  let Z' (p : Z × Ω) := ∑ j ∈ K, X j p
  have hZm : StronglyMeasurable Z' := K.stronglyMeasurable_fun_sum fun j _ => hX j
  have hZE : ∀ᵐ ω ∂I.P, ∀ v : Z, v.1 ∈ Ioc 0 I.T →
      Z' (v, ω) = contraction12 I ϰ Q k l ω m v.1 v.2 := by
    filter_upwards [ae_all_iff.2 hXe] with ω hw v hv
    rw [hEq I (cross_admissible_mono I hI h₁) Q k l m ω v.1 hv v.2,
      cutoffDerivativeMeanTriple_eq_cutoffSum I hχ hI.2.2.2.1 hpar.2.2]
    exact Finset.sum_congr rfl fun j _ => hw j v hv
  let R (ω : Ω) := modSolNorm (yAct S) I.B ϰ I.T (-kappaOf ϰ) (I.D ϰ ω m).ansatz.linear
  let B (ω : Ω) := ⨆ m, modSolNorm (yAct S) I.B ϰ I.T (-kappaOf ϰ) (I.D ϰ ω m).ansatz.linear
  have hB := (hLin I (cross_admissible_mono I hI h₄)).1
  have hBfin : ∀ᵐ ω ∂I.P, B ω < ⊤ := by
    refine ae_lt_top' hB.1 ?_
    have hLp := eLpNorm_le_eLpNorm_of_exponent_le (μ := I.P) (f := B)
      (by norm_num : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 : ℝ))
    rw [eLpNorm_one_eq_lintegral_enorm hB.1.aestronglyMeasurable] at hLp
    simp only [enorm_eq_self] at hLp
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hLp.trans (hB.2 2 le_rfl))
  have hT := hI.2.2.1.1
  have hT' : I.T ≤ 1 := hI.2.2.1.2.trans (h₂.trans (hT₂.2.trans (by norm_num)))
  have hInt (x : Torus2) : ∀ᵐ ω ∂I.P,
      IntervalIntegrable (fun t => Z' ((t, x), ω)) volume 0 I.T := by
    filter_upwards [hBfin, ae_all_iff.2 hXe] with ω hω hw
    have hR : R ω < ⊤ := (le_iSup (fun m => modSolNorm (yAct S) I.B ϰ I.T
      (-kappaOf ϰ) (I.D ϰ ω m).ansatz.linear) m).trans_lt hω
    have he : (fun t => Z' ((t, x), ω)) = ∑ j ∈ K, (fun t => X j ((t, x), ω)) := by
      funext t
      rw [Finset.sum_apply]
    rw [he]
    apply IntervalIntegrable.sum
    intro j _
    let Cj := ENNReal.ofReal (A * (I.T ^ (-deltaLossOf ϰ)) ^ 4 *
      I.T ^ (-(1 - 2 * kappaOf ϰ) / 2) * ((2 : ℝ) ^ j.val.1) ^ (-(2 - 4 * kappaOf ϰ)) *
      ((2 : ℝ) ^ j.val.2) ^ (1 + kappaOf ϰ)) * R ω
    have hCj : Cj < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hR
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    apply Integrable.of_bound
      ((hX j).comp_measurable ((measurable_id.prodMk measurable_const).prodMk
        measurable_const)).aestronglyMeasurable Cj.toReal
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    change ‖X j ((t, x), ω)‖ ≤ Cj.toReal
    rw [hw j (t, x) ht]
    have hb : ‖F j ω (t, x)‖ₑ ≤ Cj :=
      hBand I (cross_admissible_mono I hI h₃) k l m j ω t ht x
    rw [← toReal_enorm]
    exact (ENNReal.toReal_le_toReal enorm_ne_top hCj.ne).2 hb
  have hneg : -thetaOf ϰ < 0 := neg_lt_zero.mpr (pow_pos hsmall.1 _)
  have hr : 1 ≤ rOf ϰ := one_le_rOf hsmall.1 (hsmall.2.le.trans (by norm_num))
  have hm := aestronglyMeasurable_timeRegLrENorm_of_joint hT hT'
    (by linarith [hpar.2.2]) hneg (ENNReal.one_le_ofReal.2 hr)
    ENNReal.ofReal_ne_top hZm.measurable hInt
  exact hm.aemeasurable.congr (hZE.mono fun _ he =>
    timeRegLrENorm_congr_of_neg _ hneg (fun t ht => funext fun x => he (t, x) ht))

end YangMillsGlobal.Proofs.CutoffEnhancement
