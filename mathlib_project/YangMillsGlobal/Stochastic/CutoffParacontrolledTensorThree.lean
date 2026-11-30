/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffParacontrolledTensorTwo

import YangMillsGlobal.Stochastic.CutoffLinearMultiplier
import YangMillsGlobal.Stochastic.CutoffParaMeanDefect
import YangMillsGlobal.Stochastic.DerivativeDuhamelWickTime
import YangMillsGlobal.Stochastic.WickBandSum
import YangMillsGlobal.Stochastic.WickTimeHolder
import YangMillsGlobal.LocalTheory.SolutionNorms

/-! # Resonant summation for the paracontrolled tensor -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal TensorProduct Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

private theorem paraTensor_eLpNorm_lintegral_rpow
    {A E : Type*} [MeasurableSpace A] [ENorm E] [TopologicalSpace E]
    {μ : Measure A} {f : A → E}
    (hf : AEStronglyMeasurable f μ) {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ⊤) :
    eLpNorm f p μ ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp hf, ← ENNReal.rpow_mul, one_div,
    inv_mul_cancel₀ (ENNReal.toReal_pos hp₀ hp).ne', ENNReal.rpow_one]

private theorem paraTensor_mixed_spatial_moment_le
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [SFinite P] {U : Torus2 × Ω → E} (hU : StronglyMeasurable U)
    {p r B : ℝ≥0∞} (hr₀ : r ≠ 0) (hrp : r ≤ p) (hp : p ≠ ⊤)
    (hNorm : ∀ x, eLpNorm (fun ω => U (x, ω)) p P ≤ B) :
    eLpNorm (fun ω => eLpNorm (fun x => U (x, ω)) r volume) p P ≤
      B * (volume (univ : Set Torus2)) ^ (1 / r.toReal) := by
  have hRight (ω : Ω) : StronglyMeasurable (fun x => U (x, ω)) :=
    hU.comp_measurable (measurable_id.prodMk measurable_const)
  have hLeft (x : Torus2) : StronglyMeasurable (fun ω => U (x, ω)) :=
    hU.comp_measurable (measurable_const.prodMk measurable_id)
  let ν : Measure Torus2 := volume
  let v := ν univ
  have hM := hU.measurable.comp measurable_swap
  have hp₀ : p ≠ 0 := ((bot_lt_iff_ne_bot.2 hr₀).trans_le hrp).ne'
  have hr : r ≠ ⊤ := ne_top_of_le_ne_top hp hrp
  have hq := ENNReal.toReal_pos hp₀ hp
  have hδ : 0 ≤ 1 / r.toReal - 1 / p.toReal :=
    sub_nonneg.2 (one_div_le_one_div_of_le (ENNReal.toReal_pos hr₀ hr)
      (ENNReal.toReal_mono hp hrp))
  let L (ω : Ω) := eLpNorm (fun x => U (x, ω)) r ν
  have hL : Measurable L := by
    have he : L = fun ω => (∫⁻ x, ‖U (x, ω)‖ₑ ^ r.toReal ∂ν) ^ (1 / r.toReal) := by
      funext ω
      exact eLpNorm_eq_lintegral_rpow_enorm_toReal hr₀ hr
        (hRight ω).aestronglyMeasurable
    rw [he]
    exact ((hM.enorm.pow_const _).lintegral_prod_right').pow_const _
  let H (ω : Ω) := eLpNorm (fun x => U (x, ω)) p ν
  have hH : Measurable H := by
    have he : H = fun ω => (∫⁻ x, ‖U (x, ω)‖ₑ ^ p.toReal ∂ν) ^ (1 / p.toReal) := by
      funext ω
      exact eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp
        (hRight ω).aestronglyMeasurable
    rw [he]
    exact ((hM.enorm.pow_const _).lintegral_prod_right').pow_const _
  have hHb : eLpNorm H p P ≤ B * v ^ (1 / p.toReal) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp hH.aestronglyMeasurable]
    simp only [enorm_eq_self]
    have hInt : (∫⁻ ω, H ω ^ p.toReal ∂P) ≤ B ^ p.toReal * v := by
      calc
        _ = ∫⁻ ω, ∫⁻ x, ‖U (x, ω)‖ₑ ^ p.toReal ∂ν ∂P :=
          lintegral_congr fun ω =>
            paraTensor_eLpNorm_lintegral_rpow (hRight ω).aestronglyMeasurable hp₀ hp
        _ = ∫⁻ x, ∫⁻ ω, ‖U (x, ω)‖ₑ ^ p.toReal ∂P ∂ν :=
          lintegral_lintegral_swap (hM.enorm.pow_const _).aemeasurable
        _ ≤ ∫⁻ _x : Torus2, B ^ p.toReal ∂ν := lintegral_mono fun x => by
          rw [← paraTensor_eLpNorm_lintegral_rpow (hLeft x).aestronglyMeasurable hp₀ hp]
          exact ENNReal.rpow_le_rpow (hNorm x) hq.le
        _ = _ := lintegral_const _
    refine (ENNReal.rpow_le_rpow hInt (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      show p.toReal * (1 / p.toReal) = 1 by field_simp, ENNReal.rpow_one]
  let A := v ^ (1 / r.toReal - 1 / p.toReal)
  have hPoint (ω : Ω) : L ω ≤ A * H ω := by
    rw [mul_comm]
    exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hrp
      (hRight ω).aestronglyMeasurable
  calc
    _ ≤ eLpNorm (fun ω => A * H ω) p P := by
      exact eLpNorm_mono_enorm hL.aestronglyMeasurable (by simpa only [enorm_eq_self] using hPoint)
    _ = A * eLpNorm H p P := eLpNorm_const_mul_ennreal hH.aestronglyMeasurable
    _ ≤ A * (B * v ^ (1 / p.toReal)) := mul_le_mul_right hHb _
    _ = _ := by
      rw [mul_comm A, mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) hδ,
        show 1 / p.toReal + (1 / r.toReal - 1 / p.toReal) = 1 / r.toReal by ring]

private theorem paraTensor_timeReg_moment_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {P : Measure Ω} [IsProbabilityMeasure P] {T γ β p : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hγ : 0 < γ) (hγ₁ : γ < 1) (hp : 1 ≤ p)
    (hgap : p⁻¹ < β - γ) {r : ℝ≥0∞} (hr : 1 ≤ r) (hrp : r ≤ ENNReal.ofReal p)
    {Q : ℝ → Torus2 → Ω → F}
    (hQ : StronglyMeasurable (fun z : (ℝ × Torus2) × Ω => Q z.1.1 z.1.2 z.2))
    (hInt : ∀ x : Torus2, ∀ᵐ ω ∂P, IntervalIntegrable (fun t => Q t x ω) volume 0 T)
    {B : ℝ≥0∞}
    (hInc : ∀ x s t, 0 ≤ s → s ≤ t → t ≤ T →
      eLpNorm (fun ω => ∫ u in s..t, Q u x ω) (ENNReal.ofReal p) P ≤
        B * ENNReal.ofReal ((t - s) ^ β)) :
    let N (ω : Ω) := timeRegLrENorm T (γ - 1) r (fun t x => Q t x ω)
    AEStronglyMeasurable N P ∧ eLpNorm N (ENNReal.ofReal p) P ≤
      12 * (B * (volume (univ : Set Torus2)) ^ (1 / r.toReal)) *
        (1 - ((2 : ℝ≥0∞)⁻¹) ^ (β - γ - p⁻¹))⁻¹ := by
  intro N
  refine eLpNorm_timeRegLrENorm_le_of_interval_moments hT hT₁ hγ hγ₁ hp hgap hr
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hrp) hQ.measurable hInt ?_
  intro s t hs hst ht
  let U (z : Torus2 × Ω) := ∫ u in s..t, Q u z.1 z.2
  let μ := volume.restrict (Ioc s t)
  have hU₀ : StronglyMeasurable (fun z : (Torus2 × Ω) × ℝ => Q z.2 z.1.1 z.1.2) :=
    hQ.comp_measurable
      ((measurable_snd.prodMk (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst))
  have hU : StronglyMeasurable U := by
    simp only [U, intervalIntegral.integral_of_le hst]
    exact hU₀.integral_prod_right' (ν := μ)
  refine (paraTensor_mixed_spatial_moment_le hU (ne_of_gt (zero_lt_one.trans_le hr))
    hrp ENNReal.ofReal_ne_top (fun x => hInc x s t hs hst ht)).trans_eq ?_
  ac_rfl

private theorem paraTensor_interval_interpolation {θ d M N L : ℝ} (hθ : 0 ≤ θ)
    (hθ₁ : θ ≤ 1 / 2) (hd : 0 ≤ d) (hM : 0 < M) (hN : 0 < N) (hL : 0 < L) :
    let R := 2 * min (16 * ((M ^ 2)⁻¹ + (N ^ 2)⁻¹)) (16 * (L ^ 2)⁻¹)
    Real.sqrt (d * min d R) ≤ 8 * (d ^ (1 - 3 * θ / 4) * L ^ (-3 * θ / 2)) := by
  intro R
  let W := max (min M N) L
  have hW : 0 < W := hL.trans_le (le_max_right _ _)
  have hS : Real.sqrt R ≤ 8 * W⁻¹ := by
    refine (Real.sqrt_le_sqrt (derivativeDuhamelWick_two_lagWidths_le hM hN hL)).trans_eq ?_
    change Real.sqrt (64 * (W ^ 2)⁻¹) = _
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 64), Real.sqrt_inv, Real.sqrt_sq hW.le]
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
  have hN₀ : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
  have hB : min (Real.sqrt d) (Real.sqrt R) ≤ 8 * min (Real.sqrt d) W⁻¹ := by
    rcases le_total (Real.sqrt d) W⁻¹ with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (by linarith only [hN₀])
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans hS
  rw [Real.sqrt_mul hd, Real.sqrt_monotone.map_min]
  calc
    _ ≤ Real.sqrt d * (8 * min (Real.sqrt d) W⁻¹) := mul_le_mul_of_nonneg_left hB hN₀
    _ = 8 * (Real.sqrt d * min (Real.sqrt d) W⁻¹) := by ring
    _ ≤ 8 * (d ^ (1 - 3 * θ / 4) * W ^ (-3 * θ / 2)) :=
      mul_le_mul_of_nonneg_left (paraTensor_intervalWeight_le hθ hθ₁ hd hW) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hL (le_max_right _ _)
        (show -3 * θ / 2 ≤ 0 by linarith)) (Real.rpow_nonneg hd _)) (by norm_num)

private theorem paraTensor_weighted_interval_le {θ d M N L C F p : ℝ} (hθ : 0 ≤ θ)
    (hθ₁ : θ ≤ 1 / 2) (hd : 0 ≤ d) (hM : 0 < M) (hN : 0 < N) (hL : 0 < L)
    (hC : 0 ≤ C) (hF : 0 ≤ F) (hp : 0 ≤ p) :
    let R := 2 * min (16 * ((M ^ 2)⁻¹ + (N ^ 2)⁻¹)) (16 * (L ^ 2)⁻¹)
    ENNReal.ofReal (C * p * F * (L / max M N) * Real.sqrt (d * min d R)) ≤
      (ENNReal.ofReal (8 * C) * ENNReal.ofReal F *
        ENNReal.ofReal (L ^ (1 - 3 * θ / 2) / max M N)) *
        ENNReal.ofReal p * ENNReal.ofReal (d ^ (1 - 3 * θ / 4)) := by
  intro R
  have hPow : L * L ^ (-3 * θ / 2) = L ^ (1 - 3 * θ / 2) := by
    calc
      _ = L ^ (1 : ℝ) * L ^ (-3 * θ / 2) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hL]; congr 1; ring
  have hL' : 0 ≤ L ^ (1 - 3 * θ / 2) / max M N :=
    div_nonneg (Real.rpow_nonneg hL.le _) (hM.le.trans (le_max_left _ _))
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * C),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (8 * C) * F),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (8 * C) * F * (L ^ (1 - 3 * θ / 2) / max M N)),
    ← ENNReal.ofReal_mul (by
      positivity : 0 ≤ (8 * C) * F * (L ^ (1 - 3 * θ / 2) / max M N) * p)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ C * p * F * (L / max M N) * (8 * (d ^ (1 - 3 * θ / 4) * L ^ (-3 * θ / 2))) :=
      mul_le_mul_of_nonneg_left (paraTensor_interval_interpolation hθ hθ₁ hd hM hN hL)
        (by positivity)
    _ = _ := by rw [← hPow]; ring

private theorem paraTensor_tail_tendsto {ι : Type*} [Countable ι] (cap : ι → ℕ)
    {b : ι → ℝ≥0∞} (hb : ∑' w, b w ≠ ⊤) :
    Tendsto (fun mm : ℕ × ℕ => ∑' w : ι,
      if cap w + 3 ≤ min mm.1 mm.2 then 0 else 2 * b w) atTop (𝓝 0) := by
  let F (k : ℕ) (w : ι) : ℝ≥0∞ := if cap w + 3 ≤ k then 0 else 2 * b w
  let : MeasurableSpace ι := ⊤
  let : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have hdom (k : ℕ) : F k ≤ᵐ[Measure.count] fun w => 2 * b w :=
    ae_of_all _ fun w => by dsimp only [F, Pi.le_def]; split_ifs <;> simp
  have hfin : (∫⁻ w, 2 * b w ∂(Measure.count : Measure ι)) ≠ ⊤ := by
    rw [lintegral_count, ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (by simp) hb
  have hlim : ∀ᵐ w ∂(Measure.count : Measure ι), Tendsto (fun k => F k w) atTop (𝓝 0) :=
    ae_of_all _ fun w => by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (cap w + 3)] with k hk
      exact (ite_eq_left hk).symm
  have h := tendsto_lintegral_of_dominated_convergence (μ := Measure.count)
    (F := F) (f := fun _ => 0) (fun w => 2 * b w) (fun _ => measurable_of_countable _)
    hdom hfin hlim
  have hmin : Tendsto (fun mm : ℕ × ℕ => min mm.1 mm.2) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (k, k)] with mm hm
    exact le_min hm.1 hm.2
  simpa only [F, lintegral_count, tsum_zero, Function.comp_def] using h.comp hmin

private theorem paraTensor_tsum_moment {ι : Type*} [Countable ι] {P : Measure Ω} {p : ℝ}
    (hp : 1 ≤ p) {U : ι → Ω → ℝ≥0∞} (hU : ∀ i, AEMeasurable (U i) P) :
    eLpNorm (fun ω => ∑' i, U i ω) (ENNReal.ofReal p) P ≤
      ∑' i, eLpNorm (U i) (ENNReal.ofReal p) P := by
  classical
  let q := ENNReal.ofReal p
  let F (s : Finset ι) : Ω → ℝ≥0∞ := ∑ i ∈ s, U i
  let b := ∑' i, eLpNorm (U i) q P
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hq : q ≠ 0 := (ENNReal.ofReal_pos.2 hp₀).ne'
  have hq' : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hqR : q.toReal = p := ENNReal.toReal_ofReal hp₀.le
  have hM (s : Finset ι) : AEMeasurable (F s) P := Finset.aemeasurable_sum s fun i _ => hU i
  have hB (s : Finset ι) : eLpNorm (F s) q P ≤ b := by
    exact (eLpNorm_sum_le (μ := P) (s := s) (f := U) (ENNReal.one_le_ofReal.2 hp)).trans
      (sum_le_tsum (f := fun i => eLpNorm (U i) q P) s)
  have hSum (ω : Ω) : (∑' i, U i ω) ^ p = ⨆ s : Finset ι, F s ω ^ p := by
    simp only [tsum_eq_iSup_sum, ENNReal.iSup_rpow_of_pos hp₀, F, Finset.sum_apply]
  have hDir : Directed (· ≤ ·) (fun s : Finset ι => fun ω => F s ω ^ p) := by
    intro s t
    refine ⟨s ∪ t, ?_, ?_⟩
    · intro ω
      simp only [F, Finset.sum_apply]
      exact ENNReal.rpow_le_rpow
        (Finset.sum_le_sum_of_subset (Finset.subset_union_left : s ⊆ s ∪ t)) hp₀.le
    · intro ω
      simp only [F, Finset.sum_apply]
      exact ENNReal.rpow_le_rpow
        (Finset.sum_le_sum_of_subset (Finset.subset_union_right : t ⊆ s ∪ t)) hp₀.le
  have hInt (s : Finset ι) : (∫⁻ ω, F s ω ^ p ∂P) ≤ b ^ p := by
    have h := paraTensor_eLpNorm_lintegral_rpow (hM s).aestronglyMeasurable hq hq'
    rw [hqR] at h
    simp only [enorm_eq_self] at h
    rw [← h]
    exact ENNReal.rpow_le_rpow (hB s) hp₀.le
  have hPow : eLpNorm (fun ω => ∑' i, U i ω) q P ^ p ≤ b ^ p := by
    have hMeas : AEMeasurable (fun ω => ∑' i, U i ω) P := AEMeasurable.tsum hU
    have h := paraTensor_eLpNorm_lintegral_rpow hMeas.aestronglyMeasurable hq hq'
    rw [hqR] at h
    rw [h]
    simp_rw [enorm_eq_self, hSum]
    rw [lintegral_iSup_directed (fun s => (hM s).pow_const p) hDir]
    exact iSup_le hInt
  exact (ENNReal.rpow_le_rpow_iff hp₀).1 hPow

private theorem paraTensor_spatial_gap {θ r : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1 / 2)
    (hr : 1 ≤ r) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {F : Type*}
        [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
        [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
        {T : ℝ} {Q : ℝ → Torus2 → Ω → F}, 0 < T → T ≤ 1 →
        StronglyMeasurable (fun z : (ℝ × Torus2) × Ω => Q z.1.1 z.1.2 z.2) →
        (∀ x : Torus2, ∀ᵐ ω ∂P, IntervalIntegrable (fun t => Q t x ω) volume 0 T) →
        ∀ {B : ℝ≥0∞},
        (∀ p : ℝ, 1 ≤ p → ∀ x s t, 0 ≤ s → s ≤ t → t ≤ T →
          eLpNorm (fun ω => ∫ u in s..t, Q u x ω) (ENNReal.ofReal p) P ≤
            B * ENNReal.ofReal p * ENNReal.ofReal ((t - s) ^ (1 - 3 * θ / 4))) →
        let N (ω : Ω) := timeRegLrENorm T (-θ) (ENNReal.ofReal r) (fun t x => Q t x ω)
        AEMeasurable N P ∧ ∀ p : ℝ, 2 ≤ p →
          eLpNorm N (ENNReal.ofReal p) P ≤ D * B * ENNReal.ofReal p := by
  let b : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹
  have hb : b < 1 := by norm_num [b]
  let V := (volume (univ : Set Torus2)) ^ (1 / r)
  let R := (1 - b ^ (θ / 8))⁻¹
  let D := 12 * V * R * ENNReal.ofReal (1 + r + 8 / θ)
  have hR : R ≠ ⊤ := by
    exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt (ENNReal.rpow_lt_one hb (by positivity))).ne'
  have hV : V ≠ ⊤ := by
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top volume univ)
  refine ⟨D, ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hV) hR)
    ENNReal.ofReal_ne_top, ?_⟩
  intro Ω _ P _ F _ _ _ _ _ _ T Q hT hT₁ hQ hInt B hInc N
  let process (p : ℝ) (hp : 2 ≤ p) :
      AEMeasurable N P ∧ eLpNorm N (ENNReal.ofReal p) P ≤ D * B * ENNReal.ofReal p := by
    let q := p + r + 8 / θ
    let γ := 1 - θ
    let β := 1 - 3 * θ / 4
    have hpr : 1 ≤ p := by linarith
    have hqθ : 0 ≤ 8 / θ := div_nonneg (by norm_num) hθ.le
    have hq : 1 ≤ q := by dsimp [q]; linarith
    have hpq : p ≤ q := by dsimp [q]; linarith
    have hrq : r ≤ q := by dsimp [q]; linarith
    have hqinv : q⁻¹ ≤ θ / 8 := by
      refine (inv_anti₀ (div_pos (by norm_num) hθ) (show 8 / θ ≤ q from ?_)).trans_eq ?_
      · dsimp [q]; linarith
      · field_simp
    have hGap : θ / 8 ≤ β - γ - q⁻¹ := by dsimp only [β, γ]; linarith
    have hqB : q ≤ (1 + r + 8 / θ) * p := by
      dsimp only [q]
      nlinarith only [mul_nonneg (show 0 ≤ r + 8 / θ by positivity)
        (show 0 ≤ p - 1 by linarith)]
    have hγ : 0 < γ := by dsimp [γ]; linarith
    have hγ₁ : γ < 1 := by dsimp [γ]; linarith
    have hShift : γ - 1 = -θ := by dsimp [γ]; ring
    obtain ⟨hMeas, hBound⟩ := paraTensor_timeReg_moment_le hT hT₁ hγ hγ₁ hq
      (show q⁻¹ < β - γ by linarith) (ENNReal.one_le_ofReal.2 hr)
      (ENNReal.ofReal_le_ofReal hrq) hQ hInt (hInc q hq)
    rw [hShift] at hMeas hBound
    rw [ENNReal.toReal_ofReal (zero_le_one.trans hr)] at hBound
    have hInv : (1 - b ^ (β - γ - q⁻¹))⁻¹ ≤ R :=
      ENNReal.inv_le_inv.2 (tsub_le_tsub_left (ENNReal.rpow_le_rpow_of_exponent_ge hb.le hGap) _)
    have hQb : ENNReal.ofReal q ≤ ENNReal.ofReal (1 + r + 8 / θ) * ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + r + 8 / θ)]
      exact ENNReal.ofReal_le_ofReal hqB
    refine ⟨hMeas.aemeasurable, ?_⟩
    calc
      _ ≤ eLpNorm N (ENNReal.ofReal q) P :=
        eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpq)
      _ ≤ 12 * (B * ENNReal.ofReal q * V) * (1 - b ^ (β - γ - q⁻¹))⁻¹ := hBound
      _ ≤ 12 * (B * (ENNReal.ofReal (1 + r + 8 / θ) * ENNReal.ofReal p) * V) * R := by
        gcongr
      _ = _ := by dsimp only [D]; ac_rfl
  exact ⟨(process 2 le_rfl).1, fun p hp => (process p hp).2⟩

section Bands

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y
local notation "ParaIndex[" T ", " θ "]" => ParacontrolledResonantPairs T θ × ℕ

private noncomputable def paraTensor_cap {T θ : ℝ} (w : ParaIndex[T, θ]) : ℕ :=
  max w.2 w.1.1.2

private noncomputable def paraTensor_capSet (T θ : ℝ) (m : ℕ) : Finset (ParaIndex[T, θ]) :=
  paracontrolledResonantFinset T θ (m + 1) ×ˢ
    (Finset.range (m + 2)).filter (fun k => lowDyadicScale T ≤ (2 : ℝ) ^ k)

private noncomputable def paraTensor_indexBand (I : Inputs S χ Ω) (ϰ : ℝ) (i l : Fin 2)
    (m : ℕ) (w : ParaIndex[I.T, thetaOf ϰ]) (ω : Ω) : ℝ → Torus2 → Y₂ :=
  cutoffParaTensorBand I ϰ i l m w.1.1.1 w.2 w.1.1.2 ω

private theorem paraTensor_geometric_mass (T θ : ℝ) (b : ℝ≥0∞) :
    (∑' w : ParaIndex[T, θ], b ^ (w.1.1.1 + w.2 + w.1.1.2)) ≤ (∑' k : ℕ, b ^ k) ^ 3 := by
  let e : ParaIndex[T, θ] ↪ ℕ × ℕ × ℕ :=
    ⟨fun w => (w.1.1.1, w.2, w.1.1.2), fun w w' h => by
      apply Prod.ext
      · apply Subtype.ext
        exact Prod.ext (congrArg (fun z : ℕ × ℕ × ℕ => z.1) h)
          (congrArg (fun z : ℕ × ℕ × ℕ => z.2.2) h)
      · exact congrArg (fun z : ℕ × ℕ × ℕ => z.2.1) h⟩
  let g (w : ℕ × ℕ × ℕ) := b ^ w.1 * (b ^ w.2.1 * b ^ w.2.2)
  have hsum : (∑' w, g w) = (∑' k : ℕ, b ^ k) ^ 3 := by
    rw [tsum_prod' (f := g)]
    have hPair : (∑' k : ℕ × ℕ, b ^ k.1 * b ^ k.2) =
        (∑' k : ℕ, b ^ k) * (∑' k : ℕ, b ^ k) := by
      rw [tsum_prod' (f := fun k : ℕ × ℕ => b ^ k.1 * b ^ k.2)]
      simp_rw [ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_mul_right]
    simp_rw [g, ENNReal.tsum_mul_left, hPair]
    rw [ENNReal.tsum_mul_right, pow_succ, pow_two, mul_comm]
  rw [← hsum]
  simp only [pow_add, mul_assoc]
  exact tsum_comp_le_tsum_of_injective e.injective g

private theorem paraTensor_indexBand_eq_zero (I : Inputs S χ Ω) (ϰ : ℝ)
    (i l : Fin 2) {m : ℕ} (w : ParaIndex[I.T, thetaOf ϰ]) (hm : m + 2 ≤ paraTensor_cap w)
    (ω : Ω) : paraTensor_indexBand I ϰ i l m w ω = 0 :=
  cutoffParaTensorBand_eq_zero I ϰ i l hm ω

private theorem paraTensor_capSet_subset {T θ : ℝ} {m k : ℕ} (hm : m ≤ k) :
    paraTensor_capSet T θ m ⊆ paraTensor_capSet T θ k := by
  intro w hw
  simp only [paraTensor_capSet, Finset.mem_product, paracontrolledResonantFinset,
    Finset.mem_preimage, Finset.mem_range, Finset.mem_filter] at hw ⊢
  exact ⟨⟨by omega, by omega⟩, by omega, hw.2.2⟩

private theorem paraTensor_cap_of_not_mem {T θ : ℝ} (hθ : θ ≤ 1 / 2) {m k : ℕ}
    {w : ParaIndex[T, θ]} (hw : w ∈ paraTensor_capSet T θ k)
    (hw' : w ∉ paraTensor_capSet T θ m) : m + 2 ≤ paraTensor_cap w := by
  have hlow := (Finset.mem_filter.1 (Finset.mem_product.1 hw).2).2
  by_contra! h
  have hr : w.1.1.2 ≤ m + 1 := by
    have := le_max_right w.2 w.1.1.2
    dsimp [paraTensor_cap] at h
    omega
  have hj := (paracontrolled_resonant_cap hθ w.1).1 hr
  have hk : w.2 < m + 2 := (le_max_left w.2 w.1.1.2).trans_lt h
  exact hw' (by
    simp only [paraTensor_capSet, Finset.mem_product, paracontrolledResonantFinset,
      Finset.mem_preimage, Finset.mem_range, Finset.mem_filter]
    exact ⟨⟨by omega, by omega⟩, hk, hlow⟩)

private theorem paraTensor_zero_norm (I : Inputs S χ Ω) (ϰ a : ℝ) :
    timeNorm I ϰ a (0 : ℝ → Torus2 → Y₂) = 0 := by
  simpa only [timeNorm, zero_smul, enorm_zero, zero_mul] using
    timeRegLrENorm_smul I.T a (ENNReal.ofReal (rOf ϰ)) 0 (0 : ℝ → Torus2 → Y₂)

private theorem paraTensor_sub_norm (I : Inputs S χ Ω) {ϰ a : ℝ} (hr : 1 ≤ rOf ϰ)
    (f g : ℝ → Torus2 → Y₂) :
    timeNorm I ϰ a (f - g) ≤ timeNorm I ϰ a f + timeNorm I ϰ a g := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g]
  refine (timeRegLrENorm_add_le I.T a (ENNReal.one_le_ofReal.2 hr) _ _).trans_eq ?_
  simp only [timeNorm, timeRegLrENorm_smul, enorm_neg, enorm_one, one_mul]

private theorem paraTensor_pathwise_bound (I : Inputs S χ Ω) {ϰ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hρ : I.ρ ∈ mollifierClass)
    (hθ : 0 < thetaOf ϰ) (hθ₁ : thetaOf ϰ ≤ 1 / 2) (hr : 1 ≤ rOf ϰ) (i l : Fin 2)
    (ω : Ω)
    (hEq : ∀ m t, t ∈ Ioc 0 I.T → ∀ x,
      cutoffParacontrolledCentered I ϰ i l ω m t x =
        ∑ w ∈ paraTensor_capSet I.T (thetaOf ϰ) m, paraTensor_indexBand I ϰ i l m w ω t x) :
    let Z := cutoffParacontrolledCentered I ϰ i l ω
    let N := timeNorm (F := Y₂) I ϰ (-thetaOf ϰ)
    let b (w : ParaIndex[I.T, thetaOf ϰ]) := ⨆ m, N (paraTensor_indexBand I ϰ i l m w ω)
    (⨆ m, N (Z m)) ≤ ∑' w, b w ∧
    ∀ m q, N (Z m - Z q) ≤
      ∑' w, if paraTensor_cap w + 3 ≤ min m q then 0 else 2 * b w := by
  intro Z N b
  let A (m : ℕ) (w : ParaIndex[I.T, thetaOf ϰ]) := paraTensor_indexBand I ϰ i l m w ω
  let J := paraTensor_capSet I.T (thetaOf ϰ)
  have hSum {m k : ℕ} (hmk : m ≤ k) (t : ℝ) (ht : t ∈ Ioc 0 I.T) :
      Z m t = (∑ w ∈ J k, A m w) t := by
    funext x
    simp only [Finset.sum_apply, Z]
    rw [hEq m t ht x]
    apply Finset.sum_subset (paraTensor_capSet_subset hmk)
    intro w hw hw'
    have hz := paraTensor_indexBand_eq_zero I ϰ i l w (paraTensor_cap_of_not_mem hθ₁ hw hw') ω
    simp only [hz, Pi.zero_apply]
  have hN (s : Finset (ParaIndex[I.T, thetaOf ϰ]))
      (f : ParaIndex[I.T, thetaOf ϰ] → ℝ → Torus2 → Y₂) :
      N (∑ w ∈ s, f w) ≤ ∑ w ∈ s, N (f w) :=
    Finset.le_sum_of_subadditive N (paraTensor_zero_norm I _ _).le
      (timeRegLrENorm_add_le I.T _ (ENNReal.one_le_ofReal.2 hr)) s f
  have hU (m : ℕ) (w : ParaIndex[I.T, thetaOf ϰ]) : N (A m w) ≤ b w :=
    le_iSup (fun k => N (A k w)) m
  refine ⟨iSup_le fun m => ?_, ?_⟩
  · have he : N (Z m) = N (∑ w ∈ J m, A m w) :=
      timeRegLrENorm_congr_of_neg _ (neg_lt_zero.2 hθ) (hSum le_rfl)
    rw [he]
    exact (hN (J m) (A m)).trans ((Finset.sum_le_sum fun w _ => hU m w).trans (sum_le_tsum _))
  intro m q
  have hS (t : ℝ) (ht : t ∈ Ioc 0 I.T) :
      (Z m - Z q) t = (∑ w ∈ J (max m q), (A m w - A q w)) t := by
    rw [Pi.sub_apply, hSum (le_max_left m q) t ht, hSum (le_max_right m q) t ht,
      Finset.sum_sub_distrib, Pi.sub_apply]
  have he : N (Z m - Z q) = N (∑ w ∈ J (max m q), (A m w - A q w)) :=
    timeRegLrENorm_congr_of_neg _ (neg_lt_zero.2 hθ) hS
  rw [he]
  refine (hN (J (max m q)) _).trans ((Finset.sum_le_sum fun w _ => ?_).trans (sum_le_tsum _))
  by_cases h : paraTensor_cap w + 3 ≤ min m q
  · have heq : A m w = A q w :=
      cutoffParaTensorBand_eq_fine I hχ hρ ϰ i l (h.trans (min_le_left _ _))
        (h.trans (min_le_right _ _)) ω
    rw [ite_eq_left h, heq, sub_self]
    exact (paraTensor_zero_norm I _ _).le
  · rw [ite_eq_right h, two_mul]
    exact (paraTensor_sub_norm I hr _ _).trans (add_le_add (hU m w) (hU q w))

private theorem eventually_cutoffParaCentered_eq_capSum (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω) {T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → thetaOf ϰ ≤ 1 / 2 →
        I.Admissible C₀ ϰ T₀ → ∀ i l : Fin 2,
        (∀ m (w : ParaIndex[I.T, thetaOf ϰ]) t, t ∈ Ioc 0 I.T → ∀ x,
          Integrable (fun ω => cutoffParaOuter I ϰ m w.1.1.1 w.2 i ω t x ⊗ₜ[ℝ]
            cutoffParaTerminal I ϰ m w.1.1.2 l ω t x) I.P) →
        ∀ᵐ ω ∂I.P, ∀ m t, t ∈ Ioc 0 I.T → ∀ x,
          cutoffParacontrolledCentered I ϰ i l ω m t x =
            ∑ w ∈ paraTensor_capSet I.T (thetaOf ϰ) m, paraTensor_indexBand I ϰ i l m w ω t x := by
  filter_upwards [eventually_ae_cutoffParaDuhamel_split S hχ] with C₀ hC₀
  filter_upwards [hC₀] with ϰ hϰ
  intro Ω _ I T₀ hT₀ hκ hκ₁ hθ hI i l hInt
  let : IsProbabilityMeasure I.P := hI.1
  let J := paraTensor_capSet I.T (thetaOf ϰ)
  let E (m : ℕ) (w : ParaIndex[I.T, thetaOf ϰ]) (ω : Ω) (t : ℝ) (x : Torus2) :=
    cutoffParaOuter I ϰ m w.1.1.1 w.2 i ω t x ⊗ₜ[ℝ]
      cutoffParaTerminal I ϰ m w.1.1.2 l ω t x
  let C (m : ℕ) := (if i = l then
    (sigmaSq I.ρ (((2 : ℝ) ^ m)⁻¹) + cRho I.ρ (((2 : ℝ) ^ m)⁻¹)) / 4
    else 0) • noiseCovarianceTensor 𝔤 V
  have hE : ∀ᵐ ω ∂I.P, ∀ m t, t ∈ Ioc 0 I.T → ∀ x,
      (I.D ϰ ω m).paracontrolled i l t x = (∑ w ∈ J m, E m w ω t x) - C m := by
    filter_upwards [hϰ I hT₀ hκ hκ₁ hI] with ω hω
    intro m t ht x
    rw [paraCutoffTensor_eq_finset I hθ]
    change _ - C m = _ - C m
    congr 1
    dsimp only [J, paraTensor_capSet]
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro v _
    rw [hω m v.1.1 v.2.1 i t ht x, TensorProduct.sum_tmul]
    rfl
  have hM (m : ℕ) (t : ℝ) (ht : t ∈ Ioc 0 I.T) (x : Torus2) :
      paraMeanDefect I ϰ i l m t x = (∑ w ∈ J m, ∫ ω, E m w ω t x ∂I.P) - C m := by
    unfold paraMeanDefect
    rw [integral_congr_ae (hE.mono fun ω h => h m t ht x),
      integral_sub (integrable_finsetSum (J m) fun w _ => hInt m w t ht x),
      integral_const, probReal_univ, one_smul,
      integral_finsetSum (J m) fun w _ => hInt m w t ht x]
    exact integrable_const (C m)
  filter_upwards [hE] with ω hω
  intro m t ht x
  change (I.D ϰ ω m).paracontrolled i l t x - paraMeanDefect I ϰ i l m t x = _
  rw [hω m t ht x, hM m t ht x, sub_sub_sub_cancel_right]
  simp only [← Finset.sum_sub_distrib, paraTensor_indexBand, cutoffParaTensorBand, E]
  rfl

private theorem paraTensor_parameters {ϰ : ℝ} (hϰ : ϰ ∈ Ioo (0 : ℝ) (1 / 2)) :
    0 < kappaOf ϰ ∧ kappaOf ϰ ≤ thetaOf ϰ ∧ thetaOf ϰ ≤ 1 / 2 ∧
      1 ≤ rOf ϰ ∧ 3 * deltaLossOf ϰ ≤ lambda1Of ϰ := by
  have h₁ : ϰ ≤ 1 := hϰ.2.le.trans (by norm_num)
  refine ⟨pow_pos hϰ.1 _, pow_le_pow_of_le_one hϰ.1.le h₁ (by decide : 16 ≤ 64),
    (pow_le_of_le_one hϰ.1.le h₁ (by decide : (16 : ℕ) ≠ 0)).trans hϰ.2.le,
    one_le_rOf hϰ.1 h₁, ?_⟩
  have hp : ϰ ^ (254 : ℕ) ≤ (1 / 2 : ℝ) ^ (2 : ℕ) :=
    (pow_le_pow_of_le_one hϰ.1.le h₁ (by decide : 2 ≤ 254)).trans
      (pow_le_pow_left₀ hϰ.1.le hϰ.2.le 2)
  unfold deltaLossOf lambda1Of
  rw [show (256 : ℕ) = 254 + 2 by decide, pow_add, ← mul_assoc]
  exact mul_le_of_le_one_left (sq_nonneg _) (by linarith only [hp])

private theorem paraTensor_centered_norm_measurable
    (I : Inputs S χ Ω) {ϰ : ℝ} [IsProbabilityMeasure I.P]
    [MeasurableSpace Y₂] [BorelSpace Y₂] [SecondCountableTopology Y₂]
    (hT : 0 < I.T) (hT₁ : I.T ≤ 1) (hθ : 0 < thetaOf ϰ) (hθ₁ : thetaOf ϰ ≤ 1 / 2)
    (hr : 1 ≤ rOf ϰ) (i l : Fin 2)
    {Q : ℕ → ParaIndex[I.T, thetaOf ϰ] → ℝ → Torus2 → Ω → Y₂}
    (hQ : ∀ m w, StronglyMeasurable (fun z : (ℝ × Torus2) × Ω => Q m w z.1.1 z.1.2 z.2))
    (hInt : ∀ m w x, ∀ᵐ ω ∂I.P, IntervalIntegrable (fun t => Q m w t x ω) volume 0 I.T)
    (hEq : ∀ᵐ ω ∂I.P, ∀ m w t, t ∈ Ioc (0 : ℝ) I.T → ∀ x,
      Q m w t x ω = paraTensor_indexBand I ϰ i l m w ω t x)
    (hSum : ∀ᵐ ω ∂I.P, ∀ m t, t ∈ Ioc (0 : ℝ) I.T → ∀ x,
      cutoffParacontrolledCentered I ϰ i l ω m t x =
        ∑ w ∈ paraTensor_capSet I.T (thetaOf ϰ) m, paraTensor_indexBand I ϰ i l m w ω t x)
    (m : ℕ) : AEMeasurable (fun ω => timeNorm I ϰ (-thetaOf ϰ)
      (cutoffParacontrolledCentered I ϰ i l ω m)) I.P := by
  let J := paraTensor_capSet I.T (thetaOf ϰ) m
  let Z (t : ℝ) (x : Torus2) (ω : Ω) := ∑ w ∈ J, Q m w t x ω
  have hZ : StronglyMeasurable (fun z : (ℝ × Torus2) × Ω => Z z.1.1 z.1.2 z.2) := by
    have he : (fun z : (ℝ × Torus2) × Ω => Z z.1.1 z.1.2 z.2) =
        ∑ w ∈ J, fun z => Q m w z.1.1 z.1.2 z.2 := by
      funext z
      simp only [Z, Finset.sum_apply]
    rw [he]
    exact Finset.stronglyMeasurable_sum J fun w _ => hQ m w
  have hZInt (x : Torus2) : ∀ᵐ ω ∂I.P, IntervalIntegrable (fun t => Z t x ω) volume 0 I.T := by
    filter_upwards [ae_all_iff.2 fun w => hInt m w x] with ω hω
    have he : (fun t => Z t x ω) = ∑ w ∈ J, fun t => Q m w t x ω := by
      funext t
      simp only [Z, Finset.sum_apply]
    rw [he]
    exact IntervalIntegrable.sum (s := J) fun w _ => hω w
  refine (aestronglyMeasurable_timeRegLrENorm_of_joint (P := I.P) hT hT₁
    (show -1 < -thetaOf ϰ by linarith) (neg_lt_zero.2 hθ)
    (ENNReal.one_le_ofReal.2 hr) ENNReal.ofReal_ne_top hZ.measurable hZInt).aemeasurable.congr ?_
  filter_upwards [hEq, hSum] with ω hω hsum
  apply timeRegLrENorm_congr_of_neg _ (neg_lt_zero.2 hθ)
  intro t ht
  funext x
  rw [hsum m t ht x]
  exact Finset.sum_congr rfl fun w _ => hω m w t ht x

/-- Internal (#106). The centered paracontrolled tensor has uniform second-chaos moments and
an almost sure two-cutoff limit in the prescribed negative temporal norm. -/
theorem cutoffParacontrolled_centered_bounds
    (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    UniformBound.{u, _, _} S χ (fun I ϰ C =>
      ∀ i l : Fin 2,
        Moment I.P (fun ω => ⨆ m, timeNorm I ϰ (-thetaOf ϰ)
          (cutoffParacontrolledCentered I ϰ i l ω m)) 2 (rawScale I.T ϰ C 2) ∧
        ∀ᵐ ω ∂I.P, Tendsto (fun mm : ℕ × ℕ => timeNorm I ϰ (-thetaOf ϰ)
          (cutoffParacontrolledCentered I ϰ i l ω mm.1 -
            cutoffParacontrolledCentered I ϰ i l ω mm.2)) atTop (𝓝 0)) := by
  unfold UniformBound
  filter_upwards [eventually_cutoffParaBand_interval S hχ,
    eventually_cutoffParaCentered_eq_capSum S hχ] with C₀ hBand hSum
  filter_upwards [hBand, hSum, eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with ϰ hBand hSum hϰ₀ hϰ₁
  obtain ⟨hκ, hκθ, hθ₁, hr, hLoss⟩ := paraTensor_parameters ⟨hϰ₀, hϰ₁⟩
  let θ := thetaOf ϰ
  have hθ : 0 < θ := hκ.trans_le hκθ
  have hκ₁ : kappaOf ϰ < 1 := hκθ.trans_lt (hθ₁.trans_lt (by norm_num))
  obtain ⟨D, hD, hNorm⟩ := paraTensor_spatial_gap.{u, _} hθ hθ₁ hr
  obtain ⟨C₁, hC₁, hBand⟩ := hBand
  let b := ENNReal.ofReal ((2 : ℝ) ^ (-θ / 8))
  have hb : b < 1 := ENNReal.ofReal_lt_one.2
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith : -θ / 8 < 0))
  let G := (∑' k : ℕ, b ^ k) ^ 3
  have hG : G ≠ ⊤ := ENNReal.pow_ne_top (tsum_geometric_lt_top.mpr hb).ne
  let K := 5 * (D * ENNReal.ofReal (8 * C₁)) * G
  have hK : K ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top hD ENNReal.ofReal_ne_top)) hG
  let C := 1 + K.toReal
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one ENNReal.toReal_nonneg
  refine ⟨1 / 128, ⟨by norm_num, le_rfl⟩, C, hC, ?_⟩
  intro Ω _ I hI i l
  let : IsProbabilityMeasure I.P := hI.1
  let : MeasurableSpace Y₂ := borel Y₂
  let : BorelSpace Y₂ := ⟨rfl⟩
  let : SecondCountableTopology Y₂ :=
    (Module.finBasis ℝ Y₂).equivFunL.toHomeomorph.secondCountableTopology
  let : CompleteSpace Y₂ := FiniteDimensional.complete ℝ Y₂
  let ι := ParaIndex[I.T, θ]
  let N := timeNorm (F := Y₂) I ϰ (-θ)
  let A (m : ℕ) (w : ι) (ω : Ω) := paraTensor_indexBand I ϰ i l m w ω
  let U (w : ι) (m : ℕ) (ω : Ω) := N (A m w ω)
  let Wt (w : ι) := b ^ (w.1.1.1 + w.2 + w.1.1.2)
  let L := ENNReal.ofReal (I.T ^ (-3 * deltaLossOf ϰ))
  have hT := hI.2.2.1.1
  have hT₁ : I.T ≤ 1 := hI.2.2.1.2.trans (by norm_num)
  choose Q hQ hEq hInt hInterval using fun (m : ℕ) (w : ι) =>
    hBand I le_rfl hκ hκ₁ hI m w.1.1.1 w.2 w.1.1.2 w.1.2.1 i l
  have hAll : ∀ᵐ ω ∂I.P, ∀ m w t, t ∈ Ioc (0 : ℝ) I.T → ∀ x,
      Q m w t x ω = A m w ω t x := ae_all_iff.2 fun m => ae_all_iff.2 (hEq m)
  have hCommon := hSum I le_rfl hκ hκ₁ hθ₁ hI i l hInt
  have hBandNorm (m : ℕ) (w : ι) :
      AEMeasurable (U w m) I.P ∧ ∀ p : ℝ, 2 ≤ p →
        eLpNorm (U w m) (ENNReal.ofReal p) I.P ≤
          D * (ENNReal.ofReal (8 * C₁) * L * Wt w) * ENNReal.ofReal p := by
    have hW : ENNReal.ofReal ((((2 : ℝ) ^ w.1.1.2) ^ (1 - 3 * θ / 2)) /
        max ((2 : ℝ) ^ w.1.1.1) ((2 : ℝ) ^ w.2)) ≤ Wt w := by
      dsimp only [Wt, b]
      rw [← ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) _)]
      exact ENNReal.ofReal_le_ofReal (paraTensor_resonantWeight_le hθ hθ₁ w.1 w.2)
    obtain ⟨hM, hB⟩ := hNorm hT hT₁ (hQ m w)
      (fun x => (hInterval m w x le_rfl hT.le le_rfl).1)
      (B := ENNReal.ofReal (8 * C₁) * L * Wt w) (by
        intro p hp x s t hs hst ht
        refine (((hInterval m w x hs hst ht).2 hp).trans
          (paraTensor_weighted_interval_le hθ.le hθ₁ (sub_nonneg.2 hst)
            (by positivity) (by positivity) (by positivity) hC₁.le
            (Real.rpow_nonneg hT.le _) (zero_le_one.trans hp))).trans ?_
        gcongr)
    have hN : (fun ω => timeRegLrENorm I.T (-θ) (ENNReal.ofReal (rOf ϰ))
        (fun t x => Q m w t x ω)) =ᵐ[I.P] U w m := by
      filter_upwards [hEq m w] with ω hω
      apply timeRegLrENorm_congr_of_neg _ (neg_lt_zero.2 hθ)
      exact fun t ht => funext (hω t ht)
    exact ⟨hM.congr hN, fun p hp => (eLpNorm_congr_ae hN.symm).le.trans (hB p hp)⟩
  let V (w : ι) (ω : Ω) := ⨆ m, U w m ω
  let W (ω : Ω) := ∑' w, V w ω
  have hV (w : ι) : AEMeasurable (V w) I.P :=
    AEMeasurable.iSup fun m => (hBandNorm m w).1
  have hW : AEMeasurable W I.P := AEMeasurable.tsum hV
  have hWB (p : ℝ) (hp : 2 ≤ p) : eLpNorm W (ENNReal.ofReal p) I.P ≤ K * L * ENNReal.ofReal p := by
    have hV₁ (w : ι) : eLpNorm (V w) (ENNReal.ofReal p) I.P ≤
        (5 * (D * ENNReal.ofReal (8 * C₁)) * L * ENNReal.ofReal p) * Wt w := by
      refine (eLpNorm_iSup_le_of_dyadic_cutoff_plateau (ENNReal.one_le_ofReal.2 (by linarith))
        (paraTensor_cap w) (U w) (fun m => (hBandNorm m w).1) ?_ ?_
        (fun m => (hBandNorm m w).2 p hp)).2.trans_eq ?_
      · intro m hm
        exact ae_of_all _ fun ω => by
          change N (paraTensor_indexBand I ϰ i l m w ω) = 0
          rw [paraTensor_indexBand_eq_zero I ϰ i l w hm ω]
          exact paraTensor_zero_norm I _ _
      · intro m hm
        exact ae_of_all _ fun ω => congrArg N
          (cutoffParaTensorBand_eq_fine I hχ hI.2.2.2.1 ϰ i l hm le_rfl ω)
      · ac_rfl
    calc
      _ ≤ ∑' w, eLpNorm (V w) (ENNReal.ofReal p) I.P := paraTensor_tsum_moment (by linarith) hV
      _ ≤ _ := tsum_le_tsum hV₁
      _ = (5 * (D * ENNReal.ofReal (8 * C₁)) * L * ENNReal.ofReal p) * ∑' w, Wt w :=
        ENNReal.tsum_mul_left
      _ ≤ (5 * (D * ENNReal.ofReal (8 * C₁)) * L * ENNReal.ofReal p) * G :=
        mul_le_mul_right (paraTensor_geometric_mass I.T θ b) _
      _ = _ := by dsimp only [K]; ac_rfl
  have hWF : ∀ᵐ ω ∂I.P, W ω < ⊤ := by
    refine ae_lt_top' hW (ne_top_of_le_ne_top (b := K * L * ENNReal.ofReal 2)
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) ?_)
    calc
      _ = eLpNorm W 1 I.P := by
        rw [eLpNorm_one_eq_lintegral_enorm hW.aestronglyMeasurable]
        simp only [enorm_eq_self]
      _ ≤ eLpNorm W (ENNReal.ofReal 2) I.P :=
        eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.one_le_ofReal.2 (by norm_num))
      _ ≤ _ := hWB 2 le_rfl
  have hA := hCommon.mono fun ω hω =>
    paraTensor_pathwise_bound I hχ hI.2.2.2.1 hθ hθ₁ hr i l ω hω
  have hMeas := paraTensor_centered_norm_measurable I hT hT₁ hθ hθ₁ hr i l hQ
    (fun m w x => (hInterval m w x le_rfl hT.le le_rfl).1) hAll hCommon
  have hSup := AEMeasurable.iSup hMeas
  refine ⟨⟨hSup, ?_⟩, ?_⟩
  · intro p hp
    refine (eLpNorm_mono_enorm_ae hSup.aestronglyMeasurable
      (hA.mono fun ω h => by simpa only [enorm_eq_self] using h.1)).trans
      ((hWB p hp).trans ?_)
    have hKL : K ≤ ENNReal.ofReal C := by
      rw [← ENNReal.ofReal_toReal hK]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)
    have hL : L ≤ ENNReal.ofReal (I.T ^ (-lambda1Of ϰ)) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by linarith))
    refine (mul_le_mul_left (mul_le_mul' hKL hL) _).trans_eq ?_
    have hScale : rawScale I.T ϰ C 2 = C * I.T ^ (-lambda1Of ϰ) := by
      norm_num [rawScale]
    have hExp : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
    rw [hScale, hExp, Real.rpow_one,
      ← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul (by positivity)]
  · filter_upwards [hA, hWF] with ω hω hF
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (paraTensor_tail_tendsto (fun w : ι => paraTensor_cap w) (b := fun w => V w ω) hF.ne)
      (fun _ => zero_le) (fun mm => hω.2 mm.1 mm.2)

/-- Internal (#106). The renormalized paracontrolled tensors of the cutoff enhanced data are
controlled in the temporal norm with exponent `−θ` at chaos degree 2 (plan §10b). -/
theorem cutoffParacontrolled_control (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (_hχ : χ ∈ dyadicCutoffClass) :
    UniformBound S χ (fun I ϰ C =>
      ∀ i l : Fin 2, Control I.P (fun ω m => (I.D ϰ ω m).paracontrolled i l)
        (timeNorm I ϰ (-thetaOf ϰ)) 2 (rawScale I.T ϰ C 2)) :=
  cutoffParacontrolled_control_of_centered S _hχ (cutoffParacontrolled_centered_bounds S _hχ)

end Bands

end YangMillsGlobal.Proofs.CutoffEnhancement

end
