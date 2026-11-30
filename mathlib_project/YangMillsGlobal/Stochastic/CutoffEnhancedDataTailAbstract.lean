/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffEnhancementDefs
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Internal (#106; moments, tails, and Cauchy limits for finite families of components). -/

public section
open Filter MeasureTheory
open scoped ENNReal Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Internal (#106; moments of the cutoff supremum of a group of the same degree). -/
theorem moment_cutoffSup_finset_sum (s : Finset ι) (X : ι → Ω → ℕ → ℝ≥0∞) (d : ℕ)
    (M : ι → ℝ) (hM : ∀ i ∈ s, 0 ≤ M i)
    (hX : ∀ i ∈ s, ∀ m, AEMeasurable (fun ω => X i ω m) P)
    (hMom : ∀ i ∈ s, Moment P (fun ω => ⨆ m, X i ω m) d (M i)) :
    Moment P (fun ω => ⨆ m, ∑ i ∈ s, X i ω m) d (∑ i ∈ s, M i) := by
  let U (ω : Ω) := ⨆ m, ∑ i ∈ s, X i ω m
  have hU : AEMeasurable U P :=
    .iSup fun m => s.aemeasurable_fun_sum fun i hi => hX i hi m
  refine ⟨hU, fun p hp => ?_⟩
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith)
  calc
    eLpNorm U (ENNReal.ofReal p) P ≤
        eLpNorm (∑ i ∈ s, fun ω => ⨆ m, X i ω m) (ENNReal.ofReal p) P := by
      apply eLpNorm_mono_enorm hU.aestronglyMeasurable
      intro ω
      simp only [enorm_eq_self, Finset.sum_apply]
      exact iSup_le fun m => Finset.sum_le_sum fun i _ => le_iSup (fun m => X i ω m) m
    _ ≤ ∑ i ∈ s, eLpNorm (fun ω => ⨆ m, X i ω m) (ENNReal.ofReal p) P :=
      eLpNorm_sum_le hp1
    _ ≤ ∑ i ∈ s, ENNReal.ofReal (M i * p ^ ((d : ℝ) / 2)) :=
      Finset.sum_le_sum fun i hi => (hMom i hi).2 p hp
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg, Finset.sum_mul]
      exact fun i hi => mul_nonneg (hM i hi) (Real.rpow_nonneg (by linarith) _)

private theorem eLpNorm_root_le [IsProbabilityMeasure P] {U : Ω → ℝ≥0∞}
    {d : ℕ} {C T ϰ p : ℝ} (hd : 0 < d) (hC : 0 ≤ C) (hT : 0 < T) (hp : 2 ≤ p)
    (hU : Moment P U d (rawScale T ϰ C d)) :
    eLpNorm (fun ω => U ω ^ (d : ℝ)⁻¹) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (C ^ (d : ℝ)⁻¹ * T ^ (-lambda1Of ϰ / 2) * p ^ (1 / 2 : ℝ)) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by positivity
  have hq : 0 < (d : ℝ)⁻¹ := inv_pos.mpr hd0
  -- The probability-measure comparison lets us use the moment at p instead of p / d.
  have hExp : ENNReal.ofReal p * ENNReal.ofReal (d : ℝ)⁻¹ ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul (show 0 ≤ p by linarith)]
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_of_le_one_right (by linarith) (inv_le_one_of_one_le₀ hd1)
  have hr := eLpNorm_enorm_rpow (p := ENNReal.ofReal p) U hU.1.aestronglyMeasurable hq
  simp only [enorm_eq_self] at hr
  rw [hr]
  calc
    _ ≤ (eLpNorm U (ENNReal.ofReal p) P) ^ (d : ℝ)⁻¹ :=
      ENNReal.rpow_le_rpow (eLpNorm_le_eLpNorm_of_exponent_le hExp) hq.le
    _ ≤ (ENNReal.ofReal (rawScale T ϰ C d * p ^ ((d : ℝ) / 2))) ^ (d : ℝ)⁻¹ :=
      ENNReal.rpow_le_rpow (hU.2 p hp) hq.le
    _ = _ := by
      have hp0 : 0 ≤ p := by linarith
      have htExp : -((d : ℝ) * lambda1Of ϰ / 2) * (d : ℝ)⁻¹ = -lambda1Of ϰ / 2 := by
        field_simp
      have hpExp : ((d : ℝ) / 2) * (d : ℝ)⁻¹ = 1 / 2 := by field_simp
      rw [ENNReal.ofReal_rpow_of_nonneg (by unfold rawScale; positivity) hq.le]
      unfold rawScale
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hp0 _),
        Real.mul_rpow hC (Real.rpow_nonneg hT.le _), ← Real.rpow_mul hT.le,
        ← Real.rpow_mul hp0, htExp, hpExp]

private theorem gaussian_tail_of_moment (K : ℝ) (hK : 0 < K) :
    ∃ c > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] {a : ℝ}, 0 < a → ∀ {U : Ω → ℝ≥0∞},
      (∀ p : ℝ, 2 ≤ p → eLpNorm U (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (K * a * p ^ (1 / 2 : ℝ))) →
      ∀ R ≥ (1 : ℝ), P {ω | ENNReal.ofReal (a * R) ≤ U ω} ≤
        ENNReal.ofReal (c⁻¹ * Real.exp (-c * R ^ 2)) := by
  let b := Real.exp 1 * K
  have hb : 0 < b := mul_pos (Real.exp_pos _) hK
  let c := min (Real.exp (-2)) (b ^ 2)⁻¹
  have hc : 0 < c := lt_min (Real.exp_pos _) (by positivity)
  refine ⟨c, hc, fun {Ω} [_] P [_] {a} ha {U} hU R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  let u := (R / b) ^ 2
  have htail : P {ω | ENNReal.ofReal (a * R) ≤ U ω} ≤ ENNReal.ofReal (Real.exp (2 - u)) := by
    -- The prefactor covers thresholds for which the integer moment would be below two.
    by_cases hu : 2 ≤ u
    · let k := ⌊u⌋₊
      have hk : 2 ≤ k := Nat.le_floor (by simpa using hu)
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hk0 : (0 : ℝ) ≤ k := by positivity
      have hku : (k : ℝ) ≤ u := Nat.floor_le (by linarith)
      have huk : u < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hroot : (k : ℝ) ^ (1 / 2 : ℝ) ≤ R / b := calc
        _ ≤ u ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hk0 hku (by norm_num)
        _ = _ := by
          change ((R / b) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = _
          rw [show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num]
          exact Real.pow_rpow_inv_natCast (div_nonneg hR0.le hb.le) (by decide)
      have hnorm :
          eLpNorm U (k : ℝ≥0∞) P ≤ ENNReal.ofReal (K * a * (k : ℝ) ^ (1 / 2 : ℝ)) := by
        simpa using hU (k : ℝ) hk2
      have hratio : (a * R)⁻¹ * (K * a * (k : ℝ) ^ (1 / 2 : ℝ)) ≤ Real.exp (-1) := calc
        _ ≤ (a * R)⁻¹ * (K * a * (R / b)) := by gcongr
        _ = _ := by
          rw [Real.exp_neg]
          dsimp [b]
          field_simp
      have hmarkov := meas_ge_le_mul_pow_eLpNorm_enorm P (p := (k : ℝ≥0∞))
        (f := U) (ε := ENNReal.ofReal (a * R))
        (by positivity) (by simp) (by positivity) (by simp)
      calc
        _ ≤ (ENNReal.ofReal (a * R))⁻¹ ^ k * eLpNorm U (k : ℝ≥0∞) P ^ k := by
          simpa only [enorm_eq_self, ENNReal.toReal_natCast, ENNReal.rpow_natCast]
            using hmarkov
        _ ≤ ((ENNReal.ofReal (a * R))⁻¹ *
            ENNReal.ofReal (K * a * (k : ℝ) ^ (1 / 2 : ℝ))) ^ k := by
          rw [mul_pow]
          gcongr
        _ ≤ ENNReal.ofReal (Real.exp (-1)) ^ k := by
          rw [← ENNReal.ofReal_inv_of_pos (mul_pos ha hR0),
            ← ENNReal.ofReal_mul (by positivity)]
          gcongr
        _ ≤ ENNReal.ofReal (Real.exp (2 - u)) := by
          rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
    · calc
        _ ≤ 1 := prob_le_one
        _ ≤ _ := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith))
  have hcu : c * R ^ 2 ≤ u := calc
    _ ≤ (b ^ 2)⁻¹ * R ^ 2 := mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    _ = _ := by
      dsimp only [u]
      rw [div_pow, div_eq_mul_inv, mul_comm]
  have hcinv : Real.exp 2 ≤ c⁻¹ := by
    rw [show (2 : ℝ) = -(-2) by norm_num, Real.exp_neg]
    exact inv_anti₀ hc (min_le_left _ _)
  refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [sub_eq_add_neg, Real.exp_add]
  exact mul_le_mul hcinv (Real.exp_le_exp.mpr (by simpa only [neg_mul] using neg_le_neg hcu))
    (Real.exp_pos _).le (by positivity)

/-- Internal (#106; a finite sum of roots preserves the almost sure two-cutoff limit). -/
theorem ae_tendsto_sum_roots (s : Finset ι) (d : ι → ℕ) (hd : ∀ i ∈ s, 0 < d i)
    (D : ι → Ω → ℕ × ℕ → ℝ≥0∞)
    (hD : ∀ i ∈ s, ∀ᵐ ω ∂P, Tendsto (D i ω) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun mm => ∑ i ∈ s, D i ω mm ^ (d i : ℝ)⁻¹)
      atTop (𝓝 0) := by
  classical
  have hAll : ∀ᵐ ω ∂P, ∀ i ∈ s, Tendsto (D i ω) atTop (𝓝 0) :=
    (ae_ball_iff (S := (s : Set ι)) s.finite_toSet.countable).2 hD
  filter_upwards [hAll] with ω hω
  have hroot (i : ι) (hi : i ∈ s) :
      Tendsto (fun mm => D i ω mm ^ (d i : ℝ)⁻¹) atTop (𝓝 0) := by
    have hd0 : 0 < (d i : ℝ) := by exact_mod_cast hd i hi
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (inv_pos.mpr hd0)] using
      (ENNReal.continuous_rpow_const (y := (d i : ℝ)⁻¹)).continuousAt.tendsto.comp (hω i hi)
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum s hroot

/-- Internal (#106; uniform Gaussian tail and almost sure Cauchy limit for a sum of roots). -/
theorem cutoffSup_sum_roots_tail_and_cauchy (s : Finset ι) (d : ι → ℕ) (C : ι → ℝ)
    (hd : ∀ i ∈ s, 0 < d i) (hC : ∀ i ∈ s, 0 ≤ C i) :
    ∃ c > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] {T : ℝ}, 0 < T →
      ∀ (ϰ : ℝ) (X : ι → Ω → ℕ → ℝ≥0∞) (D : ι → Ω → ℕ × ℕ → ℝ≥0∞),
      (∀ i ∈ s, ∀ m, AEMeasurable (fun ω => X i ω m) P) →
      (∀ i ∈ s, Moment P (fun ω => ⨆ m, X i ω m) (d i) (rawScale T ϰ (C i) (d i))) →
      (∀ i ∈ s, ∀ᵐ ω ∂P, Tendsto (D i ω) atTop (𝓝 0)) →
      let U := fun ω => ⨆ m, ∑ i ∈ s, X i ω m ^ (d i : ℝ)⁻¹
      AEMeasurable U P ∧ (∀ R ≥ (1 : ℝ),
        P {ω | ENNReal.ofReal (T ^ (-lambda1Of ϰ / 2) * R) ≤ U ω} ≤
          ENNReal.ofReal (c⁻¹ * Real.exp (-c * R ^ 2))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun mm => ∑ i ∈ s, D i ω mm ^ (d i : ℝ)⁻¹) atTop (𝓝 0)) := by
  let K := 1 + ∑ i ∈ s, C i ^ (d i : ℝ)⁻¹
  have hK₀ : 0 ≤ ∑ i ∈ s, C i ^ (d i : ℝ)⁻¹ :=
    Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hC i hi) _
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right hK₀)
  obtain ⟨c, hc, htail⟩ := gaussian_tail_of_moment K hK
  refine ⟨c, hc, fun {Ω} [_] P [_] {T} hT ϰ X D hX hMom hD => ?_⟩
  let a := T ^ (-lambda1Of ϰ / 2)
  let U (ω : Ω) := ⨆ m, ∑ i ∈ s, X i ω m ^ (d i : ℝ)⁻¹
  let F (i : ι) (ω : Ω) := (⨆ m, X i ω m) ^ (d i : ℝ)⁻¹
  have hU : AEMeasurable U P :=
    .iSup fun m => s.aemeasurable_fun_sum fun i hi => (hX i hi m).pow_const _
  refine ⟨hU, htail P (a := a) (Real.rpow_pos_of_pos hT _) (U := U) ?_,
    ae_tendsto_sum_roots s d hd D hD⟩
  intro p hp
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith)
  calc
    eLpNorm U (ENNReal.ofReal p) P ≤ eLpNorm (∑ i ∈ s, F i) (ENNReal.ofReal p) P := by
      apply eLpNorm_mono_enorm hU.aestronglyMeasurable
      intro ω
      simp only [enorm_eq_self, Finset.sum_apply]
      refine iSup_le fun m => Finset.sum_le_sum fun i hi => ?_
      exact ENNReal.rpow_le_rpow (le_iSup (fun m => X i ω m) m) (by positivity)
    _ ≤ ∑ i ∈ s, eLpNorm (F i) (ENNReal.ofReal p) P :=
      eLpNorm_sum_le hp1
    _ ≤ ∑ i ∈ s, ENNReal.ofReal (C i ^ (d i : ℝ)⁻¹ * a * p ^ (1 / 2 : ℝ)) :=
      Finset.sum_le_sum fun i hi => eLpNorm_root_le (hd i hi) (hC i hi) hT hp (hMom i hi)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg, ← Finset.sum_mul, ← Finset.sum_mul]
      · apply ENNReal.ofReal_le_ofReal
        gcongr
        exact le_add_of_nonneg_left zero_le_one
      · exact fun i hi => by positivity [hC i hi]

/-- Internal (#106; summable cutoff majorants imply the almost sure two-cutoff limit). -/
theorem ae_tendsto_of_summable_cutoff_majorant (B : ℕ → Ω → ℝ≥0∞)
    (hB : ∀ n, AEMeasurable (B n) P) (hSum : (∑' n, ∫⁻ ω, B n ω ∂P) < ⊤)
    (D : Ω → ℕ × ℕ → ℝ≥0∞)
    (hD : ∀ᵐ ω ∂P, ∀ m n, D ω (m, n) ≤ B (min m n) ω) :
    ∀ᵐ ω ∂P, Tendsto (D ω) atTop (𝓝 0) := by
  have hInt : (∫⁻ ω, ∑' n, B n ω ∂P) ≠ ⊤ := by
    rw [lintegral_tsum hB]
    exact hSum.ne
  have hMin : Tendsto (fun mm : ℕ × ℕ => min mm.1 mm.2) atTop atTop := by
    refine tendsto_atTop.2 fun n => (eventually_ge_atTop (n, n)).mono fun mm hmm => ?_
    exact le_min hmm.1 hmm.2
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hB) hInt, hD] with ω hω hDω
  exact tendsto_nhds_bot_mono' ((ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne).comp hMin)
    (fun mm => hDω mm.1 mm.2)

end YangMillsGlobal.Proofs.CutoffEnhancement
end
