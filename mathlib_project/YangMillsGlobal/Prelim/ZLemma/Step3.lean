/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import YangMillsGlobal.Prelim.ZLemma.Defs
import YangMillsGlobal.Prelim.ZLemma.HFunction
import YangMillsGlobal.Probability.CondLExp
import YangMillsGlobal.Probability.CondLExpJensen
import YangMillsGlobal.Probability.CondLExpRpow
import YangMillsGlobal.Probability.CondLExpIter

/-! # Steps 2–3 of the Z-lemma: a single excursion above `R`

Steps 2–3 of the proof of Lemma `prelim:lem-Z-supermartingale-bound`
(`Yang-Mills_Global.tex`, L3691–3760), reformulated with the events `zAbove R Z j n`
(the process stays above `R` at the times `j, …, j + n`) instead of stopped processes, and for
an arbitrary start time `j`.

Assume `Z` is adapted to `𝒢` and satisfies the large-value bound
`E[Z_{m+1}^p | 𝒢_m] ≤ Z_m^p - Z_m^{p-α}` on `{Z_m > R}` (Step 1). Then, with `β = α / p` and
`γ = (p - r) / α`, there is `B ≥ 0` (depending only on `p, r, α`) such that
`E[1_{zAbove R Z j n} Z_{j+n}^r | 𝒢_j] ≤ min (Z_j^r) (B Z_j^p / (n+1)^γ)`.

The proof iterates two supermartingale-type inequalities along the event `zAbove R Z j n`:

* `1_{zAbove R Z j n} H_n(Z_{j+n}^p)` (with `H_n = zH β n`), via conditional Jensen for the
  concave function `H_{n+1}` and `H_{n+1}(z^p - z^{p-α}) ≤ H_n(z^p)`;
* `1_{zAbove R Z j n} Z_{j+n}^r`, via the conditional power inequality with exponent `r / p`.

The lower bound `z^r (β n)^γ ≤ H_n(z^p)` converts the first into the polynomial decay bound.

Internal CONDITIONAL helper (its hypothesis is the Step 1 large-value bound); not a
source-facing statement. -/

public section

namespace YangMillsGlobal

open MeasureTheory
open scoped ENNReal

section Aux

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Pulling a measurable indicator out of `condLExp`. -/
theorem zLemma_step3_condLExp_indicator_ae_eq {m : MeasurableSpace Ω} {P : Measure[mΩ] Ω}
    (hm : m ≤ mΩ) [SigmaFinite (P.trim hm)] {S : Set Ω} (hS : MeasurableSet[m] S)
    {Y : Ω → ℝ≥0∞} (hY : AEMeasurable Y P) :
    condLExp m P (S.indicator Y) =ᵐ[P] S.indicator (condLExp m P Y) := by
  have e1 : S.indicator Y = fun ω => S.indicator 1 ω * Y ω := by
    ext ω; by_cases h : ω ∈ S <;> simp [h]
  have e2 : S.indicator (condLExp m P Y) = fun ω => S.indicator 1 ω * condLExp m P Y ω := by
    ext ω; by_cases h : ω ∈ S <;> simp [h]
  rw [e1, e2]
  exact condLExp_mul_of_measurable_left hm (Measurable.indicator measurable_one hS) hY

/-- One step of the excursion iterations: if `X ≤ 1_S Y` with `S` an `m`-measurable set and
`E[Y | m] ≤ W` on `S`, then `E[X | m] ≤ 1_S W`. -/
theorem zLemma_step3_condLExp_le_indicator {m : MeasurableSpace Ω} {P : Measure[mΩ] Ω}
    (hm : m ≤ mΩ) [SigmaFinite (P.trim hm)] {S : Set Ω} (hS : MeasurableSet[m] S)
    {X Y W : Ω → ℝ≥0∞} (hY : AEMeasurable Y P) (hXY : X ≤ S.indicator Y)
    (hW : ∀ᵐ ω ∂P, ω ∈ S → condLExp m P Y ω ≤ W ω) :
    condLExp m P X ≤ᵐ[P] S.indicator W := by
  have h1 := condLExp_mono (mΩ := m) (P := P) (Filter.Eventually.of_forall hXY)
  have h2 := zLemma_step3_condLExp_indicator_ae_eq hm hS hY
  filter_upwards [h1, h2, hW] with ω e1 e2 e3
  refine e1.trans (e2.le.trans ?_)
  by_cases h : ω ∈ S
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    exact e3 h
  · rw [Set.indicator_of_notMem h]
    exact zero_le

end Aux

section Excursion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
  {𝒢 : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ} {R : ℝ}

theorem zLemma_step3_mem_zAbove_succ_iff {j n : ℕ} {ω : Ω} :
    ω ∈ zAbove R Z j (n + 1) ↔ ω ∈ zAbove R Z j n ∧ R < Z (j + (n + 1)) ω := by
  simp only [mem_zAbove_iff]
  constructor
  · intro h
    exact ⟨fun k hk => h k (by omega), h _ le_rfl⟩
  · rintro ⟨h1, h2⟩ k hk
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · exact h1 k (by omega)
    · obtain rfl : k = n + 1 := by omega
      exact h2

theorem zLemma_step3_zAbove_succ_subset {j n : ℕ} : zAbove R Z j (n + 1) ⊆ zAbove R Z j n :=
  fun _ h => (zLemma_step3_mem_zAbove_succ_iff.mp h).1

theorem zLemma_step3_mem_zAbove_zero_iff {j : ℕ} {ω : Ω} : ω ∈ zAbove R Z j 0 ↔ R < Z j ω := by
  rw [mem_zAbove_iff]
  constructor
  · intro h; simpa using h 0 le_rfl
  · intro h k hk
    obtain rfl : k = 0 := by omega
    simpa using h

theorem zLemma_step3_measurableSet_zAbove (hZ : ∀ m, Measurable[𝒢 m] (Z m)) (j n : ℕ) :
    MeasurableSet[𝒢 (j + n)] (zAbove R Z j n) := by
  have hset : zAbove R Z j n = zAbove R (fun i => Z (min i (j + n))) j n := by
    ext ω
    simp only [mem_zAbove_iff]
    refine forall₂_congr fun k hk => ?_
    rw [min_eq_left (by omega)]
  rw [hset]
  exact @measurableSet_zAbove _ (𝒢 (j + n)) R _
    (fun i => (hZ _).mono (𝒢.mono (min_le_right _ _)) le_rfl) j n

theorem zLemma_step3_measurable_ofReal_rpow (hZ : ∀ m, Measurable[𝒢 m] (Z m)) (k : ℕ) (q : ℝ) :
    Measurable fun ω => ENNReal.ofReal (Z k ω ^ q) :=
  (((hZ k).mono (𝒢.le k) le_rfl).pow_const q).ennreal_ofReal

/-- Iteration of `1_{zAbove R Z j n} H_n(Z_{j+n}^p)` (Step 2 of the Z-lemma). -/
private theorem zLemma_step3_zH_iter {p α β : ℝ} (hp : 0 < p) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hβα : β * p = α) (hR : 1 ≤ R) (hZ : ∀ m, Measurable[𝒢 m] (Z m))
    (hstep : ∀ m, ∀ᵐ ω ∂P, R < Z m ω →
      condLExp (𝒢 m) P (fun ω' => ENNReal.ofReal (Z (m + 1) ω' ^ p)) ω ≤
        ENNReal.ofReal (Z m ω ^ p - Z m ω ^ (p - α))) (j n : ℕ) :
    condLExp (𝒢 j) P ((zAbove R Z j n).indicator
        fun ω => zH β n (ENNReal.ofReal (Z (j + n) ω ^ p))) ≤ᵐ[P]
      (zAbove R Z j 0).indicator fun ω => ENNReal.ofReal (Z j ω ^ p) := by
  have hQ0 : ((zAbove R Z j 0).indicator
      fun ω => zH β 0 (ENNReal.ofReal (Z (j + 0) ω ^ p))) =
      (zAbove R Z j 0).indicator fun ω => ENNReal.ofReal (Z j ω ^ p) := by
    simp only [zH_zero hβ0, Nat.add_zero]
  rw [← hQ0]
  refine condLExp_le_of_condLExp_succ_le 𝒢 j
    (fun n => (zAbove R Z j n).indicator fun ω => zH β n (ENNReal.ofReal (Z (j + n) ω ^ p)))
    ?_ ?_ n
  · intro n
    exact ((zH_monotone hβ0 n).measurable.comp
      ((hZ (j + n)).pow_const p).ennreal_ofReal).indicator
        (zLemma_step3_measurableSet_zAbove hZ j n)
  · intro n
    have hm : 𝒢 (j + n) ≤ mΩ := 𝒢.le _
    have hX := zLemma_step3_measurable_ofReal_rpow hZ (j + (n + 1)) p
    have hG : AEMeasurable (fun ω => zH β (n + 1) (ENNReal.ofReal (Z (j + (n + 1)) ω ^ p))) P :=
      ((zH_monotone hβ0 _).measurable.comp hX).aemeasurable
    refine zLemma_step3_condLExp_le_indicator hm (zLemma_step3_measurableSet_zAbove hZ j n) hG ?_ ?_
    · intro ω
      by_cases h : ω ∈ zAbove R Z j (n + 1)
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (zLemma_step3_zAbove_succ_subset h)]
      · rw [Set.indicator_of_notMem h]
        exact zero_le
    · obtain ⟨a, b, hab⟩ := zH_eq_iInf_affine hβ0 hβ1 (n + 1)
      have hJ := condLExp_comp_le_of_eq_iInf_affine (P := P) hm a b hab hX.aemeasurable
      filter_upwards [hJ, hstep (j + n)] with ω h1 h2 hω
      have hz : R < Z (j + n) ω := (mem_zAbove_iff.mp hω) n le_rfl
      refine h1.trans ?_
      calc zH β (n + 1) (condLExp (𝒢 (j + n)) P
              (fun ω' => ENNReal.ofReal (Z (j + (n + 1)) ω' ^ p)) ω)
          ≤ zH β (n + 1) (ENNReal.ofReal (Z (j + n) ω ^ p - Z (j + n) ω ^ (p - β * p))) := by
            rw [hβα]; exact zH_monotone hβ0 _ (h2 hz)
        _ ≤ zH β n (ENNReal.ofReal (Z (j + n) ω ^ p)) :=
            zH_succ_ofReal_le hβ0 hβ1 hp n (hR.trans hz.le)

/-- Iteration of `1_{zAbove R Z j n} Z_{j+n}^r` (Step 3 of the Z-lemma). -/
theorem zLemma_step3_rpow_iter {p r α : ℝ} (hp : 0 < p) (hr0 : 0 < r) (hrp : r < p)
    (hR : 1 ≤ R) (hZ : ∀ m, Measurable[𝒢 m] (Z m))
    (hstep : ∀ m, ∀ᵐ ω ∂P, R < Z m ω →
      condLExp (𝒢 m) P (fun ω' => ENNReal.ofReal (Z (m + 1) ω' ^ p)) ω ≤
        ENNReal.ofReal (Z m ω ^ p - Z m ω ^ (p - α))) (j n : ℕ) :
    condLExp (𝒢 j) P ((zAbove R Z j n).indicator
        fun ω => ENNReal.ofReal (Z (j + n) ω ^ r)) ≤ᵐ[P]
      (zAbove R Z j 0).indicator fun ω => ENNReal.ofReal (Z j ω ^ r) := by
  have hθ0 : 0 < r / p := div_pos hr0 hp
  have hθ1 : r / p ≤ 1 := (div_le_one hp).mpr hrp.le
  -- `ofReal (z ^ p) ^ (r / p) = ofReal (z ^ r)` for `z ≥ 0`
  have hpow : ∀ z : ℝ, 0 ≤ z → ENNReal.ofReal (z ^ p) ^ (r / p) = ENNReal.ofReal (z ^ r) := by
    intro z hz
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hz p) hθ0.le, ← Real.rpow_mul hz,
      mul_div_cancel₀ r hp.ne']
  refine condLExp_le_of_condLExp_succ_le 𝒢 j
    (fun n => (zAbove R Z j n).indicator fun ω => ENNReal.ofReal (Z (j + n) ω ^ r))
    ?_ ?_ n
  · intro n
    exact ((hZ (j + n)).pow_const r).ennreal_ofReal.indicator
      (zLemma_step3_measurableSet_zAbove hZ j n)
  · intro n
    have hm : 𝒢 (j + n) ≤ mΩ := 𝒢.le _
    have hX := zLemma_step3_measurable_ofReal_rpow hZ (j + (n + 1)) p
    have hG : AEMeasurable
        (fun ω => ENNReal.ofReal (Z (j + (n + 1)) ω ^ p) ^ (r / p)) P :=
      (hX.pow_const _).aemeasurable
    refine zLemma_step3_condLExp_le_indicator hm (zLemma_step3_measurableSet_zAbove hZ j n) hG ?_ ?_
    · intro ω
      by_cases h : ω ∈ zAbove R Z j (n + 1)
      · obtain ⟨h1, h2⟩ := zLemma_step3_mem_zAbove_succ_iff.mp h
        rw [Set.indicator_of_mem h, Set.indicator_of_mem h1,
          hpow _ (by linarith)]
      · rw [Set.indicator_of_notMem h]
        exact zero_le
    · have hJ := condLExp_rpow_le (P := P) hm hθ0 hθ1 hX.aemeasurable
      filter_upwards [hJ, hstep (j + n)] with ω h1 h2 hω
      have hz : R < Z (j + n) ω := (mem_zAbove_iff.mp hω) n le_rfl
      have hz0 : 0 < Z (j + n) ω := by linarith
      refine h1.trans ?_
      calc condLExp (𝒢 (j + n)) P
              (fun ω' => ENNReal.ofReal (Z (j + (n + 1)) ω' ^ p)) ω ^ (r / p)
          ≤ ENNReal.ofReal (Z (j + n) ω ^ p - Z (j + n) ω ^ (p - α)) ^ (r / p) :=
            ENNReal.rpow_le_rpow (h2 hz) hθ0.le
        _ ≤ ENNReal.ofReal (Z (j + n) ω ^ p) ^ (r / p) := by
            refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hθ0.le
            have := Real.rpow_nonneg hz0.le (p - α)
            linarith
        _ = ENNReal.ofReal (Z (j + n) ω ^ r) := hpow _ hz0.le

end Excursion

/-- Deterministic final step: combine the two iterated bounds into the `min`. -/
theorem zLemma_step3_final {p r β γ B z : ℝ} (hrp : r < p)
    (hβ0 : 0 < β) (hγ : 0 < γ) (hB1 : 1 ≤ B) (hB : (2 / β) ^ γ ≤ B) (hz : 1 ≤ z) (n : ℕ)
    {x : ℝ≥0∞} (h1 : x ≤ ENNReal.ofReal (z ^ r))
    (h2 : ENNReal.ofReal ((β * n) ^ γ) * x ≤ ENNReal.ofReal (z ^ p)) :
    x ≤ ENNReal.ofReal (min (z ^ r) (B * z ^ p / ((n : ℝ) + 1) ^ γ)) := by
  rw [ENNReal.ofReal_min]
  refine le_min h1 ?_
  have hz0 : 0 < z := by linarith
  have hzp : 0 < z ^ p := Real.rpow_pos_of_pos hz0 p
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Nat.cast_zero, zero_add, Real.one_rpow, div_one]
    calc z ^ r ≤ z ^ p := Real.rpow_le_rpow_of_exponent_le hz hrp.le
      _ ≤ B * z ^ p := le_mul_of_one_le_left hzp.le hB1
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hk : 0 < (β * n) ^ γ := Real.rpow_pos_of_pos (by positivity) γ
    have hx : x ≤ ENNReal.ofReal (z ^ p) / ENNReal.ofReal ((β * n) ^ γ) := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hk)) (Or.inl ENNReal.ofReal_ne_top),
        mul_comm]
      exact h2
    rw [← ENNReal.ofReal_div_of_pos hk] at hx
    refine hx.trans (ENNReal.ofReal_le_ofReal ?_)
    have hn1 : 0 < ((n : ℝ) + 1) ^ γ := Real.rpow_pos_of_pos (by positivity) γ
    rw [div_le_div_iff₀ hk hn1]
    have e : ((n : ℝ) + 1) ^ γ ≤ (2 / β) ^ γ * (β * n) ^ γ := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ hγ.le
      rw [← mul_assoc, div_mul_cancel₀ _ hβ0.ne']
      linarith
    calc z ^ p * ((n : ℝ) + 1) ^ γ ≤ z ^ p * ((2 / β) ^ γ * (β * n) ^ γ) :=
          mul_le_mul_of_nonneg_left e hzp.le
      _ ≤ z ^ p * (B * (β * n) ^ γ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB hk.le) hzp.le
      _ = B * z ^ p * (β * n) ^ γ := by ring

/-- Steps 2–3 of the proof of the Z-lemma (`Yang-Mills_Global.tex` L3691–3760), for an
arbitrary start time `j`: under the Step 1 large-value bound, the `r`-th moment of `Z_{j+n}` on
the event that `Z` stays above `R` at the times `j, …, j + n` is conditionally bounded by
`min (Z_j^r) (B Z_j^p / (n+1)^{(p-r)/α})`. Internal CONDITIONAL helper. -/
theorem zLemma_single_excursion {p r α R : ℝ} (hp : 0 < p) (hr0 : 0 < r) (hrp : r < p)
    (hα0 : 0 < α) (hαp : α ≤ p) (hR : 1 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
      [IsProbabilityMeasure P] (𝒢 : Filtration ℕ mΩ) (Z : ℕ → Ω → ℝ),
      (∀ m, Measurable[𝒢 m] (Z m)) →
      (∀ m, ∀ᵐ ω ∂P, R < Z m ω →
        condLExp (𝒢 m) P (fun ω' => ENNReal.ofReal (Z (m + 1) ω' ^ p)) ω ≤
          ENNReal.ofReal (Z m ω ^ p - Z m ω ^ (p - α))) →
      ∀ j n : ℕ, ∀ᵐ ω ∂P,
        condLExp (𝒢 j) P ((zAbove R Z j n).indicator
            fun ω' => ENNReal.ofReal (Z (j + n) ω' ^ r)) ω ≤
          ENNReal.ofReal (min (Z j ω ^ r) (B * Z j ω ^ p / ((n : ℝ) + 1) ^ ((p - r) / α))) := by
  set β : ℝ := α / p with hβ_def
  set γ : ℝ := (p - r) / α with hγ_def
  have hβ0 : 0 < β := div_pos hα0 hp
  have hβ1 : β ≤ 1 := (div_le_one hp).mpr hαp
  have hβα : β * p = α := div_mul_cancel₀ α hp.ne'
  have hγ : 0 < γ := div_pos (by linarith) hα0
  refine ⟨max 1 ((2 / β) ^ γ), zero_le_one.trans (le_max_left _ _), ?_⟩
  intro Ω mΩ P _ 𝒢 Z hZ hstep j n
  have hm : 𝒢 j ≤ mΩ := 𝒢.le j
  -- the `r`-th power iteration
  have hA := zLemma_step3_rpow_iter (P := P) hp hr0 hrp hR hZ hstep j n
  -- the `H`-iteration combined with the lower bound for `H_n`
  have hH := zLemma_step3_zH_iter (P := P) hp hβ0 hβ1 hβα hR hZ hstep j n
  set K : ℝ≥0∞ := ENNReal.ofReal ((β * n) ^ γ) with hK
  have hQ' : Measurable ((zAbove R Z j n).indicator
      fun ω' => ENNReal.ofReal (Z (j + n) ω' ^ r)) :=
    (zLemma_step3_measurable_ofReal_rpow hZ (j + n) r).indicator
      (𝒢.le (j + n) _ (zLemma_step3_measurableSet_zAbove hZ j n))
  have hpull := condLExp_mul_of_measurable_left (P := P) hm
    (measurable_const (a := K)) hQ'.aemeasurable
  have hle : (fun ω => K * (zAbove R Z j n).indicator
      (fun ω' => ENNReal.ofReal (Z (j + n) ω' ^ r)) ω) ≤
      (zAbove R Z j n).indicator fun ω => zH β n (ENNReal.ofReal (Z (j + n) ω ^ p)) := by
    intro ω
    by_cases h : ω ∈ zAbove R Z j n
    · have hz : R < Z (j + n) ω := (mem_zAbove_iff.mp h) n le_rfl
      have hz0 : 0 ≤ Z (j + n) ω := by linarith
      simp only [Set.indicator_of_mem h]
      rw [hK, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), mul_comm]
      have := zH_ofReal_rpow_ge hβ0 hr0 hrp n hz0
      rwa [hβα] at this
    · simp [Set.indicator_of_notMem h]
  have hmono := condLExp_mono (mΩ := 𝒢 j) (P := P) (Filter.Eventually.of_forall hle)
  filter_upwards [hA, hH, hpull, hmono] with ω h1 h2 h3 h4
  by_cases hz : R < Z j ω
  · have hω : ω ∈ zAbove R Z j 0 := zLemma_step3_mem_zAbove_zero_iff.mpr hz
    rw [Set.indicator_of_mem hω] at h1 h2
    refine zLemma_step3_final hrp hβ0 hγ (le_max_left _ _)
      (le_max_right _ _) (hR.trans hz.le) n h1 ?_
    rw [← h3]
    exact h4.trans h2
  · have hω : ω ∉ zAbove R Z j 0 := fun h => hz (zLemma_step3_mem_zAbove_zero_iff.mp h)
    rw [Set.indicator_of_notMem hω] at h1
    exact h1.trans zero_le

end YangMillsGlobal

end
