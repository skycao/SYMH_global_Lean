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
import YangMillsGlobal.Probability.CondLExp
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Step 5 of the Z-lemma: decomposition by the last visit below `R`

Conclusion step (Step 5) of the proof of Lemma `prelim:lem-Z-supermartingale-bound`
(`Yang-Mills_Global.tex`, L3777–3787). With `γ = (p - r) / α > 1`, the conditional expectation
`E[Z_m ^ r | 𝒢_0]` is bounded by decomposing according to the last time `k ≤ m` at which
`Z_k ≤ R`:

* if there is no such time (`Z` stays above `R` on `0, …, m`), the bound of Step 3 applies;
* if the last such time is `k < m`, the bound of Step 4 (conditioned on `𝒢_k`, then the tower
  property) gives `A ^ p * B / (m - k) ^ γ`;
* if `Z_m ≤ R`, then `Z_m ^ r ≤ R ^ r`.

Summing, with `S = ∑_{j ≥ 1} j ^ (-γ) < ∞`, gives the claim with
`C = max B (A ^ p * B * S + R ^ r)`.

Internal CONDITIONAL helper: the last two hypotheses of `zLemma_step5` are the conclusions of
Steps 3 and 4. Not a source-facing statement. -/

public section

namespace YangMillsGlobal

open MeasureTheory
open scoped ENNReal

/-- Pointwise covering inequality behind Step 5 of the Z-lemma: `ofReal (Z m ω ^ r)` is bounded by
the sum of its restrictions to the events "`Z` stays above `R` on `0, …, m`", "the last visit
below `R` before `m` is at `k`" (`k < m`), and "`Z m ≤ R`". -/
theorem zLemma_step5_cover {Ω : Type*} (R r : ℝ) (Z : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    ENNReal.ofReal (Z m ω ^ r) ≤
      (zAbove R Z 0 m).indicator (fun ω' => ENNReal.ofReal (Z (0 + m) ω' ^ r)) ω +
      ∑ k ∈ Finset.range m, ({ω' | Z k ω' ≤ R} ∩ zAbove R Z (k + 1) (m - k - 1)).indicator
          (fun ω' => ENNReal.ofReal (Z (k + 1 + (m - k - 1)) ω' ^ r)) ω +
      {ω' | Z m ω' ≤ R}.indicator (fun ω' => ENNReal.ofReal (Z m ω' ^ r)) ω := by
  classical
  by_cases hm : Z m ω ≤ R
  · refine le_add_left (le_of_eq ?_)
    rw [Set.indicator_of_mem (by exact hm)]
  by_cases h0 : ω ∈ zAbove R Z 0 m
  · refine le_add_right (le_add_right (le_of_eq ?_))
    rw [Set.indicator_of_mem h0, zero_add]
  -- Some time `k ≤ m` has `Z k ω ≤ R`; take the greatest one.
  rw [mem_zAbove_iff] at h0
  push Not at h0
  obtain ⟨k₀, hk₀m, hk₀⟩ := h0
  rw [zero_add] at hk₀
  set k := Nat.findGreatest (fun k => Z k ω ≤ R) m with hk
  have hkR : Z k ω ≤ R := Nat.findGreatest_spec (P := fun k => Z k ω ≤ R) hk₀m hk₀
  have hkm : k ≤ m := Nat.findGreatest_le m
  have hkm' : k < m := by
    rcases hkm.lt_or_eq with h | h
    · exact h
    · exact absurd (h ▸ hkR) hm
  have hg : ∀ i, k < i → i ≤ m → ¬ Z i ω ≤ R := fun i h1 h2 =>
    Nat.findGreatest_is_greatest (P := fun k => Z k ω ≤ R) h1 h2
  have hmem : ω ∈ {ω' | Z k ω' ≤ R} ∩ zAbove R Z (k + 1) (m - k - 1) := by
    refine ⟨hkR, mem_zAbove_iff.mpr fun j hj => ?_⟩
    exact lt_of_not_ge (hg (k + 1 + j) (by omega) (by omega))
  have hidx : k + 1 + (m - k - 1) = m := by omega
  refine le_add_right (le_add_left ?_)
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun k =>
      ({ω' | Z k ω' ≤ R} ∩ zAbove R Z (k + 1) (m - k - 1)).indicator
        (fun ω' => ENNReal.ofReal (Z (k + 1 + (m - k - 1)) ω' ^ r)) ω)
      (fun _ _ => zero_le) (Finset.mem_range.mpr hkm'))
  rw [Set.indicator_of_mem hmem, hidx]

/-- Summability of `j ↦ 1 / (j + 1) ^ γ` for `γ > 1`. -/
theorem zLemma_summable_one_div_add_one_rpow {γ : ℝ} (hγ : 1 < γ) :
    Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ γ) := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hγ)
  simpa [Nat.cast_add, Nat.cast_one] using this

/-- Step 5 (conclusion) of the proof of Lemma `prelim:lem-Z-supermartingale-bound`
(`Yang-Mills_Global.tex`, L3777–3787), conditional on the conclusions of Steps 3 and 4. -/
theorem zLemma_step5 {p r α R A B : ℝ} (hrα : 1 < (p - r) / α) (hR : 0 ≤ R) (hr0 : 0 < r)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
      (𝒢 : Filtration ℕ mΩ) (Z : ℕ → Ω → ℝ),
      (∀ m, Measurable[𝒢 m] (Z m)) →
      (∀ᵐ ω ∂P, ∀ m, 0 ≤ Z m ω) →
      (∀ n : ℕ, ∀ᵐ ω ∂P,
        condLExp (𝒢 0) P
            ((zAbove R Z 0 n).indicator fun ω' => ENNReal.ofReal (Z (0 + n) ω' ^ r)) ω ≤
          ENNReal.ofReal (min (Z 0 ω ^ r) (B * Z 0 ω ^ p / ((n : ℝ) + 1) ^ ((p - r) / α)))) →
      (∀ k n : ℕ, ∀ᵐ ω ∂P,
        condLExp (𝒢 k) P (({ω' | Z k ω' ≤ R} ∩ zAbove R Z (k + 1) n).indicator
            fun ω' => ENNReal.ofReal (Z (k + 1 + n) ω' ^ r)) ω ≤
          ENNReal.ofReal (A ^ p * B / ((n : ℝ) + 1) ^ ((p - r) / α))) →
      ∀ m : ℕ, ∀ᵐ ω ∂P,
        condLExp (𝒢 0) P (fun ω' => ENNReal.ofReal (Z m ω' ^ r)) ω ≤
          ENNReal.ofReal (min (Z 0 ω ^ r) (C * Z 0 ω ^ p / ((m : ℝ) + 1) ^ ((p - r) / α)) + C) := by
  set γ := (p - r) / α with hγ
  have hsum := zLemma_summable_one_div_add_one_rpow hrα
  set S := ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ γ with hS
  refine ⟨max B (A ^ p * B * S + R ^ r), ?_⟩
  intro Ω mΩ P _ 𝒢 Z hZmeas hZnn h3 h4 m
  set C := max B (A ^ p * B * S + R ^ r) with hC
  have hZ : ∀ i, Measurable (Z i) := fun i => (hZmeas i).mono (𝒢.le i) le_rfl
  have hXmeas : ∀ i, Measurable fun ω => ENNReal.ofReal (Z i ω ^ r) := fun i =>
    ENNReal.measurable_ofReal.comp ((hZ i).pow_const r)
  -- the three pieces
  set X0 : Ω → ℝ≥0∞ := (zAbove R Z 0 m).indicator fun ω' => ENNReal.ofReal (Z (0 + m) ω' ^ r)
    with hX0
  set Xk : ℕ → Ω → ℝ≥0∞ := fun k =>
    ({ω' | Z k ω' ≤ R} ∩ zAbove R Z (k + 1) (m - k - 1)).indicator
      (fun ω' => ENNReal.ofReal (Z (k + 1 + (m - k - 1)) ω' ^ r)) with hXk
  set Xl : Ω → ℝ≥0∞ := {ω' | Z m ω' ≤ R}.indicator fun ω' => ENNReal.ofReal (Z m ω' ^ r)
    with hXl
  have hX0m : Measurable X0 := (hXmeas _).indicator (measurableSet_zAbove hZ 0 m)
  have hXkm : ∀ k, Measurable (Xk k) := fun k => (hXmeas _).indicator
    ((measurableSet_le (hZ k) measurable_const).inter (measurableSet_zAbove hZ _ _))
  have hXlm : Measurable Xl := (hXmeas _).indicator (measurableSet_le (hZ m) measurable_const)
  -- covering and linearity
  have hcov :
      (fun ω' => ENNReal.ofReal (Z m ω' ^ r)) ≤ᵐ[P] X0 + (∑ k ∈ Finset.range m, Xk k) + Xl :=
    ae_of_all _ fun ω => by
      rw [Pi.add_apply, Pi.add_apply, Finset.sum_apply]
      exact zLemma_step5_cover R r Z m ω
  have hlin : condLExp (𝒢 0) P (X0 + (∑ k ∈ Finset.range m, Xk k) + Xl) =ᵐ[P]
      condLExp (𝒢 0) P X0 + (∑ k ∈ Finset.range m, condLExp (𝒢 0) P (Xk k)) +
        condLExp (𝒢 0) P Xl := by
    have h1 := condLExp_add_left (mΩ := 𝒢 0) (P := P) Xl
      (X := X0 + ∑ k ∈ Finset.range m, Xk k)
      (hX0m.add (Finset.sum_induction _ Measurable (fun _ _ => Measurable.add) measurable_zero
        fun k _ => hXkm k)).aemeasurable
    have h2 := condLExp_add_left (mΩ := 𝒢 0) (P := P) (∑ k ∈ Finset.range m, Xk k)
      hX0m.aemeasurable
    have h3' := condLExp_finsetSum (P := P) (𝒢 0) (Finset.range m)
      (fun k => (hXkm k).aemeasurable)
    filter_upwards [h1, h2, h3'] with ω e1 e2 e3
    simp only [Pi.add_apply] at e1 e2 ⊢
    rw [e1, e2, e3]
  -- bounds on each piece
  have hb0 := h3 m
  have hbk : ∀ k, ∀ᵐ ω ∂P, condLExp (𝒢 0) P (Xk k) ω ≤
      ENNReal.ofReal (A ^ p * B / (((m - k - 1 : ℕ) : ℝ) + 1) ^ γ) := by
    intro k
    have ht := condLExp_condLExp_of_le (P := P) (𝒢.mono (Nat.zero_le k)) (𝒢.le k) (Xk k)
    have hmono := condLExp_mono (mΩ := 𝒢 0) (h4 k (m - k - 1))
    rw [condLExp_const (𝒢.le 0)] at hmono
    filter_upwards [ht, hmono] with ω e1 e2
    rw [← e1]
    exact e2
  have hbl : ∀ᵐ ω ∂P, condLExp (𝒢 0) P Xl ω ≤ ENNReal.ofReal (R ^ r) := by
    have hle : Xl ≤ᵐ[P] fun _ => ENNReal.ofReal (R ^ r) := by
      filter_upwards [hZnn] with ω hω
      simp only [hXl, Set.indicator]
      split_ifs with h
      · exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hω m) h hr0.le)
      · exact zero_le
    have hmono := condLExp_mono (mΩ := 𝒢 0) hle
    rwa [condLExp_const (𝒢.le 0)] at hmono
  -- final assembly
  have hbk' := ae_all_iff.mpr hbk
  filter_upwards [condLExp_mono (mΩ := 𝒢 0) hcov, hlin, hb0, hbk', hbl, hZnn] with
    ω e0 e1 e2 e3 e4 hω
  rw [e1] at e0
  simp only [Pi.add_apply, Finset.sum_apply] at e0
  refine e0.trans ?_
  have hZ0p : 0 ≤ Z 0 ω ^ p := Real.rpow_nonneg (hω 0) p
  have hZ0r : 0 ≤ Z 0 ω ^ r := Real.rpow_nonneg (hω 0) r
  have hAp : 0 ≤ A ^ p := Real.rpow_nonneg hA p
  have hRr : 0 ≤ R ^ r := Real.rpow_nonneg hR r
  have hden : ∀ x : ℝ, 0 ≤ x → 0 ≤ (x + 1) ^ γ := fun x hx => Real.rpow_nonneg (by linarith) γ
  have hmin0 : 0 ≤ min (Z 0 ω ^ r) (B * Z 0 ω ^ p / ((m : ℝ) + 1) ^ γ) :=
    le_min hZ0r (div_nonneg (mul_nonneg hB hZ0p) (hden _ (Nat.cast_nonneg _)))
  have hterm : ∀ k ∈ Finset.range m,
      0 ≤ A ^ p * B / (((m - k - 1 : ℕ) : ℝ) + 1) ^ γ := fun k _ =>
    div_nonneg (mul_nonneg hAp hB) (hden _ (Nat.cast_nonneg _))
  -- the sum over `k`
  have hsumle : ∑ k ∈ Finset.range m, A ^ p * B / (((m - k - 1 : ℕ) : ℝ) + 1) ^ γ ≤
      A ^ p * B * S := by
    have hre : ∑ k ∈ Finset.range m, A ^ p * B / (((m - k - 1 : ℕ) : ℝ) + 1) ^ γ =
        A ^ p * B * ∑ k ∈ Finset.range m, 1 / ((k : ℝ) + 1) ^ γ := by
      rw [Finset.mul_sum,
        ← Finset.sum_range_reflect (fun k : ℕ => A ^ p * B * (1 / ((k : ℝ) + 1) ^ γ)) m]
      refine Finset.sum_congr rfl fun k hk => ?_
      have : m - k - 1 = m - 1 - k := by omega
      rw [this, mul_one_div]
    rw [hre]
    exact mul_le_mul_of_nonneg_left
      (hsum.sum_le_tsum _ fun j _ => div_nonneg zero_le_one (hden _ (Nat.cast_nonneg _)))
      (mul_nonneg hAp hB)
  calc condLExp (𝒢 0) P X0 ω +
        ∑ k ∈ Finset.range m, condLExp (𝒢 0) P (Xk k) ω + condLExp (𝒢 0) P Xl ω
      ≤ ENNReal.ofReal (min (Z 0 ω ^ r) (B * Z 0 ω ^ p / ((m : ℝ) + 1) ^ γ)) +
        ∑ k ∈ Finset.range m, ENNReal.ofReal (A ^ p * B / (((m - k - 1 : ℕ) : ℝ) + 1) ^ γ) +
          ENNReal.ofReal (R ^ r) := by
        gcongr with k hk
        exact e3 k
    _ = ENNReal.ofReal (min (Z 0 ω ^ r) (B * Z 0 ω ^ p / ((m : ℝ) + 1) ^ γ) +
        ∑ k ∈ Finset.range m, A ^ p * B / (((m - k - 1 : ℕ) : ℝ) + 1) ^ γ + R ^ r) := by
        rw [← ENNReal.ofReal_sum_of_nonneg hterm, ← ENNReal.ofReal_add hmin0
          (Finset.sum_nonneg hterm), ← ENNReal.ofReal_add (add_nonneg hmin0
          (Finset.sum_nonneg hterm)) hRr]
    _ ≤ ENNReal.ofReal (min (Z 0 ω ^ r) (C * Z 0 ω ^ p / ((m : ℝ) + 1) ^ γ) + C) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hmin : min (Z 0 ω ^ r) (B * Z 0 ω ^ p / ((m : ℝ) + 1) ^ γ) ≤
            min (Z 0 ω ^ r) (C * Z 0 ω ^ p / ((m : ℝ) + 1) ^ γ) :=
          min_le_min le_rfl (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hZ0p) (hden _ (Nat.cast_nonneg _)))
        have hCge : A ^ p * B * S + R ^ r ≤ C := le_max_right _ _
        linarith

end YangMillsGlobal

end
