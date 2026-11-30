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

/-!
# Step 4 of the Z-lemma: an excursion starting from below `R`

If `Z k ≤ R`, the small-value bound (`hsmall`) controls `E[Z_{k+1}^p | 𝒢 k]`, and the
excursion bound (`hexc`) at time `k + 1` controls the conditional expectation of
`Z_{k+1+n}^r` on the event that `Z` stays above `R` during `[k+1, k+1+n]`.
Combining with the tower property and pull-out gives the bound
`A ^ p * B / (n + 1) ^ ((p - r) / α)` for the conditional expectation at time `k`.

This is an internal conditional helper (its hypotheses are discharged by Steps 1 and 3);
it is not a source-facing statement.
-/

public section

namespace YangMillsGlobal

open MeasureTheory
open scoped ENNReal

theorem zLemma_excursion_from_below {p r α R A B : ℝ} (_hp : 0 < p) (_hA : 0 ≤ A) (hB : 0 ≤ B)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (𝒢 : Filtration ℕ mΩ) (Z : ℕ → Ω → ℝ) (hZ : ∀ m, Measurable[𝒢 m] (Z m))
    (hsmall : ∀ m, ∀ᵐ ω ∂P, Z m ω ≤ R →
      condLExp (𝒢 m) P (fun ω' => ENNReal.ofReal (Z (m + 1) ω' ^ p)) ω ≤ ENNReal.ofReal (A ^ p))
    (hexc : ∀ j n : ℕ, ∀ᵐ ω ∂P,
      condLExp (𝒢 j) P ((zAbove R Z j n).indicator fun ω' => ENNReal.ofReal (Z (j + n) ω' ^ r)) ω ≤
        ENNReal.ofReal (B * Z j ω ^ p / ((n : ℝ) + 1) ^ ((p - r) / α))) :
    ∀ k n : ℕ, ∀ᵐ ω ∂P,
      condLExp (𝒢 k) P (({ω' | Z k ω' ≤ R} ∩ zAbove R Z (k + 1) n).indicator
          fun ω' => ENNReal.ofReal (Z (k + 1 + n) ω' ^ r)) ω ≤
        ENNReal.ofReal (A ^ p * B / ((n : ℝ) + 1) ^ ((p - r) / α)) := by
  intro k n
  set c : ℝ := ((n : ℝ) + 1) ^ ((p - r) / α) with hc
  have hcpos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hZm : ∀ i, Measurable (Z i) := fun i => (hZ i).mono (𝒢.le i) le_rfl
  have hk1 : 𝒢 k ≤ 𝒢 (k + 1) := 𝒢.mono (Nat.le_succ k)
  set I : Ω → ℝ≥0∞ := Set.indicator {ω' | Z k ω' ≤ R} 1 with hI
  set Xn : Ω → ℝ≥0∞ := (zAbove R Z (k + 1) n).indicator
    fun ω' => ENNReal.ofReal (Z (k + 1 + n) ω' ^ r) with hXn
  set Y : Ω → ℝ≥0∞ := fun ω => I ω * ENNReal.ofReal (B / c) with hY
  have hIm : Measurable[𝒢 k] I :=
    Measurable.indicator measurable_const (measurableSet_le (hZ k) measurable_const)
  have hIm' : Measurable[𝒢 (k + 1)] I := hIm.mono hk1 le_rfl
  have hYm : Measurable[𝒢 k] Y := hIm.mul measurable_const
  have hXnm : Measurable Xn :=
    Measurable.indicator
      (((hZm _).pow_const r).ennreal_ofReal) (measurableSet_zAbove hZm _ _)
  have hZp : Measurable (fun ω => ENNReal.ofReal (Z (k + 1) ω ^ p)) :=
    ((hZm _).pow_const p).ennreal_ofReal
  have hf : (({ω' | Z k ω' ≤ R} ∩ zAbove R Z (k + 1) n).indicator
          fun ω' => ENNReal.ofReal (Z (k + 1 + n) ω' ^ r)) = fun ω => I ω * Xn ω := by
    funext ω
    by_cases h1 : Z k ω ≤ R <;> by_cases h2 : ω ∈ zAbove R Z (k + 1) n <;>
      simp [hI, hXn, Set.indicator, h1, h2]
  rw [hf]
  have e1 := condLExp_condLExp_of_le (P := P) hk1 (𝒢.le (k + 1)) (fun ω => I ω * Xn ω)
  have e2 := condLExp_mul_of_measurable_left (P := P) (𝒢.le (k + 1)) hIm'
    hXnm.aemeasurable
  have hex := hexc (k + 1) n
  have hsm := hsmall k
  have e3 : condLExp (𝒢 k) P (fun ω => I ω * Xn ω) ≤ᵐ[P]
      condLExp (𝒢 k) P (fun ω => Y ω * ENNReal.ofReal (Z (k + 1) ω ^ p)) := by
    refine e1.symm.trans_le ?_
    refine condLExp_mono ?_
    filter_upwards [e2, hex] with ω h2 h3
    rw [h2]
    have h3' : condLExp (𝒢 (k + 1)) P Xn ω ≤
        ENNReal.ofReal (B * Z (k + 1) ω ^ p / c) := by
      simpa [hXn, Nat.add_assoc, hc] using h3
    have : ENNReal.ofReal (B * Z (k + 1) ω ^ p / c) =
        ENNReal.ofReal (B / c) * ENNReal.ofReal (Z (k + 1) ω ^ p) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    rw [this] at h3'
    calc I ω * condLExp (𝒢 (k + 1)) P Xn ω
        ≤ I ω * (ENNReal.ofReal (B / c) * ENNReal.ofReal (Z (k + 1) ω ^ p)) := by gcongr
      _ = Y ω * ENNReal.ofReal (Z (k + 1) ω ^ p) := by simp only [hY]; ring
  have e4 := condLExp_mul_of_measurable_left (P := P) (𝒢.le k) hYm hZp.aemeasurable
  filter_upwards [e3, e4, hsm] with ω h3 h4 h5
  refine h3.trans ?_
  rw [h4]
  have hAB : ENNReal.ofReal (A ^ p * B / c) =
      ENNReal.ofReal (B / c) * ENNReal.ofReal (A ^ p) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [hAB]
  by_cases h1 : Z k ω ≤ R
  · have hI1 : I ω = 1 := by simp [hI, h1]
    simp only [hY, hI1, one_mul]
    gcongr
    exact h5 h1
  · have hI0 : I ω = 0 := by simp [hI, h1]
    simp [hY, hI0]

end YangMillsGlobal

end
