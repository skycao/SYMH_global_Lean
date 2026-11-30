/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.TestedFieldDistribution
public import YangMillsGlobal.Stochastic.TestedFieldFourierCoordinates

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Tactic.Linarith

/-!
# A random distribution synthesized from tested Fourier coordinates

Fourier synthesis maps real cosine and sine families indexed by `ℤ²` to one random
`TestDual ℝ` when each coordinate is almost everywhere measurable with a uniform bound
on its second moment.

* `exists_measurable_fourierCoord_modification`: a measurable modification of a coordinate
  family, equal to it on one almost-sure event, which grows at most like an integer multiple
  of `(1 + |k₀| + |k₁|)²` on another almost-sure event.
* `exists_random_testDual_hasSum_fourierSynthesisTerm`: there is `U : Ω → TestDual ℝ`, every
  `U ω` a distribution, every evaluation `ω ↦ U ω φ` measurable, and on one almost-sure event,
  simultaneously for all tests `φ`, the Fourier series with the original coordinates sums to
  `U ω φ`.

The measurable evaluations and samplewise series provide the distribution used when
identifying the spatially tested cylindrical field.
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal

namespace YangMillsGlobal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Internal: a measurable modification of a `ℤ²`-indexed coordinate family with uniformly
bounded second moments, equal to the family for all `k` on one almost-sure event and bounded
by an integer multiple of `(1 + |k₀| + |k₁|)²` on another. -/
theorem exists_measurable_fourierCoord_modification {X : (Fin 2 → ℤ) → Ω → ℝ}
    (hX : ∀ k, AEMeasurable (X k) μ) {C : ℝ≥0∞} (hCtop : C ≠ ∞)
    (hC : ∀ k, ∫⁻ ω, ‖X k ω‖ₑ ^ 2 ∂μ ≤ C) :
    ∃ Y : (Fin 2 → ℤ) → Ω → ℝ, (∀ k, Measurable (Y k)) ∧
      (∀ᵐ ω ∂μ, ∀ k, X k ω = Y k ω) ∧
      ∀ᵐ ω ∂μ, ∃ n : ℕ, ∀ k : Fin 2 → ℤ,
        ‖Y k ω‖ ≤ n * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ 2 := by
  have hmom : ∀ k, ∫⁻ ω, ‖(hX k).mk (X k) ω‖ₑ ^ 2 ∂μ ≤ C := by
    intro k
    have he : (fun ω => ‖(hX k).mk (X k) ω‖ₑ ^ 2) =ᵐ[μ] fun ω => ‖X k ω‖ₑ ^ 2 :=
      (hX k).ae_eq_mk.mono fun ω h => by simp only [h]
    rw [lintegral_congr_ae he]
    exact hC k
  have hgrowth := ae_exists_abs_le_mul_one_add_abs_mul_one_add_abs
    (X := fun k => (hX k).mk (X k)) (fun k => (hX k).measurable_mk.aemeasurable) hCtop hmom
  refine ⟨fun k => (hX k).mk (X k), fun k => (hX k).measurable_mk,
    ae_all_iff.2 fun k => (hX k).ae_eq_mk, ?_⟩
  filter_upwards [hgrowth] with ω hω
  obtain ⟨K, hK0, hK⟩ := hω
  obtain ⟨n, hn⟩ := exists_nat_ge K
  refine ⟨n, fun k => ?_⟩
  have ha := abs_nonneg (k 0 : ℝ)
  have hb := abs_nonneg (k 1 : ℝ)
  have hP : (1 + |(k 0 : ℝ)|) * (1 + |(k 1 : ℝ)|) ≤ (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ 2 := by
    nlinarith [mul_nonneg ha hb, sq_nonneg |(k 0 : ℝ)|, sq_nonneg |(k 1 : ℝ)|]
  rw [Real.norm_eq_abs]
  calc |(hX k).mk (X k) ω| ≤ K * ((1 + |(k 0 : ℝ)|) * (1 + |(k 1 : ℝ)|)) := hK k
    _ ≤ n * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ 2 :=
      mul_le_mul hn hP (by positivity) (by positivity)

/-- Fourier synthesis of real cosine and sine coordinates with uniformly bounded second
moments gives a random distribution `U` with measurable test evaluations. On a single
almost-sure event, the series with the original coordinates sums to `U ω φ` for every
test `φ`. -/
theorem exists_random_testDual_hasSum_fourierSynthesisTerm {Xc Xs : (Fin 2 → ℤ) → Ω → ℝ}
    (hXc : ∀ k, AEMeasurable (Xc k) μ) (hXs : ∀ k, AEMeasurable (Xs k) μ)
    {C : ℝ≥0∞} (hCtop : C ≠ ∞)
    (hCc : ∀ k, ∫⁻ ω, ‖Xc k ω‖ₑ ^ 2 ∂μ ≤ C) (hCs : ∀ k, ∫⁻ ω, ‖Xs k ω‖ₑ ^ 2 ∂μ ≤ C) :
    ∃ U : Ω → TestDual ℝ, (∀ ω, IsDistribution (U ω)) ∧
      (∀ φ : testFunctions, Measurable fun ω => U ω φ) ∧
      ∀ᵐ ω ∂μ, ∀ φ : testFunctions,
        HasSum (fourierSynthesisTerm (fun k => Xc k ω) (fun k => Xs k ω) φ) (U ω φ) := by
  classical
  obtain ⟨Yc, hYcm, hXYc, hGc⟩ := exists_measurable_fourierCoord_modification hXc hCtop hCc
  obtain ⟨Ys, hYsm, hXYs, hGs⟩ := exists_measurable_fourierCoord_modification hXs hCtop hCs
  -- The measurable good set: both families bounded by a common integer multiple of the weight.
  obtain ⟨G, hGm, hG⟩ : ∃ G : Set Ω, MeasurableSet G ∧ ∀ ω, ω ∈ G ↔ ∃ n : ℕ,
      ∀ k : Fin 2 → ℤ, ‖Yc k ω‖ ≤ n * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ 2 ∧
        ‖Ys k ω‖ ≤ n * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ 2 :=
    ⟨⋃ n : ℕ, ⋂ k : Fin 2 → ℤ,
        ({ω | ‖Yc k ω‖ ≤ n * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ 2} ∩
          {ω | ‖Ys k ω‖ ≤ n * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ 2}),
      MeasurableSet.iUnion fun n => MeasurableSet.iInter fun k =>
        (measurableSet_le (hYcm k).norm measurable_const).inter
          (measurableSet_le (hYsm k).norm measurable_const),
      fun ω => by
        simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]⟩
  -- Synthesis on the good set, the zero distribution off it.
  obtain ⟨U, hUd, hUv⟩ : ∃ U : Ω → TestDual ℝ, (∀ ω, IsDistribution (U ω)) ∧
      ∀ ω φ, U ω φ = G.indicator (fun ω =>
        ∑' k, fourierSynthesisTerm (fun j => Yc j ω) (fun j => Ys j ω) φ k) ω := by
    refine ⟨fun ω => if h : ω ∈ G then
        fourierSynthesis (fun k => Yc k ω) (fun k => Ys k ω)
          (fun k => (Classical.choose_spec ((hG ω).1 h) k).1)
          (fun k => (Classical.choose_spec ((hG ω).1 h) k).2) else 0,
      fun ω => ?_, fun ω φ => ?_⟩
    · dsimp only
      by_cases h : ω ∈ G
      · rw [dite_eq_left h]
        exact isDistribution_fourierSynthesis _ _
      · rw [dite_eq_right h]
        exact ⟨0, 0, fun φ => by simp⟩
    · dsimp only
      by_cases h : ω ∈ G
      · simp only [dite_eq_left h, Set.indicator_of_mem h, fourierSynthesis_apply]
      · rw [dite_eq_right h, Set.indicator_of_notMem h]
        rfl
  -- Every evaluation is the sum of the truncated (indicator) series, for every sample.
  have hterm : ∀ (φ : testFunctions) (k : Fin 2 → ℤ),
      Measurable fun ω => fourierSynthesisTerm (fun j => Yc j ω) (fun j => Ys j ω) φ k :=
    fun φ k =>
      (((hYcm k).const_smul (testCosCoeff φ k)).add
        ((hYsm k).const_smul (testSinCoeff φ k))).const_smul ((2 * Real.pi)⁻¹ ^ 2)
  have hsum : ∀ (φ : testFunctions) (ω : Ω),
      HasSum (fun k => G.indicator (fun ω =>
        fourierSynthesisTerm (fun j => Yc j ω) (fun j => Ys j ω) φ k) ω) (U ω φ) := by
    intro φ ω
    rw [hUv]
    by_cases h : ω ∈ G
    · simp only [Set.indicator_of_mem h]
      obtain ⟨n, hn⟩ := (hG ω).1 h
      exact (summable_fourierSynthesisTerm (fun k => (hn k).1) (fun k => (hn k).2) φ).hasSum
    · simp only [Set.indicator_of_notMem h]
      exact hasSum_zero
  refine ⟨U, hUd, fun φ => ?_, ?_⟩
  · -- Measurable as the pointwise limit of measurable finite partial sums.
    exact measurable_of_tendsto_metrizable' (atTop : Filter (Finset (Fin 2 → ℤ)))
      (f := fun s ω => ∑ k ∈ s, G.indicator (fun ω =>
        fourierSynthesisTerm (fun j => Yc j ω) (fun j => Ys j ω) φ k) ω)
      (fun s => Finset.measurable_sum s fun k _ => (hterm φ k).indicator hGm)
      (tendsto_pi_nhds.2 fun ω => hsum φ ω)
  · -- One almost-sure event: original = modified coordinates, and the good set.
    filter_upwards [hXYc, hXYs, hGc, hGs] with ω hc hs hgc hgs
    obtain ⟨nc, hnc⟩ := hgc
    obtain ⟨ns, hns⟩ := hgs
    have hω : ω ∈ G := by
      refine (hG ω).2 ⟨max nc ns, fun k => ⟨(hnc k).trans ?_, (hns k).trans ?_⟩⟩
      · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_max_left nc ns)) (by positivity)
      · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_max_right nc ns)) (by positivity)
    intro φ
    simp only [hc, hs]
    simpa only [Set.indicator_of_mem hω] using hsum φ ω

end YangMillsGlobal
