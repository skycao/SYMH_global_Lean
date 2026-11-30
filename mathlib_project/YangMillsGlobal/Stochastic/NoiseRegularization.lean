/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Noise.StoppedWiener

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Probability.Independence.CharacteristicFunction
import YangMillsGlobal.YMFlow.TorusCalculus

/-!
# Finite deterministic integrals of cylindrical noise

The time integrals in the forcing at L1690–1702 and the linear estimates at
L10790–10806 start with scalar pairings against finite temporal steps. On an
ordered time grid, each cell carries a finite linear combination of the smooth
spatial tests. The resulting integral is a measurable function of the
cylindrical path, with a centered Gaussian law and the corresponding second
moment. A common refinement of the endpoints gives the overlap formula for a
finite family of intervals.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YangMillsGlobal

variable {Ω Y : Type*} [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Ω → ℝ → TestDual Y}
  {k n : ℕ}

/-- The scalar integral over consecutive temporal cells. Each cell may have
different coefficients in the same family of smooth spatial tests. -/
@[expose] noncomputable def cylindricalStepIntegral (u : Fin (k + 1) → ℝ≥0)
    (φ : Fin n → testFunctions) (v : Fin k → Fin n → Y)
    (z : (ℝ≥0 × testFunctions × Y) → ℝ) : ℝ :=
  ∑ j, ∑ i, (z (u j.succ, φ i, v j i) - z (u j.castSucc, φ i, v j i))

omit [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] in
/-- The finite-step integral is measurable in the tested path. -/
theorem measurable_cylindricalStepIntegral (u : Fin (k + 1) → ℝ≥0)
    (φ : Fin n → testFunctions) (v : Fin k → Fin n → Y) :
    Measurable (cylindricalStepIntegral u φ v) := by
  apply Finset.measurable_sum
  intro j _
  apply Finset.measurable_sum
  intro i _
  exact (measurable_pi_apply (u j.succ, φ i, v j i)).sub
    (measurable_pi_apply (u j.castSucc, φ i, v j i))

/-- The squared time-space `L²` norm on an ordered grid is the sum of
cell lengths times the squared spatial `L²` norms. -/
@[expose] noncomputable def cylindricalStepEnergy (u : Fin (k + 1) → ℝ≥0)
    (φ : Fin n → testFunctions) (v : Fin k → Fin n → Y) : ℝ :=
  ∑ j, ((u j.succ : ℝ) - u j.castSucc) *
    ∫ x, ‖∑ i, (φ i : Torus2 → ℝ) x • v j i‖ ^ 2

omit [FiniteDimensional ℝ Y] in
private theorem cylindricalStepEnergy_term_nonneg {u : Fin (k + 1) → ℝ≥0} (hu : Monotone u)
    (φ : Fin n → testFunctions) (v : Fin k → Fin n → Y) (j : Fin k) :
    0 ≤ ((u j.succ : ℝ) - u j.castSucc) * ∫ x, ‖∑ i, (φ i : Torus2 → ℝ) x • v j i‖ ^ 2 :=
  mul_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hu (Fin.castSucc_le_succ j))))
    (integral_nonneg fun _ => sq_nonneg _)

omit [FiniteDimensional ℝ Y] in
/-- The grid energy is nonnegative when the endpoints are ordered. -/
theorem cylindricalStepEnergy_nonneg {u : Fin (k + 1) → ℝ≥0} (hu : Monotone u)
    (φ : Fin n → testFunctions) (v : Fin k → Fin n → Y) :
    0 ≤ cylindricalStepEnergy u φ v :=
  Finset.sum_nonneg fun j _ => cylindricalStepEnergy_term_nonneg hu φ v j

private noncomputable def testedIncrementSum (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i, z i

private theorem measurable_testedIncrementSum : Measurable (testedIncrementSum (n := n)) :=
  Finset.measurable_sum _ fun i _ =>
    (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)

/-- The scalar grid integral is a centered Gaussian with variance equal to its
time-space energy. A nondecreasing grid permits cells of length zero. -/
theorem IsCylindricalWiener.hasLaw_cylindricalStepIntegral
    (hW : IsCylindricalWiener 𝓕 P W) [IsProbabilityMeasure P]
    {u : Fin (k + 1) → ℝ≥0} (hu : Monotone u)
    (φ : Fin n → testFunctions) (v : Fin k → Fin n → Y) :
    HasLaw (cylindricalStepIntegral u φ v ∘ testedWienerPath W)
      (gaussianReal 0 (Real.toNNReal (cylindricalStepEnergy u φ v))) P := by
  refine ⟨((measurable_cylindricalStepIntegral u φ v).comp
    hW.measurable_testedWienerPath).aemeasurable, ?_⟩
  let X (j : Fin k) : Ω → ℝ :=
    testedIncrementSum ∘ testedWienerIncrement W (u j.castSucc) (u j.succ) φ (v j)
  let q (j : Fin k) : ℝ := ((u j.succ : ℝ) - u j.castSucc) *
    ∫ x, ‖∑ i, (φ i : Torus2 → ℝ) x • v j i‖ ^ 2
  have hX (j : Fin k) : Measurable[𝓕 (u j.succ)] (X j) :=
    measurable_testedIncrementSum.comp (hW.measurable_testedWienerIncrement
      (hu (Fin.castSucc_le_succ j)) φ (v j))
  have hmeas (j : Fin k) : AEMeasurable (X j) P :=
    ((hX j).mono (𝓕.le (u j.succ)) le_rfl).aemeasurable
  have hI : iIndepFun X P := by
    apply (iIndepFun_iff_iIndep _ _ P).mpr
    apply iIndep_of_indep_prior (h := fun j => 𝓕 (u j.castSucc))
    · intro i j hij
      have hji : j.succ ≤ i.castSucc := Fin.le_iff_val_le_val.mpr hij
      exact (measurable_iff_comap_le.mp (hX j)).trans (𝓕.mono (hu hji))
    · intro i
      apply indep_of_indep_of_le_left
        (hW.indep_testedWienerIncrement (hu (Fin.castSucc_le_succ i)) φ (v i))
      change (inferInstance : MeasurableSpace ℝ).comap
        (testedIncrementSum ∘ testedWienerIncrement W (u i.castSucc) (u i.succ) φ (v i)) ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_iff_comap_le.mp measurable_testedIncrementSum)
  have hq (j : Fin k) : P.map (X j) = gaussianReal 0 (Real.toNNReal (q j)) :=
    hW.gaussian _ _ (hu (Fin.castSucc_le_succ j)) n φ (v j)
  have hsum : cylindricalStepIntegral u φ v ∘ testedWienerPath W = fun ω => ∑ j, X j ω := by
    funext ω
    simp only [cylindricalStepIntegral, Function.comp_apply, testedWienerPath, X,
      testedIncrementSum, testedWienerIncrement, WithLp.ofLp_toLp, inner_sub_left]
  have hV : Real.toNNReal (cylindricalStepEnergy u φ v) = ∑ j, Real.toNNReal (q j) :=
    Real.toNNReal_sum_of_nonneg fun j _ => cylindricalStepEnergy_term_nonneg hu φ v j
  rw [hsum, hV]
  apply Measure.ext_of_charFun
  rw [hI.charFun_map_fun_sum_eq_prod hmeas]
  simp_rw [hq]
  funext r
  simp only [Finset.prod_apply, charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul,
    zero_sub, ← Complex.exp_sum, NNReal.coe_sum, Complex.ofReal_sum]
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_mul]

private theorem memLp_two_integral_sq_of_centeredGaussian {I : Ω → ℝ} {Q : ℝ}
    (hL : HasLaw I (gaussianReal 0 (Real.toNNReal Q)) P) (hQ : 0 ≤ Q) :
    MemLp I 2 P ∧ (∫ ω, (I ω) ^ 2 ∂P) = Q := by
  refine ⟨hL.memLp (memLp_id_gaussianReal 2), ?_⟩
  have hmean := hL.integral_eq.trans integral_id_gaussianReal
  have hv := hL.variance_eq
  rw [variance_id_gaussianReal, Real.coe_toNNReal _ hQ,
    variance_eq_integral hL.aemeasurable, hmean] at hv
  simpa only [sub_zero] using hv

/-- The finite-grid isometry also records that the integral is square-integrable. -/
theorem IsCylindricalWiener.memLp_two_integral_sq_cylindricalStepIntegral
    (hW : IsCylindricalWiener 𝓕 P W) [IsProbabilityMeasure P]
    {u : Fin (k + 1) → ℝ≥0} (hu : Monotone u)
    (φ : Fin n → testFunctions) (v : Fin k → Fin n → Y) :
    MemLp (cylindricalStepIntegral u φ v ∘ testedWienerPath W) 2 P ∧
      (∫ ω, (cylindricalStepIntegral u φ v (testedWienerPath W ω)) ^ 2 ∂P) =
        cylindricalStepEnergy u φ v :=
  memLp_two_integral_sq_of_centeredGaussian (hW.hasLaw_cylindricalStepIntegral hu φ v)
    (cylindricalStepEnergy_nonneg hu φ v)

/-- The same finite-grid functional applied to the shifted path has its original
law after restriction to any event in the stopped history. -/
theorem IsCylindricalWiener.map_restrict_cylindricalStepIntegral_shiftNoise
    (hW : IsCylindricalWiener 𝓕 P W) [IsProbabilityMeasure P]
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (u : Fin (k + 1) → ℝ≥0) (φ : Fin n → testFunctions) (v : Fin k → Fin n → Y)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    (P.restrict A).map (cylindricalStepIntegral u φ v ∘ testedWienerPath (shiftNoise W τ)) =
      P A • P.map (cylindricalStepIntegral u φ v ∘ testedWienerPath W) := by
  have hm := measurable_cylindricalStepIntegral u φ v
  rw [← Measure.map_map hm (hW.measurable_testedWienerPath_shiftNoise hτ),
    hW.map_restrict_testedWienerPath_shiftNoise hτ hfin hA,
    Measure.map_smul _ hm.aemeasurable, Measure.map_map hm hW.measurable_testedWienerPath]

/-- A finite sum of scalar noise integrals on the intervals `(s i, t i]`.
Repeating an interval permits several spatial tests on the same interval. -/
@[expose] noncomputable def cylindricalIntervalIntegral (s t : Fin n → ℝ≥0)
    (φ : Fin n → testFunctions) (v : Fin n → Y)
    (z : (ℝ≥0 × testFunctions × Y) → ℝ) : ℝ :=
  ∑ i, (z (t i, φ i, v i) - z (s i, φ i, v i))

omit [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] in
/-- Evaluation of a finite interval sum is measurable in the tested path. -/
theorem measurable_cylindricalIntervalIntegral (s t : Fin n → ℝ≥0)
    (φ : Fin n → testFunctions) (v : Fin n → Y) :
    Measurable (cylindricalIntervalIntegral s t φ v) := by
  apply Finset.measurable_sum
  intro i _
  exact (measurable_pi_apply (t i, φ i, v i)).sub (measurable_pi_apply (s i, φ i, v i))

/-- Assign each interval coefficient to exactly the cells between its two endpoints. -/
@[expose] def cylindricalRefinedCoefficients (a b : Fin n → Fin (k + 1)) (v : Fin n → Y)
    (j : Fin k) (i : Fin n) : Y :=
  if a i ≤ j.castSucc ∧ j.castSucc < b i then v i else 0

private theorem sum_sub_between (f : Fin (k + 1) → ℝ) {a b : Fin (k + 1)} (h : a ≤ b) :
    (∑ j : Fin k, if a ≤ j.castSucc ∧ j.castSucc < b
      then f j.succ - f j.castSucc else 0) = f b - f a := by
  let F (j : ℕ) := if hj : j < k + 1 then f ⟨j, hj⟩ else 0
  have hF (j : Fin k) : F (j.val + 1) - F j.val = f j.succ - f j.castSucc := by
    simp only [F, dite_eq_left (Nat.succ_lt_succ j.isLt),
      dite_eq_left (j.isLt.trans (Nat.lt_succ_self k))]
    rfl
  have hfilter : (Finset.range k).filter (fun j => a.val ≤ j ∧ j < b.val) =
      Finset.Ico a.val b.val := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    exact ⟨And.right, fun hj => ⟨hj.2.trans_le (Nat.le_of_lt_succ b.isLt), hj⟩⟩
  calc
    _ = ∑ j : Fin k, if a.val ≤ j.val ∧ j.val < b.val then F (j.val + 1) - F j.val else 0 := by
      simp only [hF, Fin.le_iff_val_le_val, Fin.lt_def, Fin.val_castSucc]
    _ = ∑ j ∈ Finset.range k, if a.val ≤ j ∧ j < b.val then F (j + 1) - F j else 0 :=
      (Finset.sum_range (fun j => if a.val ≤ j ∧ j < b.val then F (j + 1) - F j else 0)).symm
    _ = ∑ j ∈ Finset.Ico a.val b.val, (F (j + 1) - F j) := by
      rw [← Finset.sum_filter, hfilter]
    _ = f b - f a := by
      rw [Finset.sum_Ico_sub (f := F) (Fin.le_iff_val_le_val.mp h)]
      simp only [F, dite_eq_left b.isLt, dite_eq_left a.isLt]

/-- An ordered finite family of intervals admits a common grid. Repeated times
are allowed, with ordered indices also for intervals of length zero. -/
theorem exists_cylindricalInterval_grid {s t : Fin n → ℝ≥0} (hst : ∀ i, s i ≤ t i) :
    ∃ (k : ℕ) (u : Fin (k + 1) → ℝ≥0) (a b : Fin n → Fin (k + 1)),
      Monotone u ∧ (∀ i, a i ≤ b i) ∧ u ∘ a = s ∧ u ∘ b = t := by
  obtain ⟨k, u, hu, _, a, b, ha, hb⟩ := exists_orderedWienerSchedule s t
  refine ⟨k, u, a, fun i => max (a i) (b i), hu, fun _ => le_max_left _ _, ha, ?_⟩
  funext i
  change u (max (a i) (b i)) = t i
  rw [hu.map_max]
  change max ((u ∘ a) i) ((u ∘ b) i) = t i
  rw [ha, hb, max_eq_right (hst i)]

omit mΩ [FiniteDimensional ℝ Y] in
/-- Subdividing the time intervals into a common grid preserves the integral
pathwise. The algebra uses only that the tested path comes from a TestDual
trajectory. -/
theorem cylindricalIntervalIntegral_eq_refinement
    (u : Fin (k + 1) → ℝ≥0) (a b : Fin n → Fin (k + 1))
    (hab : ∀ i, a i ≤ b i) (φ : Fin n → testFunctions) (v : Fin n → Y) :
    cylindricalIntervalIntegral (u ∘ a) (u ∘ b) φ v ∘ testedWienerPath W =
      cylindricalStepIntegral u φ (cylindricalRefinedCoefficients a b v) ∘ testedWienerPath W := by
  funext ω
  let f (i : Fin n) (j : Fin (k + 1)) := testedWienerPath W ω (u j, φ i, v i)
  calc
    _ = ∑ i, (f i (b i) - f i (a i)) := rfl
    _ = ∑ i, ∑ j : Fin k, if a i ≤ j.castSucc ∧ j.castSucc < b i
        then f i j.succ - f i j.castSucc else 0 :=
      Finset.sum_congr rfl fun i _ => (sum_sub_between (f i) (hab i)).symm
    _ = ∑ j : Fin k, ∑ i, if a i ≤ j.castSucc ∧ j.castSucc < b i
        then f i j.succ - f i j.castSucc else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : a i ≤ j.castSucc ∧ j.castSucc < b i
      · simp only [f, cylindricalRefinedCoefficients, ite_eq_left h]
      · simp only [cylindricalRefinedCoefficients, ite_eq_right h, testedWienerPath,
          inner_zero_right, sub_zero]

omit mΩ [FiniteDimensional ℝ Y] in
/-- Evaluating the functional after a finite restart gives the interval sum
over the translated absolute endpoints. -/
theorem cylindricalIntervalIntegral_shiftNoise_of_eq_coe
    {τ : Ω → WithTop ℝ≥0} {ω : Ω} {r : ℝ≥0} (hr : τ ω = (r : WithTop ℝ≥0))
    (s t : Fin n → ℝ≥0) (φ : Fin n → testFunctions) (v : Fin n → Y) :
    cylindricalIntervalIntegral s t φ v (testedWienerPath (shiftNoise W τ) ω) =
      cylindricalIntervalIntegral (fun i => r + s i) (fun i => r + t i)
        φ v (testedWienerPath W ω) := by
  have hshift (p : ℝ≥0) (ψ : testFunctions) :
      shiftNoise W τ ω p ψ = W ω (↑(r + p) : ℝ) ψ - W ω r ψ := by
    unfold shiftNoise
    rw [hr, NNReal.coe_add]
    rfl
  simp only [cylindricalIntervalIntegral, testedWienerPath, hshift, inner_sub_left,
    sub_sub_sub_cancel_right]

omit mΩ [FiniteDimensional ℝ Y] in
/-- The interval integral preserves the frozen zero-path convention at an
infinite restart time. -/
theorem cylindricalIntervalIntegral_shiftNoise_of_eq_top
    {τ : Ω → WithTop ℝ≥0} {ω : Ω} (hω : τ ω = ⊤)
    (s t : Fin n → ℝ≥0) (φ : Fin n → testFunctions) (v : Fin n → Y) :
    cylindricalIntervalIntegral s t φ v (testedWienerPath (shiftNoise W τ) ω) = 0 := by
  have hshift (p : ℝ≥0) : shiftNoise W τ ω p = 0 := by
    unfold shiftNoise
    rw [hω]
  simp only [cylindricalIntervalIntegral, testedWienerPath, hshift, LinearMap.zero_apply,
    inner_zero_left, sub_zero, Finset.sum_const_zero]

/-- The same interval functional realizes the restarted integral under
restriction to any stopped-history event. -/
theorem IsCylindricalWiener.map_restrict_cylindricalIntervalIntegral_shiftNoise
    (hW : IsCylindricalWiener 𝓕 P W) [IsProbabilityMeasure P]
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (s t : Fin n → ℝ≥0) (φ : Fin n → testFunctions) (v : Fin n → Y)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    (P.restrict A).map (cylindricalIntervalIntegral s t φ v ∘ testedWienerPath (shiftNoise W τ)) =
      P A • P.map (cylindricalIntervalIntegral s t φ v ∘ testedWienerPath W) := by
  have hm := measurable_cylindricalIntervalIntegral s t φ v
  rw [← Measure.map_map hm (hW.measurable_testedWienerPath_shiftNoise hτ),
    hW.map_restrict_testedWienerPath_shiftNoise hτ hfin hA,
    Measure.map_smul _ hm.aemeasurable, Measure.map_map hm hW.measurable_testedWienerPath]

/-- The squared time-space energy of the interval sum, accounting for every
pair of overlapping intervals, including coincident intervals. -/
@[expose] noncomputable def cylindricalIntervalEnergy (s t : Fin n → ℝ≥0)
    (φ : Fin n → testFunctions) (v : Fin n → Y) : ℝ :=
  ∑ i, ∑ l, (↑(min (t i) (t l) - max (s i) (s l) : ℝ≥0) : ℝ) *
    ∫ x, inner ℝ ((φ i : Torus2 → ℝ) x • v i) ((φ l : Torus2 → ℝ) x • v l)

private theorem sum_grid_lengths_between (u : Fin (k + 1) → ℝ≥0) (hu : Monotone u)
    (a b : Fin (k + 1)) :
    (∑ j : Fin k, if a ≤ j.castSucc ∧ j.castSucc < b
      then (u j.succ : ℝ) - u j.castSucc else 0) = (↑(u b - u a) : ℝ) := by
  by_cases h : a ≤ b
  · rw [sum_sub_between (fun j => (u j : ℝ)) h, NNReal.coe_sub (hu h)]
  · have hb : b ≤ a := le_of_not_ge h
    rw [tsub_eq_zero_of_le (hu hb), NNReal.coe_zero]
    apply Finset.sum_eq_zero
    intro j _
    exact ite_eq_right (fun hj => h (hj.1.trans hj.2.le))

omit [FiniteDimensional ℝ Y] in
/-- Refining an interval family computes the same energy as the formula using
overlap lengths. Zero-width cells and disjoint intervals contribute zero. -/
theorem cylindricalStepEnergy_eq_intervalEnergy
    (u : Fin (k + 1) → ℝ≥0) (hu : Monotone u) (a b : Fin n → Fin (k + 1))
    (φ : Fin n → testFunctions) (v : Fin n → Y) :
    cylindricalStepEnergy u φ (cylindricalRefinedCoefficients a b v) =
      cylindricalIntervalEnergy (u ∘ a) (u ∘ b) φ v := by
  let A (i : Fin n) (j : Fin k) : Prop := a i ≤ j.castSucc ∧ j.castSucc < b i
  have (i : Fin n) (j : Fin k) : Decidable (A i j) := inferInstanceAs
    (Decidable (a i ≤ j.castSucc ∧ j.castSucc < b i))
  let ψ (i : Fin n) (x : Torus2) := (φ i : Torus2 → ℝ) x • v i
  let ψ' (j : Fin k) (i : Fin n) (x : Torus2) :=
    (φ i : Torus2 → ℝ) x • cylindricalRefinedCoefficients a b v j i
  let J (i l : Fin n) := ∫ x, inner ℝ (ψ i x) (ψ l x)
  have hψ (j : Fin k) (i : Fin n) : Continuous (ψ' j i) := by
    have hφ : ContDiff ℝ (⊤ : ℕ∞) ((φ i : Torus2 → ℝ) ∘ torusProj) := (φ i).property
    exact (continuous_of_continuous_comp_torusProj hφ.continuous).smul continuous_const
  have hint (j : Fin k) (i l : Fin n) :
      Integrable (fun x => inner ℝ (ψ' j i x) (ψ' j l x)) :=
    ((hψ j i).inner (hψ j l)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcoeff (j : Fin k) (i : Fin n) : ψ' j i = if A i j then ψ i else 0 := by
    funext x
    by_cases hi : A i j
    · have hi' : a i ≤ j.castSucc ∧ j.castSucc < b i := hi
      simp only [ψ', cylindricalRefinedCoefficients, ite_eq_left hi', ite_eq_left hi, ψ]
    · have hi' : ¬ (a i ≤ j.castSucc ∧ j.castSucc < b i) := hi
      simp only [ψ', cylindricalRefinedCoefficients, ite_eq_right hi', ite_eq_right hi,
        smul_zero, Pi.zero_apply]
  have hpair (j : Fin k) (i l : Fin n) :
      (∫ x, inner ℝ (ψ' j i x) (ψ' j l x)) = if A i j ∧ A l j then J i l else 0 := by
    by_cases hi : A i j <;> by_cases hl : A l j <;> simp [hcoeff, hi, hl, J]
  have hrow (j : Fin k) :
      (∫ x, ‖∑ i, ψ' j i x‖ ^ 2) = ∑ i, ∑ l, if A i j ∧ A l j then J i l else 0 := calc
    _ = ∫ x, ∑ i, ∑ l, inner ℝ (ψ' j i x) (ψ' j l x) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        dsimp only
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        simp only [inner_sum]
    _ = ∑ i, ∑ l, ∫ x, inner ℝ (ψ' j i x) (ψ' j l x) := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun l _ => hint j i l)]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun l _ => hint j i l)]
    _ = _ := by simp only [hpair]
  change (∑ j : Fin k, ((u j.succ : ℝ) - u j.castSucc) * ∫ x, ‖∑ i, ψ' j i x‖ ^ 2) =
    ∑ i, ∑ l, (↑(min (u (b i)) (u (b l)) - max (u (a i)) (u (a l)) : ℝ≥0) : ℝ) * J i l
  simp only [hrow, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  have heq (j : Fin k) :
      A i j ∧ A l j ↔ max (a i) (a l) ≤ j.castSucc ∧ j.castSucc < min (b i) (b l) := by
    simp only [A, max_le_iff, lt_min_iff]
    tauto
  calc
    _ = ∑ j : Fin k, (if max (a i) (a l) ≤ j.castSucc ∧ j.castSucc < min (b i) (b l)
        then (u j.succ : ℝ) - u j.castSucc else 0) * J i l := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : A i j ∧ A l j
      · simp only [ite_eq_left hj, ite_eq_left ((heq j).mp hj)]
      · simp only [ite_eq_right hj, ite_eq_right (fun h => hj ((heq j).mpr h)), mul_zero, zero_mul]
    _ = (∑ j : Fin k, if max (a i) (a l) ≤ j.castSucc ∧ j.castSucc < min (b i) (b l)
        then (u j.succ : ℝ) - u j.castSucc else 0) * J i l := by rw [Finset.sum_mul]
    _ = _ := by rw [sum_grid_lengths_between u hu, hu.map_min, hu.map_max]

omit [FiniteDimensional ℝ Y] in
/-- The overlap energy is nonnegative for every family of ordered intervals. -/
theorem cylindricalIntervalEnergy_nonneg {s t : Fin n → ℝ≥0} (hst : ∀ i, s i ≤ t i)
    (φ : Fin n → testFunctions) (v : Fin n → Y) :
    0 ≤ cylindricalIntervalEnergy s t φ v := by
  obtain ⟨k, u, a, b, hu, _, ha, hb⟩ := exists_cylindricalInterval_grid hst
  rw [← ha, ← hb, ← cylindricalStepEnergy_eq_intervalEnergy u hu a b φ v]
  exact cylindricalStepEnergy_nonneg hu φ (cylindricalRefinedCoefficients a b v)

/-- Arbitrary finite interval sums are centered Gaussian. Their variance is
given by the overlap lengths and the spatial pairings. -/
theorem IsCylindricalWiener.hasLaw_cylindricalIntervalIntegral
    (hW : IsCylindricalWiener 𝓕 P W) [IsProbabilityMeasure P]
    {s t : Fin n → ℝ≥0} (hst : ∀ i, s i ≤ t i)
    (φ : Fin n → testFunctions) (v : Fin n → Y) :
    HasLaw (cylindricalIntervalIntegral s t φ v ∘ testedWienerPath W)
      (gaussianReal 0 (Real.toNNReal (cylindricalIntervalEnergy s t φ v))) P := by
  obtain ⟨k, u, a, b, hu, hab, ha, hb⟩ := exists_cylindricalInterval_grid hst
  rw [← ha, ← hb, cylindricalIntervalIntegral_eq_refinement u a b hab,
    ← cylindricalStepEnergy_eq_intervalEnergy u hu a b φ v]
  exact hW.hasLaw_cylindricalStepIntegral hu φ (cylindricalRefinedCoefficients a b v)

/-- The interval sum is square-integrable and its second moment is the
overlap energy. -/
theorem IsCylindricalWiener.memLp_two_integral_sq_cylindricalIntervalIntegral
    (hW : IsCylindricalWiener 𝓕 P W) [IsProbabilityMeasure P]
    {s t : Fin n → ℝ≥0} (hst : ∀ i, s i ≤ t i)
    (φ : Fin n → testFunctions) (v : Fin n → Y) :
    MemLp (cylindricalIntervalIntegral s t φ v ∘ testedWienerPath W) 2 P ∧
      (∫ ω, (cylindricalIntervalIntegral s t φ v (testedWienerPath W ω)) ^ 2 ∂P) =
        cylindricalIntervalEnergy s t φ v :=
  memLp_two_integral_sq_of_centeredGaussian (hW.hasLaw_cylindricalIntervalIntegral hst φ v)
    (cylindricalIntervalEnergy_nonneg hst φ v)

end YangMillsGlobal
