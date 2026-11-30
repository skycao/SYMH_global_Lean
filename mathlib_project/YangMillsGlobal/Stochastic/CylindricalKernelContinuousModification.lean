/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalKernelChaining

import Mathlib.MeasureTheory.Function.Floor

/-!
# Simultaneous continuous versions on a finite-dimensional box

Nearby dyadic pairs control both successive approximations and the modulus
of continuity. The box argument uses a moment order large enough to sum
the probabilities for all pairs at each level.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

private abbrev Box (d : ℕ) := Fin d → unitInterval
private abbrev BoxGrid (d n : ℕ) := Fin d → Fin (2 ^ n + 1)

private noncomputable def boxGridIndex {d : ℕ} (n : ℕ) (x : Box d) : BoxGrid d n :=
  fun j => ⟨⌊(2 : ℝ) ^ n * (x j : ℝ)⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (by
    push_cast
    exact mul_le_of_le_one_right (by positivity) (x j).2.2))⟩

private theorem measurable_boxGridIndex {d : ℕ} (n : ℕ) : Measurable (boxGridIndex (d := d) n) := by
  apply measurable_pi_iff.2
  intro j
  let g (k : ℕ) : Fin (2 ^ n + 1) := ⟨min k (2 ^ n), Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hf : Measurable (fun x : Box d => ⌊(2 : ℝ) ^ n * (x j : ℝ)⌋₊) :=
    Nat.measurable_floor.comp
      (continuous_const.mul (continuous_subtype_val.comp (continuous_apply j))).measurable
  convert (measurable_of_countable g).comp hf using 1
  funext x
  exact Fin.ext (min_eq_left (Nat.le_of_lt_succ (boxGridIndex n x j).isLt)).symm

private noncomputable def boxLower {d : ℕ} (n : ℕ) (x : Box d) : Box d :=
  dyadicBoxPoint n (boxGridIndex n x)

private theorem dist_boxLower_le {d : ℕ} (n : ℕ) (x : Box d) :
    dist (boxLower n x) x ≤ (2 : ℝ)⁻¹ ^ n := by
  apply (dist_pi_le_iff (by positivity)).2
  intro j
  let a := (2 : ℝ) ^ n
  let u := (x j : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  let z := ⌊a * u⌋₊
  have hlo : (z : ℝ) ≤ a * u := Nat.floor_le (mul_nonneg ha.le (x j).2.1)
  have hhi : a * u < (z : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [Subtype.dist_eq, Real.dist_eq]
  change |(z : ℝ) / a - u| ≤ (2 : ℝ)⁻¹ ^ n
  have hzu : (z : ℝ) / a ≤ u := (div_le_iff₀ ha).2 (by simpa only [mul_comm] using hlo)
  rw [abs_of_nonpos (sub_nonpos.2 hzu), neg_sub, inv_pow, ← one_div]
  change u - (z : ℝ) / a ≤ 1 / a
  apply (le_div_iff₀ ha).2
  rw [sub_mul, div_mul_cancel₀ _ ha.ne']
  linarith only [hhi, mul_comm u a]

private def boxGridDouble {d : ℕ} (n : ℕ) (i : BoxGrid d n) : BoxGrid d (n + 1) :=
  fun j => ⟨2 * (i j : ℕ), by
    rw [pow_succ']
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (i j).isLt))⟩

private theorem dyadicBoxPoint_double {d : ℕ} (n : ℕ) (i : BoxGrid d n) :
    dyadicBoxPoint (n + 1) (boxGridDouble n i) = dyadicBoxPoint n i := by
  funext j
  apply Subtype.ext
  change ((2 * (i j : ℕ) : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = _
  rw [Nat.cast_mul, Nat.cast_ofNat, pow_succ']
  exact mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)

private theorem dist_boxLower_succ_le {d : ℕ} (n : ℕ) (x : Box d) :
    dist (boxLower n x) (boxLower (n + 1) x) ≤ 3 * (2 : ℝ)⁻¹ ^ (n + 1) := by
  have h₀ := dist_boxLower_le n x
  have h₁ := dist_boxLower_le (n + 1) x
  rw [pow_succ] at h₁ ⊢
  calc
    _ ≤ dist (boxLower n x) x + dist x (boxLower (n + 1) x) := dist_triangle _ _ _
    _ ≤ _ := by rw [dist_comm x (boxLower (n + 1) x)]; linarith

private theorem dist_boxLower_le_of_dist_lt {d : ℕ} (n : ℕ) {x y : Box d}
    (hxy : dist x y < (2 : ℝ)⁻¹ ^ n) :
    dist (boxLower n x) (boxLower n y) ≤ 3 * (2 : ℝ)⁻¹ ^ n := by
  linarith only [dist_triangle (boxLower n x) x (boxLower n y),
    dist_triangle x y (boxLower n y), dist_boxLower_le n x, dist_boxLower_le n y,
    dist_comm y (boxLower n y), hxy]

private noncomputable def boxLowerLimit {d : ℕ} {E : Type*} [TopologicalSpace E] [Nonempty E]
    (f : Box d → E) (x : Box d) : E := limUnder atTop (fun n => f (boxLower n x))

private theorem continuous_boxLowerLimit_and_tendsto {d : ℕ} {E : Type*}
    [MetricSpace E] [CompleteSpace E] [Nonempty E]
    (f : Box d → E) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) (N : ℕ)
    (hgrid : ∀ n ≥ N, ∀ (i j : BoxGrid d n),
      dist (dyadicBoxPoint n i) (dyadicBoxPoint n j) ≤ 3 * (2 : ℝ)⁻¹ ^ n →
        dist (f (dyadicBoxPoint n i)) (f (dyadicBoxPoint n j)) ≤ ρ ^ n) :
    Continuous (boxLowerLimit f) ∧
      ∀ x, Tendsto (fun n => f (boxLower n x)) atTop (𝓝 (boxLowerLimit f x)) := by
  let C := ρ ^ (N + 1)
  let g (x : Box d) (n : ℕ) := f (boxLower (n + N) x)
  have hstep (x : Box d) (n : ℕ) : dist (g x n) (g x (n + 1)) ≤ C * ρ ^ n := by
    have hn : N ≤ n + N + 1 := by omega
    have he : n + 1 + N = n + N + 1 := by omega
    have he' : n + N + 1 = N + 1 + n := by omega
    let i := boxGridDouble (n + N) (boxGridIndex (n + N) x)
    let j := boxGridIndex (n + N + 1) x
    have hcoarse : dyadicBoxPoint (n + N + 1) i = boxLower (n + N) x :=
      dyadicBoxPoint_double _ _
    have hd := hgrid (n + N + 1) hn i j (by rw [hcoarse]; exact dist_boxLower_succ_le _ _)
    rw [hcoarse] at hd
    simp only [g, he]
    calc
      _ ≤ ρ ^ (n + N + 1) := hd
      _ = _ := by dsimp only [C]; rw [← pow_add, he']
  have hlim (x : Box d) : Tendsto (g x) atTop (𝓝 (boxLowerLimit f x)) := by
    have h := (cauchySeq_of_le_geometric ρ C hρ₁ (hstep x)).tendsto_limUnder
    have ht : Tendsto (fun n => f (boxLower n x)) atTop (𝓝 (limUnder atTop (g x))) :=
      (tendsto_add_atTop_iff_nat N).1 h
    simpa only [boxLowerLimit, ht.limUnder_eq] using h
  refine ⟨?_, fun x => (tendsto_add_atTop_iff_nat N).1 (hlim x)⟩
  apply UniformContinuous.continuous
  refine Metric.uniformContinuous_iff.2 (fun ε hε => ?_)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ₁
  let e (n : ℕ) := C * ρ ^ n / (1 - ρ)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e, mul_zero, zero_div] using (tendsto_const_nhds.mul hpow).div_const (1 - ρ)
  have hp : Tendsto (fun n : ℕ => ρ ^ (n + N)) atTop (𝓝 0) :=
    hpow.comp (tendsto_add_atTop_nat N)
  have hsum : Tendsto (fun n : ℕ => e n + ρ ^ (n + N) + e n) atTop (𝓝 0) := by
    simpa only [zero_add] using (he.add hp).add he
  obtain ⟨n, hn⟩ := (hsum.eventually (gt_mem_nhds hε)).exists
  refine ⟨(2 : ℝ)⁻¹ ^ (n + N), by positivity, fun x y hxy => ?_⟩
  have hb (x : Box d) : dist (g x n) (boxLowerLimit f x) ≤ e n :=
    dist_le_of_le_geometric_of_tendsto ρ C hρ₁ (hstep x) (hlim x) n
  have hd : dist (g x n) (g y n) ≤ ρ ^ (n + N) :=
    hgrid (n + N) (by omega) _ _ (dist_boxLower_le_of_dist_lt _ hxy)
  calc
    _ ≤ dist (boxLowerLimit f x) (g x n) + dist (g x n) (g y n) +
        dist (g y n) (boxLowerLimit f y) := by
      linarith [dist_triangle (boxLowerLimit f x) (g x n) (boxLowerLimit f y),
        dist_triangle (g x n) (g y n) (boxLowerLimit f y)]
    _ ≤ _ := add_le_add (add_le_add (by simpa only [dist_comm] using hb x) hd) (hb y)
    _ < ε := hn

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace E]
  {P : Measure Ω} {p q : ℝ} {M : ℝ≥0}

private theorem ofReal_invTwo_pow (n : ℕ) :
    ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) = (2 : ℝ≥0∞)⁻¹ ^ n := by
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat]

private theorem ennreal_pow_rpow (a : ℝ≥0∞) (n : ℕ) (r : ℝ) :
    (a ^ n) ^ r = (a ^ r) ^ n := by
  rw [← ENNReal.rpow_natCast_mul, mul_comm (n : ℝ), ENNReal.rpow_mul_natCast]

private def boxIncrementEvent {d : ℕ} (X : Box d → Ω → E) (n : ℕ) (ε : ℝ≥0∞) : Set Ω :=
  ⋃ i : BoxGrid d n × BoxGrid d n,
    {ω | dist (dyadicBoxPoint n i.1) (dyadicBoxPoint n i.2) ≤ 3 * (2 : ℝ)⁻¹ ^ n ∧
      ε < edist (X (dyadicBoxPoint n i.1) ω) (X (dyadicBoxPoint n i.2) ω)}

private theorem measurableSet_boxIncrementEvent {d : ℕ} {X : Box d → Ω → E}
    (hX : IsKolmogorovProcess X P p q M) (n : ℕ) (ε : ℝ≥0∞) :
    MeasurableSet (boxIncrementEvent X n ε) := by
  classical
  apply MeasurableSet.iUnion
  intro i
  by_cases hi : dist (dyadicBoxPoint n i.1) (dyadicBoxPoint n i.2) ≤ 3 * (2 : ℝ)⁻¹ ^ n
  · simp only [hi, true_and]
    exact measurableSet_lt measurable_const hX.measurable_edist
  · simp only [hi, false_and, ofPred_false, MeasurableSet.empty]

private theorem boxGrid_card_pairs_le (d n : ℕ) :
    Fintype.card (BoxGrid d n × BoxGrid d n) ≤ ((2 : ℕ) ^ (2 * d)) ^ (n + 1) := by
  simp only [BoxGrid, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [← pow_add, show d + d = 2 * d by omega, ← pow_mul, Nat.mul_comm (2 * d),
    pow_mul (2 : ℕ) (n + 1) (2 * d)]
  apply pow_le_pow_left'
  rw [pow_succ]
  have : 1 ≤ (2 : ℕ) ^ n := one_le_pow₀ (by norm_num)
  omega

/-- On dyadic grids, the maximum over pairs within three mesh widths is
eventually bounded by a geometric sequence on a single full-measure set. -/
private theorem exists_ae_eventually_box_increment_le {d : ℕ} {X : Box d → Ω → E}
    (hX : IsKolmogorovProcess X P p q M) (hq : 2 * (d : ℝ) < q) :
    ∃ ρ : ℝ≥0∞, 0 < ρ ∧ ρ < 1 ∧
      ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ boxIncrementEvent X n (ρ ^ n) := by
  let b := (q - 2 * (d : ℝ)) / 2
  let ρ := (2 : ℝ≥0∞) ^ (-b / p)
  let c := (2 : ℝ≥0∞) ^ (2 * d : ℕ)
  let u := (2 : ℝ≥0∞) ^ (b - q)
  let K := (M : ℝ≥0∞) * (3 : ℝ≥0∞) ^ q
  have hb : 0 < b := by dsimp [b]; linarith
  have hρ : 0 < ρ := ENNReal.rpow_pos (by norm_num) (by simp)
  have hρ₁ : ρ < 1 := ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (neg_lt_zero.2 hb) hX.p_pos)
  have hρt : ρ ≠ ∞ := (hρ₁.trans ENNReal.one_lt_top).ne
  have hρp : ρ ^ p = (2 : ℝ≥0∞) ^ (-b) := by
    dsimp only [ρ]
    rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hX.p_pos.ne']
  have hcu : c * u < 1 := by
    dsimp only [c, u]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_add _ _ (by norm_num) (by simp)]
    apply ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    push_cast
    dsimp only [b]
    linarith
  have hpair (n : ℕ) (i : BoxGrid d n × BoxGrid d n) :
      P {ω | dist (dyadicBoxPoint n i.1) (dyadicBoxPoint n i.2) ≤ 3 * (2 : ℝ)⁻¹ ^ n ∧
        ρ ^ n < edist (X (dyadicBoxPoint n i.1) ω) (X (dyadicBoxPoint n i.2) ω)} ≤ K * u ^ n := by
    let s := dyadicBoxPoint n i.1
    let t := dyadicBoxPoint n i.2
    by_cases hd : dist s t ≤ 3 * (2 : ℝ)⁻¹ ^ n
    · change P {ω | dist s t ≤ 3 * (2 : ℝ)⁻¹ ^ n ∧ ρ ^ n < edist (X s ω) (X t ω)} ≤ _
      simp only [hd, true_and]
      have hd' : edist s t ≤ 3 * (2 : ℝ≥0∞)⁻¹ ^ n := by
        rw [edist_dist]
        convert ENNReal.ofReal_le_ofReal hd using 1
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ofReal_invTwo_pow]
      have hn : (ρ ^ n) ^ p ≠ 0 := (ENNReal.rpow_pos
        (pos_iff_ne_zero.2 (pow_ne_zero n hρ.ne')) (ENNReal.pow_ne_top hρt)).ne'
      have hnt : (ρ ^ n) ^ p ≠ ∞ :=
        (ENNReal.rpow_lt_top_of_nonneg hX.p_pos.le (ENNReal.pow_ne_top hρt)).ne
      calc
        _ ≤ P {ω | (ρ ^ n) ^ p ≤ edist (X s ω) (X t ω) ^ p} :=
          measure_mono fun ω h => ENNReal.rpow_le_rpow (le_of_lt h) hX.p_pos.le
        _ ≤ (∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P) / ((ρ ^ n) ^ p) :=
          meas_ge_le_lintegral_div (hX.measurable_edist.pow_const p).aemeasurable hn hnt
        _ ≤ ((M : ℝ≥0∞) * (3 * (2 : ℝ≥0∞)⁻¹ ^ n) ^ q) / ((ρ ^ n) ^ p) :=
          ENNReal.div_le_div_right ((hX.kolmogorovCondition s t).trans
            (mul_le_mul_right (ENNReal.rpow_le_rpow hd' hX.q_pos.le) _)) _
        _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hX.q_pos.le, ennreal_pow_rpow,
            ennreal_pow_rpow ρ, hρp, div_eq_mul_inv, ENNReal.inv_pow,
            ENNReal.inv_rpow, ← ENNReal.rpow_neg, ← ENNReal.rpow_neg, neg_neg,
            ← mul_assoc (M : ℝ≥0∞), mul_assoc ((M : ℝ≥0∞) * (3 : ℝ≥0∞) ^ q), ← mul_pow]
          dsimp only [K, u]
          rw [← ENNReal.rpow_add _ _ (by norm_num) (by simp), sub_eq_add_neg, add_comm (-q) b]
    · change P {ω | dist s t ≤ 3 * (2 : ℝ)⁻¹ ^ n ∧ ρ ^ n < edist (X s ω) (X t ω)} ≤ _
      simp only [hd, false_and, ofPred_false, measure_empty, zero_le]
  have hmass (n : ℕ) : P (boxIncrementEvent X n (ρ ^ n)) ≤ (K * c) * (c * u) ^ n := by
    unfold boxIncrementEvent
    calc
      _ ≤ ∑' i : BoxGrid d n × BoxGrid d n, P
          {ω | dist (dyadicBoxPoint n i.1) (dyadicBoxPoint n i.2) ≤ 3 * (2 : ℝ)⁻¹ ^ n ∧
            ρ ^ n < edist (X (dyadicBoxPoint n i.1) ω) (X (dyadicBoxPoint n i.2) ω)} :=
        measure_iUnion_le _
      _ ≤ ∑' _ : BoxGrid d n × BoxGrid d n, K * u ^ n := tsum_le_tsum (hpair n)
      _ = ↑(Fintype.card (BoxGrid d n × BoxGrid d n)) * (K * u ^ n) := by
        simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ c ^ (n + 1) * (K * u ^ n) := by
        apply mul_le_mul_left _ _
        dsimp only [c]
        exact_mod_cast boxGrid_card_pairs_le d n
      _ = _ := by rw [pow_succ', mul_pow]; ac_rfl
  have hK : K * c ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_lt_top_of_nonneg hX.q_pos.le (by simp)).ne)
    (ENNReal.pow_ne_top (by simp))
  have hsum : (∑' n, P (boxIncrementEvent X n (ρ ^ n))) ≠ ∞ := by
    apply ne_of_lt ((tsum_le_tsum hmass).trans_lt ?_)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top hK.lt_top (tsum_geometric_lt_top.2 hcu)
  exact ⟨ρ, hρ, hρ₁, ae_eventually_notMem hsum⟩


private theorem tendstoInMeasure_boxLower {d : ℕ} {X : Box d → Ω → E}
    (hX : IsKolmogorovProcess X P p q M) (x : Box d) :
    TendstoInMeasure P (fun n => X (boxLower n x)) atTop (X x) := by
  apply tendstoInMeasure_of_ne_top
  intro ε hε hεtop
  let r := (2 : ℝ≥0∞)⁻¹ ^ q
  let c : ℝ≥0∞ := (M : ℝ≥0∞) / (ε ^ p)
  have hpow : ε ^ p ≠ 0 := (ENNReal.rpow_pos hε hεtop).ne'
  have hpowt : ε ^ p ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg hX.p_pos.le hεtop).ne
  have hct : c ≠ ∞ := ENNReal.div_ne_top ENNReal.coe_ne_top hpow
  have hr : r < 1 := ENNReal.rpow_lt_one (ENNReal.inv_lt_one.2 (by norm_num)) hX.q_pos
  have hbound (n : ℕ) :
      P {ω | ε ≤ edist (X (boxLower n x) ω) (X x ω)} ≤ c * r ^ n := by
    let D (ω : Ω) := edist (X (boxLower n x) ω) (X x ω)
    have hm : Measurable (fun ω => D ω ^ p) := hX.measurable_edist.pow_const p
    have hdist : edist (boxLower n x) x ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
      rw [edist_dist, ← ofReal_invTwo_pow]
      exact ENNReal.ofReal_le_ofReal (dist_boxLower_le n x)
    change P {ω | ε ≤ D ω} ≤ _
    calc
      _ ≤ P {ω | ε ^ p ≤ D ω ^ p} :=
        measure_mono fun ω h => ENNReal.rpow_le_rpow h hX.p_pos.le
      _ ≤ (∫⁻ ω, D ω ^ p ∂P) / (ε ^ p) := meas_ge_le_lintegral_div hm.aemeasurable hpow hpowt
      _ ≤ ((M : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ n) ^ q) / (ε ^ p) :=
        ENNReal.div_le_div_right ((hX.kolmogorovCondition _ _).trans
          (mul_le_mul_right (ENNReal.rpow_le_rpow hdist hX.q_pos.le) _)) _
      _ = _ := by
        dsimp only [c, r]
        rw [ennreal_pow_rpow, div_eq_mul_inv, div_eq_mul_inv]
        ac_rfl
  have htend : Tendsto (fun n : ℕ => c * r ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr)
        (Or.inr hct) : Tendsto (fun n : ℕ => c * r ^ n) atTop (𝓝 (c * 0)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
    (fun _ => zero_le) hbound

/-- On a finite-dimensional unit box, the Kolmogorov moment condition with
an exponent greater than twice the dimension yields a continuous jointly
measurable modification. The proof uses all nearby pairs in each grid. -/
theorem exists_continuous_modification_unitBox {d : ℕ} {X : (Fin d → unitInterval) → Ω → E}
    [CompleteSpace E] [Zero E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [IsFiniteMeasure P] (hX : IsKolmogorovProcess X P p q M) (hq : 2 * (d : ℝ) < q) :
    ∃ V : (Fin d → unitInterval) × Ω → E, Measurable V ∧
      (∀ ω, Continuous (fun x => V (x, ω))) ∧
      ∀ x, (fun ω => V (x, ω)) =ᵐ[P] X x := by
  obtain ⟨ρ, hρ, hρ₁, hcontrol⟩ := exists_ae_eventually_box_increment_le hX hq
  let G : Set Ω := ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), (boxIncrementEvent X n (ρ ^ n))ᶜ
  have hG : MeasurableSet G :=
    MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
      MeasurableSet.iInter fun _ => (measurableSet_boxIncrementEvent hX n (ρ ^ n)).compl
  have hG_iff (ω : Ω) : ω ∈ G ↔
      ∃ N : ℕ, ∀ n ≥ N, ω ∉ boxIncrementEvent X n (ρ ^ n) := by
    simp only [G, mem_iUnion, mem_iInter, mem_compl_iff]
  have hGa : ∀ᵐ ω ∂P, ω ∈ G := hcontrol.mono fun ω hω =>
    (hG_iff ω).2 (eventually_atTop.1 hω)
  let V : Box d × Ω → E :=
    (Prod.snd ⁻¹' G).indicator (fun z => boxLowerLimit (fun s => X s z.2) z.1)
  have hv (ω : Ω) (hw : ω ∈ G) (x : Box d) :
      V (x, ω) = boxLowerLimit (fun s => X s ω) x :=
    indicator_of_mem (show (x, ω) ∈ Prod.snd ⁻¹' G from hw) _
  have hlim (ω : Ω) (hw : ω ∈ G) :
      Continuous (fun x => V (x, ω)) ∧
        ∀ x, Tendsto (fun n => X (boxLower n x) ω) atTop (𝓝 (V (x, ω))) := by
    obtain ⟨N, hN⟩ := (hG_iff ω).1 hw
    have hρt : ρ ≠ ∞ := (hρ₁.trans ENNReal.one_lt_top).ne
    have hρr : ρ.toReal < 1 := by
      simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal hρt (by simp)).2 hρ₁
    have hR (n : ℕ) (hn : N ≤ n) (i j : BoxGrid d n)
        (hd : dist (dyadicBoxPoint n i) (dyadicBoxPoint n j) ≤ 3 * (2 : ℝ)⁻¹ ^ n) :
        dist (X (dyadicBoxPoint n i) ω) (X (dyadicBoxPoint n j) ω) ≤ ρ.toReal ^ n := by
      have h : edist (X (dyadicBoxPoint n i) ω) (X (dyadicBoxPoint n j) ω) ≤ ρ ^ n :=
        le_of_not_gt fun hlt => hN n hn (mem_iUnion.2 ⟨(i, j), hd, hlt⟩)
      have hi := ENNReal.toReal_mono (ENNReal.pow_ne_top hρt) h
      simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg, ENNReal.toReal_pow] using hi
    simpa only [hv ω hw] using (continuous_boxLowerLimit_and_tendsto (fun t => X t ω)
      (ENNReal.toReal_pos hρ.ne' hρt) hρr N hR)
  refine ⟨V, ?_, ?_, ?_⟩
  · have hA (n : ℕ) : Measurable (fun z : Box d × Ω => X (boxLower n z.1) z.2) := by
      have hm : Measurable (fun z : BoxGrid d n × Ω => X (dyadicBoxPoint n z.1) z.2) :=
        measurable_from_prod_countable_right fun i => hX.measurable (dyadicBoxPoint n i)
      exact hm.comp (((measurable_boxGridIndex n).comp measurable_fst).prodMk measurable_snd)
    exact (StronglyMeasurable.limUnder (l := atTop)
      (fun n => (hA n).stronglyMeasurable)).measurable.indicator (hG.preimage measurable_snd)
  · intro ω
    by_cases hw : ω ∈ G
    · exact (hlim ω hw).1
    · have hzero : (fun x => V (x, ω)) = fun _ => 0 :=
        funext fun x => indicator_of_notMem (show (x, ω) ∉ Prod.snd ⁻¹' G from hw) _
      rw [hzero]
      exact continuous_const
  · intro x
    apply tendstoInMeasure_ae_unique ?_ (tendstoInMeasure_boxLower hX x)
    exact tendstoInMeasure_of_tendsto_ae
      (fun n => (hX.measurable (boxLower n x)).stronglyMeasurable.aestronglyMeasurable)
      (hGa.mono fun ω hw => (hlim ω hw).2 x)

/-- Continuous versions that agree almost everywhere at each parameter
agree simultaneously at all parameters on a single full-measure set. -/
theorem ae_eq_all_unitBox_of_continuous {d : ℕ} {X V : (Fin d → unitInterval) → Ω → E}
    (hX : ∀ᵐ ω ∂P, Continuous (fun x => X x ω))
    (hV : ∀ᵐ ω ∂P, Continuous (fun x => V x ω))
    (he : ∀ x, X x =ᵐ[P] V x) :
    ∀ᵐ ω ∂P, ∀ x, X x ω = V x ω := by
  have hgrid : ∀ᵐ ω ∂P, ∀ n (i : BoxGrid d n), X (dyadicBoxPoint n i) ω =
      V (dyadicBoxPoint n i) ω :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun i => he (dyadicBoxPoint n i)
  filter_upwards [hX, hV, hgrid] with ω hx hv hg x
  have hc : IsClosed {x | X x ω = V x ω} := isClosed_eq hx hv
  apply closure_minimal _ hc (denseRange_dyadicBoxPoint d x)
  rintro _ ⟨⟨n, i⟩, rfl⟩
  exact hg n i


variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Y}

/-- The actual vector cylindrical integrals satisfy the Kolmogorov
condition with exponent `γ * p` when their deterministic row covariance
distance is Hölder with exponent `γ`. -/
theorem IsCylindricalWiener.exists_isKolmogorovProcess_cylindricalVectorIntegral_of_rowBound
    {μ : Measure Ω} [IsProbabilityMeasure μ] [MeasurableSpace Y] [BorelSpace Y]
    (hW : IsCylindricalWiener 𝓕 μ W) {A : Type*} [PseudoMetricSpace A]
    (F : A → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    {γ C : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C)
    (hrow : ∀ x y, Real.sqrt (∑ j, ‖F x j - F y j‖ ^ 2) ≤ C * dist x y ^ γ)
    {r : ℝ} (hr : 2 ≤ r) :
    ∃ K : ℝ≥0, IsKolmogorovProcess (fun x => hW.cylindricalVectorIntegral (F x)) μ r (γ * r) K := by
  let B := ENNReal.ofReal (Real.sqrt (r + 2) * C)
  let K := (B ^ r).toNNReal
  have hr₀ : 0 < r := by linarith
  have hBt : B ^ r ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg hr₀.le ENNReal.ofReal_ne_top).ne
  refine ⟨K, IsKolmogorovProcess.mk_of_secondCountableTopology
    (fun x => (hW.stronglyMeasurable_cylindricalVectorIntegral (F x)).measurable)
    (fun x y => ?_) hr₀ (mul_pos hγ hr₀)⟩
  let D := fun ω => hW.cylindricalVectorIntegral (F x) ω - hW.cylindricalVectorIntegral (F y) ω
  have hd : AEStronglyMeasurable D μ :=
    ((hW.stronglyMeasurable_cylindricalVectorIntegral (F x)).sub
      (hW.stronglyMeasurable_cylindricalVectorIntegral (F y))).aestronglyMeasurable
  have h := hW.eLpNorm_sub_cylindricalVectorIntegral_le_of_rowBound (F x) (F y) hr (hrow x y)
  change eLpNorm D (ENNReal.ofReal r) μ ≤ _ at h
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.2 hr₀)
    ENNReal.ofReal_ne_top hd, ENNReal.toReal_ofReal hr₀.le, one_div] at h
  have hMoment : (∫⁻ ω, ‖D ω‖ₑ ^ r ∂μ) ≤
      ENNReal.ofReal (Real.sqrt (r + 2) * (C * dist x y ^ γ)) ^ r := by
    simpa only [ENNReal.rpow_inv_rpow hr₀.ne'] using ENNReal.rpow_le_rpow h hr₀.le
  simp only [edist_eq_enorm_sub]
  change (∫⁻ ω, ‖D ω‖ₑ ^ r ∂μ) ≤ (K : ℝ≥0∞) * edist x y ^ (γ * r)
  refine hMoment.trans_eq ?_
  rw [← mul_assoc, ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hγ.le, ← edist_dist,
    ENNReal.mul_rpow_of_nonneg _ _ hr₀.le, ← ENNReal.rpow_mul]
  change B ^ r * edist x y ^ (γ * r) = (↑((B ^ r).toNNReal) : ℝ≥0∞) * _
  rw [ENNReal.coe_toNNReal hBt]

/-- A deterministic Hölder bound on the covariance distance of the actual
cylindrical rows gives one jointly measurable vector version continuous
in all box coordinates. The identity is almost everywhere at each fixed
parameter, with continuous paths for all samples of the chosen version. -/
theorem IsCylindricalWiener.exists_continuous_modification_unitBox_cylindricalVectorIntegral
    {μ : Measure Ω} [IsProbabilityMeasure μ] [MeasurableSpace Y] [BorelSpace Y]
    (hW : IsCylindricalWiener 𝓕 μ W) (d : ℕ)
    (F : (Fin d → unitInterval) → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    {γ C : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C)
    (hrow : ∀ x y, Real.sqrt (∑ j, ‖F x j - F y j‖ ^ 2) ≤ C * dist x y ^ γ) :
    ∃ V : (Fin d → unitInterval) × Ω → Y, Measurable V ∧
      (∀ ω, Continuous (fun x => V (x, ω))) ∧
      ∀ x, (fun ω => V (x, ω)) =ᵐ[μ] hW.cylindricalVectorIntegral (F x) := by
  let r := 2 + (2 * (d : ℝ)) / γ
  have hr : 2 ≤ r := le_add_of_nonneg_right (by positivity)
  have hd : 2 * (d : ℝ) < γ * r := by
    dsimp only [r]
    have he : γ * ((2 * (d : ℝ)) / γ) = 2 * (d : ℝ) := by field_simp
    rw [mul_add, he]
    linarith
  obtain ⟨K, hX⟩ :=
    hW.exists_isKolmogorovProcess_cylindricalVectorIntegral_of_rowBound F hγ hC hrow hr
  let _ : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  exact exists_continuous_modification_unitBox hX hd


end YangMillsGlobal
