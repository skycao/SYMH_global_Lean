module

public import YangMillsGlobal.Stochastic.CylindricalKernelRegularity
public import Mathlib.Topology.UnitInterval

import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Continuous modifications of cylindrical integrals

The Kolmogorov increment bound controls every adjacent pair in a fine
dyadic mesh on almost every sample. The dyadic limits give a jointly
measurable continuous modification on a compact real interval.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

/-- The grid point `j / 2^n` in the closed unit interval. -/
@[expose] noncomputable def dyadicTime (n j : ℕ) (hj : j ≤ 2 ^ n) : unitInterval :=
  ⟨(j : ℝ) / (2 : ℝ) ^ n, by
    refine ⟨by positivity, (div_le_one₀ (by positivity)).2 ?_⟩
    exact_mod_cast hj⟩

/-- The distance between adjacent grid points at level `n`. -/
theorem edist_dyadicTime_succ (n j : ℕ) (hj : j < 2 ^ n) :
    edist (dyadicTime n j hj.le) (dyadicTime n (j + 1) (Nat.succ_le_of_lt hj)) =
      (2 : ℝ≥0∞)⁻¹ ^ n := by
  rw [Subtype.edist_eq, edist_dist, Real.dist_eq]
  change ENNReal.ofReal |(j : ℝ) / (2 : ℝ) ^ n - ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n| = _
  rw [← sub_div, Nat.cast_add, Nat.cast_one, show (j : ℝ) - (j + 1) = -1 by ring, abs_div]
  rw [abs_neg, abs_one, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ n)]
  rw [one_div, ← inv_pow, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [PseudoEMetricSpace E]
  {P : Measure Ω} {X : unitInterval → Ω → E} {p q : ℝ} {M : ℝ≥0}

/-- The samples with an adjacent dyadic increment strictly above the threshold. -/
@[expose] def dyadicIncrementEvent (X : unitInterval → Ω → E) (n : ℕ) (ε : ℝ≥0∞) : Set Ω :=
  ⋃ j : Fin (2 ^ n), {ω |
    ε < edist (X (dyadicTime n j j.isLt.le) ω)
      (X (dyadicTime n (j + 1) (Nat.succ_le_of_lt j.isLt)) ω)}

/-- Each dyadic increment event is measurable. -/
theorem measurableSet_dyadicIncrementEvent
    (hX : IsKolmogorovProcess X P p q M) (n : ℕ) (ε : ℝ≥0∞) :
    MeasurableSet (dyadicIncrementEvent X n ε) :=
  MeasurableSet.iUnion fun _ => measurableSet_lt measurable_const hX.measurable_edist

private theorem ennreal_pow_rpow_comm (a : ℝ≥0∞) (n : ℕ) (s : ℝ) :
    (a ^ n) ^ s = (a ^ s) ^ n := by
  rw [← ENNReal.rpow_natCast_mul, mul_comm (n : ℝ), ENNReal.rpow_mul_natCast]

/-- Markov's inequality and the finite union bound applied to the
`2^n` adjacent pairs. The ratio `u` bounds the moment decay of one edge
after division by the threshold power. -/
theorem measure_dyadicIncrementEvent_le
    (hX : IsKolmogorovProcess X P p q M) {ρ u : ℝ≥0∞} (hρ : 0 < ρ) (hρ' : ρ ≠ ∞)
    (hu : (2 : ℝ≥0∞)⁻¹ ^ q ≤ ρ ^ p * u) (n : ℕ) :
    P (dyadicIncrementEvent X n (ρ ^ n)) ≤ (M : ℝ≥0∞) * (2 * u) ^ n := by
  let ε := ρ ^ n
  have hε : 0 < ε := pos_iff_ne_zero.2 (pow_ne_zero _ hρ.ne')
  have hεpos : ε ^ p ≠ 0 := (ENNReal.rpow_pos_of_nonneg hε hX.p_pos.le).ne'
  have hεtop : ε ^ p ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg hX.p_pos.le (ENNReal.pow_ne_top hρ')).ne
  have hedge (j : Fin (2 ^ n)) :
      P {ω | ε < edist (X (dyadicTime n j j.isLt.le) ω)
          (X (dyadicTime n (j + 1) (Nat.succ_le_of_lt j.isLt)) ω)} ≤
        (M : ℝ≥0∞) * u ^ n := by
    let a := dyadicTime n j j.isLt.le
    let b := dyadicTime n (j + 1) (Nat.succ_le_of_lt j.isLt)
    let D (ω : Ω) := edist (X a ω) (X b ω)
    have hm : Measurable (fun ω => D ω ^ p) := hX.measurable_edist.pow_const p
    have hsub : {ω | ε < D ω} ⊆ {ω | ε ^ p ≤ D ω ^ p} :=
      fun _ h => ENNReal.rpow_le_rpow (le_of_lt h) hX.p_pos.le
    apply (ENNReal.mul_le_mul_iff_right hεpos hεtop).1
    calc
      ε ^ p * P {ω | ε < D ω} ≤ ε ^ p * P {ω | ε ^ p ≤ D ω ^ p} :=
        mul_le_mul_right (measure_mono hsub) _
      _ ≤ ∫⁻ ω, D ω ^ p ∂P := mul_meas_ge_le_lintegral hm _
      _ ≤ (M : ℝ≥0∞) * edist a b ^ q := hX.kolmogorovCondition a b
      _ ≤ _ := by
        have hpow : ε ^ p = (ρ ^ p) ^ n := ennreal_pow_rpow_comm ρ n p
        rw [show edist a b = (2 : ℝ≥0∞)⁻¹ ^ n from edist_dyadicTime_succ n j j.isLt,
          ennreal_pow_rpow_comm, hpow, mul_left_comm ((ρ ^ p) ^ n), ← mul_pow]
        exact mul_le_mul_right (pow_le_pow_left' hu n) _
  unfold dyadicIncrementEvent
  refine (measure_iUnion_fintype_le P _).trans ?_
  calc
    _ ≤ ∑ _j : Fin (2 ^ n), (M : ℝ≥0∞) * u ^ n := Finset.sum_le_sum fun j _ => hedge j
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, mul_pow, mul_left_comm]

/-- If the Kolmogorov exponent exceeds one then almost surely all
adjacent dyadic increments are bounded geometrically at sufficiently
fine levels. The decay rate is deterministic. -/
theorem exists_ae_eventually_dyadic_increment_le
    (hX : IsKolmogorovProcess X P p q M) (hq : 1 < q) :
    ∃ ρ : ℝ≥0∞, 0 < ρ ∧ ρ < 1 ∧ ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ j : Fin (2 ^ n),
      edist (X (dyadicTime n j j.isLt.le) ω)
        (X (dyadicTime n (j + 1) (Nat.succ_le_of_lt j.isLt)) ω) ≤ ρ ^ n := by
  let a : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹
  let δ : ℝ := (q - 1) / 2
  let ρ : ℝ≥0∞ := a ^ (δ / p)
  let u : ℝ≥0∞ := a ^ (1 + δ)
  have ha : 0 < a := by norm_num [a]
  have ha1 : a < 1 := by norm_num [a]
  have hat : a ≠ ∞ := ne_of_lt (ha1.trans ENNReal.one_lt_top)
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hρ : 0 < ρ := ENNReal.rpow_pos ha hat
  have hρ1 : ρ < 1 := ENNReal.rpow_lt_one ha1 (div_pos hδ hX.p_pos)
  have hρt : ρ ≠ ∞ := (hρ1.trans ENNReal.one_lt_top).ne
  have hu : a ^ q ≤ ρ ^ p * u := by
    dsimp [ρ, u]
    rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hX.p_pos.ne',
      ← ENNReal.rpow_add _ _ ha.ne' hat]
    have he : q = δ + (1 + δ) := by dsimp [δ]; ring
    exact (congrArg (fun x : ℝ => a ^ x) he).le
  have hrate : 2 * u < 1 := by
    have he : (2 : ℝ≥0∞) * a = 1 := by
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    change 2 * a ^ (1 + δ) < 1
    rw [ENNReal.rpow_add _ _ ha.ne' hat, ENNReal.rpow_one, ← mul_assoc, he, one_mul]
    exact ENNReal.rpow_lt_one ha1 hδ
  have hs : (∑' n, P (dyadicIncrementEvent X n (ρ ^ n))) ≠ ∞ := by
    have hbound := tsum_le_tsum (fun n => measure_dyadicIncrementEvent_le hX hρ hρt hu n)
    apply ne_of_lt (hbound.trans_lt ?_)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (tsum_geometric_lt_top.mpr hrate)
  refine ⟨ρ, hρ, hρ1, ?_⟩
  filter_upwards [ae_eventually_notMem hs] with ω hω
  filter_upwards [hω] with n hn j
  exact le_of_not_gt (fun hj => hn (mem_iUnion.2 ⟨j, hj⟩))

private noncomputable def dyadicIndex (n : ℕ) (t : unitInterval) : ℕ :=
  ⌊(2 : ℝ) ^ n * (t : ℝ)⌋₊

private theorem dyadicIndex_le (n : ℕ) (t : unitInterval) : dyadicIndex n t ≤ 2 ^ n :=
  Nat.floor_le_of_le (by
    exact_mod_cast mul_le_of_le_one_right (by positivity : 0 ≤ (2 : ℝ) ^ n) t.2.2)

private theorem dyadicIndex_spec (n : ℕ) (t : unitInterval) :
    ((dyadicIndex n t : ℕ) : ℝ) ≤ (2 : ℝ) ^ n * (t : ℝ) ∧
      (2 : ℝ) ^ n * (t : ℝ) < ((dyadicIndex n t : ℕ) : ℝ) + 1 := by
  have ht : 0 ≤ (t : ℝ) := t.2.1
  exact ⟨Nat.floor_le (mul_nonneg (by positivity) ht), Nat.lt_floor_add_one _⟩

private noncomputable def dyadicLower (n : ℕ) (t : unitInterval) : unitInterval :=
  dyadicTime n (dyadicIndex n t) (dyadicIndex_le n t)

private theorem dist_dyadicLower_le (n : ℕ) (t : unitInterval) :
    dist (dyadicLower n t) t ≤ (2 : ℝ)⁻¹ ^ n := by
  let j := dyadicIndex n t
  let a := (2 : ℝ) ^ n
  have ha : 0 < a := by positivity
  obtain ⟨hlo, hhi⟩ := dyadicIndex_spec n t
  have hlo' : (j : ℝ) / a ≤ (t : ℝ) :=
    (div_le_iff₀ ha).2 (by simpa only [mul_comm] using hlo)
  rw [Subtype.dist_eq, Real.dist_eq]
  change |(j : ℝ) / a - (t : ℝ)| ≤ (2 : ℝ)⁻¹ ^ n
  rw [abs_of_nonpos (sub_nonpos.mpr hlo'), neg_sub, inv_pow, ← one_div]
  change (t : ℝ) - (j : ℝ) / a ≤ 1 / a
  apply (le_div_iff₀ ha).2
  have he : (j : ℝ) / a * a = j := div_mul_cancel₀ _ ha.ne'
  rw [sub_mul, he, mul_comm (t : ℝ)]
  linarith

private theorem edist_dyadicLower_le (n : ℕ) (t : unitInterval) :
    edist (dyadicLower n t) t ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
  rw [edist_dist, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ)),
    ← ENNReal.ofReal_pow (by positivity)]
  exact ENNReal.ofReal_le_ofReal (dist_dyadicLower_le n t)

private theorem dyadicIndex_succ (n : ℕ) (t : unitInterval) :
    dyadicIndex (n + 1) t = 2 * dyadicIndex n t ∨
      dyadicIndex (n + 1) t = 2 * dyadicIndex n t + 1 := by
  have h : dyadicIndex (n + 1) t / 2 = dyadicIndex n t := by
    unfold dyadicIndex
    rw [pow_succ', mul_assoc]
    exact Nat.cast_mul_floor_div_cancel (by decide : (2 : ℕ) ≠ 0) _
  omega

private theorem dyadicTime_succ_even (n j : ℕ) (hj : j ≤ 2 ^ n)
    (hj' : 2 * j ≤ 2 ^ (n + 1)) :
    dyadicTime (n + 1) (2 * j) hj' = dyadicTime n j hj := by
  apply Subtype.ext
  change ((2 * j : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = _
  rw [Nat.cast_mul, Nat.cast_ofNat, pow_succ']
  exact mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)

private theorem dyadicIndex_le_add_one (n : ℕ) (s t : unitInterval)
    (h : dist s t < (2 : ℝ)⁻¹ ^ n) : dyadicIndex n s ≤ dyadicIndex n t + 1 := by
  let a := (2 : ℝ) ^ n
  have ha : 0 < a := by positivity
  rw [Subtype.dist_eq, Real.dist_eq, inv_pow, ← one_div] at h
  change |(s : ℝ) - (t : ℝ)| < 1 / a at h
  have habs := (lt_div_iff₀ ha).1 h
  have hst : a * (s : ℝ) - a * (t : ℝ) < 1 := by
    rw [← mul_sub, mul_comm a]
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) ha.le).trans_lt habs
  have hs := (dyadicIndex_spec n s).1
  have ht := (dyadicIndex_spec n t).2
  have hh : ((dyadicIndex n s : ℕ) : ℝ) < ((dyadicIndex n t + 2 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact Nat.lt_succ_iff.mp (by exact_mod_cast hh)

private theorem dyadicTime_congr (n j k : ℕ) (h : j = k)
    (hj : j ≤ 2 ^ n) (hk : k ≤ 2 ^ n) : dyadicTime n j hj = dyadicTime n k hk := by
  subst k
  rfl

private theorem dist_dyadicLower_succ_le (f : unitInterval → ℝ) (n : ℕ) (t : unitInterval)
    {b : ℝ} (hb : 0 ≤ b) (hgrid : ∀ j : Fin (2 ^ (n + 1)),
      dist (f (dyadicTime (n + 1) j j.isLt.le))
        (f (dyadicTime (n + 1) (j + 1) (Nat.succ_le_of_lt j.isLt))) ≤ b) :
    dist (f (dyadicLower n t)) (f (dyadicLower (n + 1) t)) ≤ b := by
  have hj := dyadicIndex_le (n + 1) t
  rcases dyadicIndex_succ n t with he | ho
  · have he' : 2 * dyadicIndex n t ≤ 2 ^ (n + 1) := he ▸ hj
    have hEq : dyadicLower (n + 1) t = dyadicLower n t :=
      (dyadicTime_congr _ _ _ he _ he').trans (dyadicTime_succ_even _ _ _ he')
    rw [hEq, dist_self]
    exact hb
  · have hx : 2 * dyadicIndex n t < 2 ^ (n + 1) := by omega
    let j : Fin (2 ^ (n + 1)) := ⟨2 * dyadicIndex n t, hx⟩
    have hleft : dyadicTime (n + 1) j j.isLt.le = dyadicLower n t :=
      dyadicTime_succ_even _ _ _ _
    have hright : dyadicTime (n + 1) (j + 1) (Nat.succ_le_of_lt j.isLt) = dyadicLower (n + 1) t :=
      dyadicTime_congr _ _ _ ho.symm _ _
    simpa only [hleft, hright] using hgrid j

private theorem dist_dyadicLower_le_of_dist_lt (f : unitInterval → ℝ) (n : ℕ)
    (s t : unitInterval) (hst : dist s t < (2 : ℝ)⁻¹ ^ n)
    {b : ℝ} (hb : 0 ≤ b) (hgrid : ∀ j : Fin (2 ^ n),
      dist (f (dyadicTime n j j.isLt.le))
        (f (dyadicTime n (j + 1) (Nat.succ_le_of_lt j.isLt))) ≤ b) :
    dist (f (dyadicLower n s)) (f (dyadicLower n t)) ≤ b := by
  have h₁ := dyadicIndex_le_add_one n s t hst
  have h₂ := dyadicIndex_le_add_one n t s (by rwa [dist_comm])
  have hadj (u v : unitInterval) (h : dyadicIndex n u + 1 = dyadicIndex n v) :
      dist (f (dyadicLower n u)) (f (dyadicLower n v)) ≤ b := by
    have hle := dyadicIndex_le n v
    let j : Fin (2 ^ n) := ⟨dyadicIndex n u, by omega⟩
    have hright : dyadicTime n (j + 1) (Nat.succ_le_of_lt j.isLt) = dyadicLower n v :=
      dyadicTime_congr _ _ _ h _ _
    have hleft : dyadicTime n j j.isLt.le = dyadicLower n u := rfl
    simpa only [hleft, hright] using hgrid j
  have hCases : dyadicIndex n s = dyadicIndex n t ∨ dyadicIndex n s + 1 = dyadicIndex n t ∨
      dyadicIndex n t + 1 = dyadicIndex n s := by omega
  rcases hCases with he | hst' | hts'
  · rw [show dyadicLower n s = dyadicLower n t from dyadicTime_congr _ _ _ he _ _, dist_self]
    exact hb
  · exact hadj s t hst'
  · rw [dist_comm]
    exact hadj t s hts'

private noncomputable def dyadicLimit (f : unitInterval → ℝ) (t : unitInterval) : ℝ :=
  limUnder atTop (fun n => f (dyadicLower n t))

private theorem continuous_dyadicLimit_and_tendsto (f : unitInterval → ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ)
    (hgrid : ∀ n ≥ N, ∀ j : Fin (2 ^ n),
      dist (f (dyadicTime n j j.isLt.le))
        (f (dyadicTime n (j + 1) (Nat.succ_le_of_lt j.isLt))) ≤ ρ ^ n) :
    Continuous (dyadicLimit f) ∧
      ∀ t, Tendsto (fun n => f (dyadicLower n t)) atTop (𝓝 (dyadicLimit f t)) := by
  let C := ρ ^ (N + 1)
  let g (t : unitInterval) (n : ℕ) := f (dyadicLower (n + N) t)
  have hstep (t : unitInterval) (n : ℕ) : dist (g t n) (g t (n + 1)) ≤ C * ρ ^ n := by
    have hn : N ≤ n + N + 1 := by omega
    have he : n + 1 + N = n + N + 1 := by omega
    have he' : n + N + 1 = N + 1 + n := by omega
    have hd := dist_dyadicLower_succ_le f (n + N) t (pow_nonneg hρ _) (hgrid _ hn)
    simpa only [g, he, C, ← pow_add, he'] using hd
  have hlim (t : unitInterval) : Tendsto (g t) atTop (𝓝 (dyadicLimit f t)) := by
    have h := (cauchySeq_of_le_geometric ρ C hρ1 (hstep t)).tendsto_limUnder
    have ht : Tendsto (fun n => f (dyadicLower n t)) atTop (𝓝 (limUnder atTop (g t))) :=
      (tendsto_add_atTop_iff_nat N).1 h
    simpa only [dyadicLimit, ht.limUnder_eq] using h
  refine ⟨?_, fun t => (tendsto_add_atTop_iff_nat N).1 (hlim t)⟩
  apply UniformContinuous.continuous
  refine Metric.uniformContinuous_iff.2 (fun ε hε => ?_)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ1
  let e (n : ℕ) := C * ρ ^ n / (1 - ρ)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e, mul_zero, zero_div] using (tendsto_const_nhds.mul hpow).div_const (1 - ρ)
  have hp : Tendsto (fun n : ℕ => ρ ^ (n + N)) atTop (𝓝 0) := hpow.comp (tendsto_add_atTop_nat N)
  have hsum : Tendsto (fun n : ℕ => e n + ρ ^ (n + N) + e n) atTop (𝓝 0) := by
    simpa only [zero_add] using (he.add hp).add he
  obtain ⟨n, hn⟩ := (hsum.eventually (gt_mem_nhds hε)).exists
  refine ⟨(2 : ℝ)⁻¹ ^ (n + N), by positivity, fun s t hst => ?_⟩
  have hb (t : unitInterval) : dist (g t n) (dyadicLimit f t) ≤ e n :=
    dist_le_of_le_geometric_of_tendsto ρ C hρ1 (hstep t) (hlim t) n
  have hgrid' := hgrid (n + N) (by omega)
  have hd : dist (g s n) (g t n) ≤ ρ ^ (n + N) :=
    dist_dyadicLower_le_of_dist_lt f (n + N) s t hst (pow_nonneg hρ _) hgrid'
  calc
    dist (dyadicLimit f s) (dyadicLimit f t) ≤
        dist (dyadicLimit f s) (g s n) + dist (g s n) (g t n) +
          dist (g t n) (dyadicLimit f t) := by
      linarith [dist_triangle (dyadicLimit f s) (g s n) (dyadicLimit f t),
        dist_triangle (g s n) (g t n) (dyadicLimit f t)]
    _ ≤ e n + ρ ^ (n + N) + e n :=
      add_le_add (add_le_add (by simpa only [dist_comm] using hb s) hd) (hb t)
    _ < ε := hn

private theorem tendstoInMeasure_dyadicLower (hX : IsKolmogorovProcess X P p q M)
    (t : unitInterval) :
    TendstoInMeasure P (fun n => X (dyadicLower n t)) atTop (X t) := by
  apply tendstoInMeasure_of_ne_top
  intro ε hε hεtop
  let r := (2 : ℝ≥0∞)⁻¹ ^ q
  let c : ℝ≥0∞ := (M : ℝ≥0∞) / (ε ^ p)
  have hpow0 : ε ^ p ≠ 0 := (ENNReal.rpow_pos hε hεtop).ne'
  have hpowt : ε ^ p ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg hX.p_pos.le hεtop).ne
  have hct : c ≠ ∞ := ENNReal.div_ne_top ENNReal.coe_ne_top hpow0
  have hr : r < 1 := ENNReal.rpow_lt_one (ENNReal.inv_lt_one.2 (by norm_num)) hX.q_pos
  have hbound (n : ℕ) :
      P {ω | ε ≤ edist (X (dyadicLower n t) ω) (X t ω)} ≤ c * r ^ n := by
    let D (ω : Ω) := edist (X (dyadicLower n t) ω) (X t ω)
    have hm : Measurable (fun ω => D ω ^ p) := hX.measurable_edist.pow_const p
    have hsub : {ω | ε ≤ D ω} ⊆ {ω | ε ^ p ≤ D ω ^ p} :=
      fun _ h => ENNReal.rpow_le_rpow h hX.p_pos.le
    apply (ENNReal.mul_le_mul_iff_right hpow0 hpowt).1
    calc
      ε ^ p * P {ω | ε ≤ D ω} ≤ ε ^ p * P {ω | ε ^ p ≤ D ω ^ p} :=
        mul_le_mul_right (measure_mono hsub) _
      _ ≤ ∫⁻ ω, D ω ^ p ∂P := mul_meas_ge_le_lintegral hm _
      _ ≤ (M : ℝ≥0∞) * edist (dyadicLower n t) t ^ q := hX.kolmogorovCondition _ _
      _ ≤ (M : ℝ≥0∞) * r ^ n := by
        rw [show r ^ n = ((2 : ℝ≥0∞)⁻¹ ^ n) ^ q from (ennreal_pow_rpow_comm _ n q).symm]
        exact mul_le_mul_right (ENNReal.rpow_le_rpow (edist_dyadicLower_le n t) hX.q_pos.le) _
      _ = _ := by
        change (M : ℝ≥0∞) * r ^ n = ε ^ p * (((M : ℝ≥0∞) / (ε ^ p)) * r ^ n)
        rw [← mul_assoc, mul_comm (ε ^ p), ENNReal.div_mul_cancel hpow0 hpowt]
  have htend : Tendsto (fun n : ℕ => c * r ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr)
        (Or.inr hct) : Tendsto (fun n : ℕ => c * r ^ n) atTop (𝓝 (c * 0)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
    (fun _ => zero_le) hbound

/-- A real Kolmogorov process on the closed unit interval with exponent
greater than one has a jointly measurable continuous modification.
The almost-everywhere identity is asserted at each fixed time. -/
theorem exists_continuous_modification_unitInterval {X : unitInterval → Ω → ℝ}
    [IsFiniteMeasure P] (hX : IsKolmogorovProcess X P p q M) (hq : 1 < q) :
    ∃ V : unitInterval × Ω → ℝ, Measurable V ∧
      (∀ ω, Continuous (fun t => V (t, ω))) ∧
      ∀ t, (fun ω => V (t, ω)) =ᵐ[P] X t := by
  obtain ⟨ρ, _, hρ1, hcontrol⟩ := exists_ae_eventually_dyadic_increment_le hX hq
  let G : Set Ω := ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), (dyadicIncrementEvent X n (ρ ^ n))ᶜ
  have hG : MeasurableSet G :=
    MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
      MeasurableSet.iInter fun _ => (measurableSet_dyadicIncrementEvent hX n (ρ ^ n)).compl
  have hG_iff (ω : Ω) : ω ∈ G ↔ ∃ N : ℕ, ∀ n ≥ N, ∀ j : Fin (2 ^ n),
      edist (X (dyadicTime n j j.isLt.le) ω)
        (X (dyadicTime n (j + 1) (Nat.succ_le_of_lt j.isLt)) ω) ≤ ρ ^ n := by
    simp only [G, dyadicIncrementEvent, mem_iUnion, mem_iInter, mem_compl_iff, not_exists,
      mem_ofPred_eq, not_lt]
  have hGa : ∀ᵐ ω ∂P, ω ∈ G := hcontrol.mono fun ω hω =>
    (hG_iff ω).2 (eventually_atTop.1 hω)
  let V : unitInterval × Ω → ℝ :=
    (Prod.snd ⁻¹' G).indicator (fun z => dyadicLimit (fun s => X s z.2) z.1)
  have hv (ω : Ω) (hw : ω ∈ G) (t : unitInterval) :
      V (t, ω) = dyadicLimit (fun s => X s ω) t :=
    indicator_of_mem (show (t, ω) ∈ Prod.snd ⁻¹' G from hw) _
  have hlim (ω : Ω) (hw : ω ∈ G) :
      Continuous (fun t => V (t, ω)) ∧
        ∀ t, Tendsto (fun n => X (dyadicLower n t) ω) atTop (𝓝 (V (t, ω))) := by
    obtain ⟨N, hN⟩ := (hG_iff ω).1 hw
    have hρt : ρ ≠ ∞ := (hρ1.trans ENNReal.one_lt_top).ne
    have hρr : ρ.toReal < 1 := by
      simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal hρt (by simp)).2 hρ1
    have hR (n : ℕ) (hn : N ≤ n) (j : Fin (2 ^ n)) :
        dist (X (dyadicTime n j j.isLt.le) ω)
          (X (dyadicTime n (j + 1) (Nat.succ_le_of_lt j.isLt)) ω) ≤ ρ.toReal ^ n := by
      have hi := ENNReal.toReal_mono (ENNReal.pow_ne_top hρt) (hN n hn j)
      simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg, ENNReal.toReal_pow] using hi
    simpa only [hv ω hw] using
      (continuous_dyadicLimit_and_tendsto (fun t => X t ω) ENNReal.toReal_nonneg hρr N hR)
  refine ⟨V, ?_, ?_, ?_⟩
  · have hA (n : ℕ) : Measurable (fun z : unitInterval × Ω => X (dyadicLower n z.1) z.2) := by
      have hidx : Measurable (dyadicIndex n) :=
        Nat.measurable_floor.comp ((continuous_const.mul continuous_subtype_val).measurable)
      let u (j : ℕ) := dyadicTime n (min j (2 ^ n)) (min_le_right _ _)
      have hm : Measurable (fun z : ℕ × Ω => X (u z.1) z.2) :=
        measurable_from_prod_countable_right fun j => hX.measurable (u j)
      have hc := hm.comp ((hidx.comp measurable_fst).prodMk measurable_snd)
      convert hc using 1
      funext z
      change X (dyadicLower n z.1) z.2 = X (u (dyadicIndex n z.1)) z.2
      exact congrArg (fun t => X t z.2)
        (dyadicTime_congr _ _ _ (min_eq_left (dyadicIndex_le n z.1)).symm _ _)
    exact (StronglyMeasurable.limUnder (l := atTop)
      (fun n => (hA n).stronglyMeasurable)).measurable.indicator (hG.preimage measurable_snd)
  · intro ω
    by_cases hw : ω ∈ G
    · exact (hlim ω hw).1
    · have hzero : (fun t => V (t, ω)) = fun _ => 0 :=
        funext fun t => indicator_of_notMem (show (t, ω) ∉ Prod.snd ⁻¹' G from hw) _
      rw [hzero]
      exact continuous_const
  · intro t
    apply tendstoInMeasure_ae_unique ?_ (tendstoInMeasure_dyadicLower hX t)
    exact tendstoInMeasure_of_tendsto_ae
      (fun n => (hX.measurable (dyadicLower n t)).stronglyMeasurable.aestronglyMeasurable)
      (hGa.mono fun ω hw => (hlim ω hw).2 t)

/-- The real-interval version includes a singleton interval. -/
theorem exists_continuous_modification_Icc {a b : ℝ} (hab : a ≤ b)
    {X : Icc a b → Ω → ℝ} [IsFiniteMeasure P] (hX : IsKolmogorovProcess X P p q M)
    (hq : 1 < q) :
    ∃ V : Icc a b × Ω → ℝ, Measurable V ∧
      (∀ ω, Continuous (fun t => V (t, ω))) ∧
      ∀ t, (fun ω => V (t, ω)) =ᵐ[P] X t := by
  rcases hab.lt_or_eq with hab' | rfl
  · let L := b - a
    have hL : 0 < L := sub_pos.2 hab'
    have hf (t : unitInterval) : a + L * (t : ℝ) ∈ Icc a b := by
      have h₀ := mul_nonneg hL.le t.2.1
      have h₁ := mul_le_of_le_one_right hL.le t.2.2
      exact ⟨by linarith, by dsimp [L] at h₁; linarith⟩
    have hg (t : Icc a b) : ((t : ℝ) - a) / L ∈ unitInterval := by
      refine ⟨div_nonneg (sub_nonneg.2 t.2.1) hL.le, (div_le_one₀ hL).2 ?_⟩
      exact sub_le_sub_right t.2.2 a
    let f (t : unitInterval) : Icc a b := ⟨a + L * (t : ℝ), hf t⟩
    let g (t : Icc a b) : unitInterval := ⟨((t : ℝ) - a) / L, hg t⟩
    have hgc : Continuous g :=
      ((continuous_subtype_val.sub continuous_const).div_const L).subtype_mk hg
    have hfg (t : Icc a b) : f (g t) = t := by
      apply Subtype.ext
      change a + L * (((t : ℝ) - a) / L) = (t : ℝ)
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hL.ne']
      ring
    have hd (s t : unitInterval) : edist (f s) (f t) = ENNReal.ofReal L * edist s t := by
      simp only [edist_dist, Subtype.dist_eq, Real.dist_eq, f]
      rw [show a + L * (s : ℝ) - (a + L * (t : ℝ)) = L * ((s : ℝ) - (t : ℝ)) by ring,
        abs_mul, abs_of_nonneg hL.le, ENNReal.ofReal_mul hL.le]
    have hX' : IsKolmogorovProcess (X ∘ f) P p q (M * L.toNNReal ^ q) := by
      refine ⟨fun s t => hX.measurablePair (f s) (f t), fun s t => ?_, hX.p_pos, hX.q_pos⟩
      calc
        _ ≤ (M : ℝ≥0∞) * edist (f s) (f t) ^ q := hX.kolmogorovCondition _ _
        _ = _ := by
          rw [hd, ENNReal.mul_rpow_of_nonneg _ _ hX.q_pos.le, ← mul_assoc,
            ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hX.q_pos.le]
          rfl
    obtain ⟨V, hV, hVc, hVe⟩ := exists_continuous_modification_unitInterval hX' hq
    refine ⟨fun z => V (g z.1, z.2), hV.comp ((hgc.measurable.comp measurable_fst).prodMk
      measurable_snd), fun ω => (hVc ω).comp hgc, fun t => ?_⟩
    simpa only [Function.comp_apply, hfg] using hVe (g t)
  · let t₀ : Icc a a := ⟨a, le_rfl, le_rfl⟩
    refine ⟨fun z => X t₀ z.2, (hX.measurable t₀).comp measurable_snd,
      fun ω => (continuous_const : Continuous (fun _ : Icc a a => X t₀ ω)), fun t => ?_⟩
    have h : t = t₀ := Subtype.ext (le_antisymm t.2.2 t.2.1)
    rw [h]

/-- A positive Hölder exponent for the deterministic time-space `L²`
inputs gives a continuous scalar cylindrical version on a compact time
interval, with almost-everywhere agreement at every fixed time. -/
theorem IsCylindricalWiener.exists_continuous_modification_cylindricalIntegration
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Y} [IsProbabilityMeasure P]
    (hW : IsCylindricalWiener 𝓕 P W) {a b : ℝ} (hab : a ≤ b)
    (F : Icc a b → cylindricalIntervalClosure Y) {C γ : ℝ≥0} (hγ : 0 < γ)
    (hF : HolderWith C γ F) :
    ∃ V : Icc a b × Ω → ℝ, Measurable V ∧
      (∀ ω, Continuous (fun t => V (t, ω))) ∧
      ∀ t, (fun ω => V (t, ω)) =ᵐ[P] (hW.cylindricalIntegration (F t) : Ω → ℝ) := by
  obtain ⟨_, hq, hX⟩ := hW.exists_even_isKolmogorovProcess_cylindricalIntegration F hγ hF
  exact exists_continuous_modification_Icc hab hX hq

end YangMillsGlobal
