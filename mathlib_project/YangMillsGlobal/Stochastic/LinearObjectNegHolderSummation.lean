/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Analysis.TendstoNegHolderUniformlyOn
public import YangMillsGlobal.Frozen.Analysis.TrigCos
public import YangMillsGlobal.Frozen.Analysis.TrigSin
public import YangMillsGlobal.Gauge.NegHolderCompleteness
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import YangMillsGlobal.Stochastic.CylindricalKernelDyadicSmoothing
public import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Gauge.FourierDensity
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Almost sure ordinary negative Hölder limits of dyadic linear bands

Internal summation step of `lemma:linear-object-convergence-soft#sum`
(`Yang-Mills_Global.tex` L11557–L11564). The band at frequency index `j` and cutoff
index `k` vanishes for `k + 2 ≤ j` and stabilizes for `j + 3 ≤ k`. Five consecutive
cutoffs then dominate every cutoff. A first-moment bound on the time-uniform
negative Hölder norm with a summable rate gives an almost surely summable
dominating series. The cutoff sums converge uniformly in time in the ordinary
negative Hölder norm by completeness. Separately, convergence on the
countable torus modes identifies the limit with a given tested distribution.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

section Deterministic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The heat-flow negative Hölder norm of a continuous cutoff response can be
estimated at dyadic smoothing times. The mass-one semigroup controls every
intermediate time with a factor `2^(κ/2)` in the weight (TeX L11558–11571). -/
theorem negHolderNorm_torusContinuousTestDual_le_dyadic_heatEvolution
    {κ : ℝ} (hκ : 0 < κ) (f : C(Torus2, E)) :
    negHolderNorm (-κ) (torusContinuousTestDual f) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (κ / 2)) *
        ⨆ n : ℕ, ENNReal.ofReal (cylindricalDyadicRadius 1 n ^ (κ / 2)) *
          ‖flatHeatEvolution (Real.toNNReal (cylindricalDyadicRadius 1 n)) f‖ₑ := by
  rw [negHolderNorm, ite_eq_left ⟨neg_lt_zero.mpr hκ, isDistribution_torusContinuousTestDual f⟩]
  refine iSup₂_le fun t ht => iSup_le fun x => ?_
  rw [neg_neg, ← flatHeatEvolution_eq_heatFlow ht.1 f (isRepresentedBy_torusContinuousTestDual f)]
  have htCover : (t, (0 : ℝ)) ∈ ⋃ n, cylindricalDyadicBand 1 0 n := by
    rw [← Ioc_prod_Icc_eq_iUnion_cylindricalDyadicBand one_pos]
    exact ⟨ht, le_rfl, le_rfl⟩
  obtain ⟨n, hn⟩ := mem_iUnion.mp htCover
  let r := cylindricalDyadicRadius 1 n
  have hr : 0 < r := cylindricalDyadicRadius_pos one_pos n
  have hrt : r ≤ t := hn.1.1
  have htr : t ≤ 2 * r := hn.1.2
  have hTime : Real.toNNReal t = Real.toNNReal (t - r) + Real.toNNReal r := by
    apply NNReal.eq
    rw [NNReal.coe_add, Real.coe_toNNReal _ ht.1.le,
      Real.coe_toNNReal _ (sub_nonneg.mpr hrt), Real.coe_toNNReal _ hr.le, sub_add_cancel]
  have hNorm : ‖flatHeatEvolution (Real.toNNReal t) f‖ ≤
      ‖flatHeatEvolution (Real.toNNReal r) f‖ := by
    let g := flatHeatEvolution (Real.toNNReal r) f
    rw [hTime, flatHeatEvolution_add]
    exact ((flatHeatEvolution (Real.toNNReal (t - r))).le_opNorm g).trans
      (mul_le_of_le_one_left (norm_nonneg g) (norm_flatHeatEvolution_le_one _))
  have hWeight : t ^ (κ / 2) ≤ (2 : ℝ) ^ (κ / 2) * r ^ (κ / 2) :=
    (Real.rpow_le_rpow ht.1.le htr (by positivity)).trans_eq (Real.mul_rpow zero_le_two hr.le)
  calc
    _ ≤ ENNReal.ofReal (t ^ (κ / 2)) *
        ENNReal.ofReal ‖flatHeatEvolution (Real.toNNReal r) f‖ := by
      rw [← ofReal_norm]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
        (((flatHeatEvolution (Real.toNNReal t) f).norm_coe_le_norm x).trans hNorm))
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (κ / 2)) *
        (ENNReal.ofReal (r ^ (κ / 2)) * ‖flatHeatEvolution (Real.toNNReal r) f‖ₑ) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _), ← ofReal_norm]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hWeight) le_rfl
    _ ≤ _ := mul_le_mul_right (le_iSup
      (fun j : ℕ => ENNReal.ofReal (cylindricalDyadicRadius 1 j ^ (κ / 2)) *
        ‖flatHeatEvolution (Real.toNNReal (cylindricalDyadicRadius 1 j)) f‖ₑ) n) _

private noncomputable def supNegHolderOn (κ : ℝ) (I : Set ℝ) (f : ℝ → TestDual E) : ℝ≥0∞ :=
  ⨆ t ∈ I, negHolderNorm (-κ) (f t)

omit [CompleteSpace E] in
private theorem negHolderNorm_le_supNegHolderOn {κ : ℝ} {I : Set ℝ} (f : ℝ → TestDual E)
    {t : ℝ} (ht : t ∈ I) : negHolderNorm (-κ) (f t) ≤ supNegHolderOn κ I f :=
  le_iSup₂ (f := fun s (_ : s ∈ I) => negHolderNorm (-κ) (f s)) t ht

omit [CompleteSpace E] in
private theorem supNegHolderOn_le {κ : ℝ} {I : Set ℝ} {f : ℝ → TestDual E} {c : ℝ≥0∞}
    (h : ∀ t ∈ I, negHolderNorm (-κ) (f t) ≤ c) : supNegHolderOn κ I f ≤ c :=
  iSup₂_le h

omit [CompleteSpace E] in
private theorem isDistribution_of_negHolderNorm_ne_top' {α : ℝ} {u : TestDual E}
    (hu : negHolderNorm α u ≠ ⊤) : IsDistribution u := by
  by_contra h
  exact hu (by simp [negHolderNorm, h])

private theorem negHolderNorm_finsetSum_le {α : ℝ} (hα : α < 0) {ι : Type*}
    (s : Finset ι) (B : ι → TestDual E) (hB : ∀ i ∈ s, IsDistribution (B i)) :
    IsDistribution (∑ i ∈ s, B i) ∧
      negHolderNorm α (∑ i ∈ s, B i) ≤ ∑ i ∈ s, negHolderNorm α (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨⟨0, 0, fun φ => by simp⟩, by
      simp only [Finset.sum_empty, (negHolderNorm_eq_zero_iff (E := E) hα).2 rfl, le_refl]⟩
  | @insert a s ha ih =>
    obtain ⟨hd, hle⟩ := ih (fun i hi => hB i (Finset.mem_insert_of_mem hi))
    have hda := hB a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨hda.add hd,
      (negHolderNorm_add_le_of_isDistribution hα hda hd).trans (add_le_add le_rfl hle)⟩

private theorem sum_range_le_tsum_shift (h : ℕ → ℝ≥0∞) {m : ℕ} (hz : ∀ j < m, h j = 0)
    (n : ℕ) : ∑ j ∈ Finset.range n, h j ≤ ∑' i, h (m + i) := by
  rcases le_total m n with hmn | hnm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [Finset.sum_range_add, Finset.sum_eq_zero (fun j hj => hz j (Finset.mem_range.1 hj)),
      zero_add]
    exact sum_le_tsum (Finset.range d)
  · rw [Finset.sum_eq_zero (fun j hj => hz j ((Finset.mem_range.1 hj).trans_le hnm))]
    exact zero_le

omit [CompleteSpace E] in
private theorem exists_imp_of_imp_exists {α : Type*} [Nonempty α] {p : Prop} {q : α → Prop}
    (h : p → ∃ a, q a) : ∃ a, p → q a := by
  by_cases hp : p
  · obtain ⟨a, ha⟩ := h hp
    exact ⟨a, fun _ => ha⟩
  · exact ⟨Classical.arbitrary α, fun h' => absurd h' hp⟩

/-- Deterministic core: zero/plateau band structure and a summable bound on the
time-uniform negative norms give a uniform negative Hölder limit of the cutoff sums. -/
private theorem exists_negHolder_uniform_limit_of_band_bounds
    {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2) {I : Set ℝ}
    (A : ℕ → ℕ → ℝ → TestDual E) (e : ℕ → ℝ≥0∞)
    (hz : ∀ k j, k + 2 ≤ j → ∀ t ∈ I, A k j t = 0)
    (hp : ∀ k j, j + 3 ≤ k → ∀ t ∈ I, A k j t = A (j + 3) j t)
    (hb : ∀ k j, supNegHolderOn κ I (A k j) ≤ e j) (hfin : ∑' j, e j ≠ ⊤) :
    ∃ v : ℝ → TestDual E,
      (∀ t ∈ I, IsDistribution (v t) ∧ negHolderNorm (-κ) (v t) ≠ ⊤) ∧
      TendstoNegHolderUniformlyOn (-κ) I
        (fun k t => ∑ j ∈ Finset.range (k + 2), A k j t) v atTop := by
  have hα : -κ < 0 := neg_lt_zero.2 hκ
  let S (k : ℕ) (t : ℝ) : TestDual E := ∑ j ∈ Finset.range (k + 2), A k j t
  let R (m : ℕ) : ℝ≥0∞ := ∑' i, e (m + i)
  have hA (k j : ℕ) {t : ℝ} (ht : t ∈ I) : negHolderNorm (-κ) (A k j t) ≤ e j :=
    (negHolderNorm_le_supNegHolderOn (A k j) ht).trans (hb k j)
  have hAfin (k j : ℕ) {t : ℝ} (ht : t ∈ I) : negHolderNorm (-κ) (A k j t) ≠ ⊤ :=
    ne_top_of_le_ne_top (ne_top_of_le_ne_top hfin (le_tsum e j)) (hA k j ht)
  have hAd (k j : ℕ) {t : ℝ} (ht : t ∈ I) : IsDistribution (A k j t) :=
    isDistribution_of_negHolderNorm_ne_top' (hAfin k j ht)
  have hSd (k : ℕ) {t : ℝ} (ht : t ∈ I) :=
    negHolderNorm_finsetSum_le hα (Finset.range (k + 2)) (fun j => A k j t)
      (fun j _ => hAd k j ht)
  have hSfin (k : ℕ) {t : ℝ} (ht : t ∈ I) : negHolderNorm (-κ) (S k t) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin ((hSd k ht).2.trans
      ((Finset.sum_le_sum fun j _ => hA k j ht).trans (sum_le_tsum (Finset.range (k + 2)))))
  -- Cauchy tail: only bands with index at least `k - 2` differ.
  have hTail (k l : ℕ) (hkl : k ≤ l) {t : ℝ} (ht : t ∈ I) :
      negHolderNorm (-κ) (S l t - S k t) ≤ 2 * R (k - 2) := by
    let D (j : ℕ) : TestDual E := A l j t - A k j t
    have hSk : S k t = ∑ j ∈ Finset.range (l + 2), A k j t :=
      Finset.sum_subset (Finset.range_mono (by omega : k + 2 ≤ l + 2))
        (fun j _ hj => hz k j (by rw [Finset.mem_range] at hj; omega) t ht)
    have hSD : S l t - S k t = ∑ j ∈ Finset.range (l + 2), D j := by
      rw [hSk, ← Finset.sum_sub_distrib]
    have hDd (j : ℕ) : IsDistribution (D j) := (hAd l j ht).sub (hAd k j ht)
    have hD0 (j : ℕ) (hj : j < k - 2) : negHolderNorm (-κ) (D j) = 0 := by
      have h₁ := hp l j (by omega) t ht
      have h₂ := hp k j (by omega) t ht
      have hD : D j = 0 := by
        change A l j t - A k j t = 0
        rw [h₁, h₂, sub_self]
      rw [hD]
      exact (negHolderNorm_eq_zero_iff hα).2 rfl
    have hDle (j : ℕ) : negHolderNorm (-κ) (D j) ≤ 2 * e j := by
      change negHolderNorm (-κ) (A l j t - A k j t) ≤ 2 * e j
      rw [sub_eq_add_neg]
      refine (negHolderNorm_add_le_of_isDistribution hα (hAd l j ht) (hAd k j ht).neg).trans ?_
      rw [negHolderNorm_neg, two_mul]
      exact add_le_add (hA l j ht) (hA k j ht)
    rw [hSD]
    calc
      _ ≤ ∑ j ∈ Finset.range (l + 2), negHolderNorm (-κ) (D j) :=
        (negHolderNorm_finsetSum_le hα _ D (fun j _ => hDd j)).2
      _ ≤ ∑' i, negHolderNorm (-κ) (D (k - 2 + i)) :=
        sum_range_le_tsum_shift (fun j => negHolderNorm (-κ) (D j)) hD0 (l + 2)
      _ ≤ ∑' i, 2 * e (k - 2 + i) := tsum_le_tsum fun i => hDle (k - 2 + i)
      _ = 2 * R (k - 2) := ENNReal.tsum_mul_left
  have hR : Tendsto (fun k => 2 * R (k - 2)) atTop (𝓝 0) := by
    have h₀ : Tendsto R atTop (𝓝 0) := by
      simpa only [R, add_comm] using ENNReal.tendsto_sum_nat_add e hfin
    have h₁ : Tendsto (fun k => 2 * R k) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul h₀ (Or.inr ENNReal.ofNat_ne_top)
    refine (tendsto_add_atTop_iff_nat 2).1 ?_
    simpa only [Nat.add_sub_cancel] using h₁
  have hEv (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ k ≥ N, 2 * R (k - 2) ≤ ENNReal.ofReal ε :=
    eventually_atTop.1 (hR.eventually (Iic_mem_nhds (ENNReal.ofReal_pos.2 hε)))
  have hCauchy {t : ℝ} (ht : t ∈ I) (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, negHolderNorm (-κ) (S n t - S m t) ≤ ENNReal.ofReal ε := by
    obtain ⟨N, hN⟩ := hEv ε hε
    refine ⟨N, fun n hn m hm => ?_⟩
    rcases le_total m n with hmn | hnm
    · exact (hTail m n hmn ht).trans (hN m hm)
    · rw [← neg_sub, negHolderNorm_neg]
      exact (hTail n m hnm ht).trans (hN n hn)
  have hLim (t : ℝ) : ∃ v : TestDual E, t ∈ I →
      IsDistribution v ∧ negHolderNorm (-κ) v ≠ ⊤ ∧
        Tendsto (fun n => negHolderNorm (-κ) (S n t - v)) atTop (𝓝 0) :=
    exists_imp_of_imp_exists fun ht =>
      exists_negHolderNorm_limit_of_cauchy hκ hκ₂ (fun n => S n t)
        (fun n => hSfin n ht) (hCauchy ht)
  choose v hv using hLim
  have hUnif (k : ℕ) {t : ℝ} (ht : t ∈ I) :
      negHolderNorm (-κ) (S k t - v t) ≤ 2 * R (k - 2) := by
    obtain ⟨hvd, _, hvlim⟩ := hv t ht
    have hSdk := (hSd k ht).1
    have hlim : Tendsto (fun n => 2 * R (k - 2) + negHolderNorm (-κ) (S n t - v t)) atTop
        (𝓝 (2 * R (k - 2))) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := 2 * R (k - 2))).add hvlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    have hSdn := (hSd n ht).1
    calc
      _ = negHolderNorm (-κ) ((S k t - S n t) + (S n t - v t)) := by rw [sub_add_sub_cancel]
      _ ≤ negHolderNorm (-κ) (S k t - S n t) + negHolderNorm (-κ) (S n t - v t) :=
        negHolderNorm_add_le_of_isDistribution hα (hSdk.sub hSdn) (hSdn.sub hvd)
      _ ≤ 2 * R (k - 2) + negHolderNorm (-κ) (S n t - v t) := by
        refine add_le_add ?_ le_rfl
        rw [← neg_sub, negHolderNorm_neg]
        exact hTail k n hn ht
  refine ⟨v, fun t ht => ⟨(hv t ht).1, (hv t ht).2.1⟩, ?_⟩
  change Tendsto (fun k => ⨆ t ∈ I, negHolderNorm (-κ) (S k t - v t)) atTop (𝓝 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR (fun _ => zero_le)
    (fun k => iSup₂_le fun t ht => hUnif k ht)

end Deterministic

/-- Internal summation step for `lemma:linear-object-convergence-soft#sum`.
Bands `A k j` (cutoff index `k`, lag band `j`) that vanish for
`k + 2 ≤ j` and stabilize for `j + 3 ≤ k` have cutoff sums converging almost surely
uniformly on `I` if measurable majorants of their time-uniform ordinary negative Hölder
norm have summable first moments, uniformly in the cutoff. -/
theorem ae_tendstoNegHolderUniformlyOn_of_dyadic_band_majorant_lintegral_le
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2) {I : Set ℝ}
    (A : ℕ → ℕ → Ω → ℝ → TestDual E) (D : ℕ → ℕ → Ω → ℝ≥0∞)
    (c : ℕ → ℝ≥0∞) (hc : ∑' j, c j ≠ ⊤)
    (hMeas : ∀ k j, AEMeasurable (D k j) P)
    (hDom : ∀ k j, ∀ᵐ ω ∂P, (⨆ t ∈ I, negHolderNorm (-κ) (A k j ω t)) ≤ D k j ω)
    (hL1 : ∀ k j, (∫⁻ ω, D k j ω ∂P) ≤ c j)
    (hZero : ∀ k j, k + 2 ≤ j → ∀ᵐ ω ∂P, ∀ t ∈ I, A k j ω t = 0)
    (hPlateau : ∀ k j, j + 3 ≤ k → ∀ᵐ ω ∂P, ∀ t ∈ I, A k j ω t = A (j + 3) j ω t) :
    ∃ u : Ω → ℝ → TestDual E, ∀ᵐ ω ∂P,
      (∀ t ∈ I, IsDistribution (u ω t) ∧ negHolderNorm (-κ) (u ω t) ≠ ⊤) ∧
      TendstoNegHolderUniformlyOn (-κ) I
        (fun k t => ∑ j ∈ Finset.range (k + 2), A k j ω t) (u ω) atTop := by
  let ν (k j : ℕ) (ω : Ω) : ℝ≥0∞ := supNegHolderOn κ I (A k j ω)
  let e (j : ℕ) (ω : Ω) : ℝ≥0∞ := ∑ i ∈ Finset.range 5, D (j - 1 + i) j ω
  have hem (j : ℕ) : AEMeasurable (e j) P :=
    Finset.aemeasurable_fun_sum _ (fun i _ => hMeas (j - 1 + i) j)
  have heInt (j : ℕ) : (∫⁻ ω, e j ω ∂P) ≤ 5 * c j := by
    change (∫⁻ ω, ∑ i ∈ Finset.range 5, D (j - 1 + i) j ω ∂P) ≤ 5 * c j
    rw [lintegral_finsetSum' _ (fun i _ => hMeas (j - 1 + i) j)]
    calc
      _ ≤ ∑ _i ∈ Finset.range 5, c j := Finset.sum_le_sum fun i _ => hL1 (j - 1 + i) j
      _ = 5 * c j := by simp [Finset.sum_const, nsmul_eq_mul]
  have hsum : (∫⁻ ω, ∑' j, e j ω ∂P) ≠ ⊤ := by
    rw [lintegral_tsum hem]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum heInt)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top hc
  have hFinite : ∀ᵐ ω ∂P, ∑' j, e j ω ≠ ⊤ :=
    (ae_lt_top' (AEMeasurable.tsum hem) hsum).mono fun _ h => h.ne
  have hZ : ∀ᵐ ω ∂P, ∀ k j, k + 2 ≤ j → ∀ t ∈ I, A k j ω t = 0 := by
    refine ae_all_iff.2 fun k => ae_all_iff.2 fun j => ?_
    by_cases h : k + 2 ≤ j
    · exact (hZero k j h).mono fun _ hz _ => hz
    · exact ae_of_all _ fun _ hn => (h hn).elim
  have hP : ∀ᵐ ω ∂P, ∀ k j, j + 3 ≤ k → ∀ t ∈ I, A k j ω t = A (j + 3) j ω t := by
    refine ae_all_iff.2 fun k => ae_all_iff.2 fun j => ?_
    by_cases h : j + 3 ≤ k
    · exact (hPlateau k j h).mono fun _ hp _ => hp
    · exact ae_of_all _ fun _ hk => (h hk).elim
  have hD : ∀ᵐ ω ∂P, ∀ k j, ν k j ω ≤ D k j ω :=
    ae_all_iff.2 fun k => ae_all_iff.2 (hDom k)
  have hBound : ∀ᵐ ω ∂P, ∀ k j, ν k j ω ≤ e j ω := by
    filter_upwards [hZ, hP, hD] with ω hz hp hd
    intro k j
    have hmem : ∀ i, i < 5 → ν (j - 1 + i) j ω ≤ e j ω := fun i hi =>
      (hd _ _).trans (Finset.single_le_sum (f := fun i => D (j - 1 + i) j ω)
        (fun _ _ => zero_le) (Finset.mem_range.2 hi))
    by_cases h : k + 2 ≤ j
    · have h0 : ν k j ω = 0 := by
        refine le_antisymm (supNegHolderOn_le fun t ht => le_of_eq ?_) zero_le
        rw [hz k j h t ht]
        exact (negHolderNorm_eq_zero_iff (neg_lt_zero.2 hκ)).2 rfl
      rw [h0]
      exact zero_le
    rcases le_total k (j + 3) with hk | hk
    · have hi := hmem (k - (j - 1)) (by omega)
      rwa [show j - 1 + (k - (j - 1)) = k by omega] at hi
    · have hle : ν k j ω ≤ ν (j + 3) j ω :=
        supNegHolderOn_le fun t ht => by
          rw [hp k j hk t ht]
          exact negHolderNorm_le_supNegHolderOn (A (j + 3) j ω) ht
      have hi := hmem ((j + 3) - (j - 1)) (by omega)
      rw [show j - 1 + ((j + 3) - (j - 1)) = j + 3 by omega] at hi
      exact hle.trans hi
  have hGood (ω : Ω) : ((∀ k j, k + 2 ≤ j → ∀ t ∈ I, A k j ω t = 0) ∧
      (∀ k j, j + 3 ≤ k → ∀ t ∈ I, A k j ω t = A (j + 3) j ω t) ∧
      (∀ k j, ν k j ω ≤ e j ω) ∧ ∑' j, e j ω ≠ ⊤) →
      ∃ v : ℝ → TestDual E,
        (∀ t ∈ I, IsDistribution (v t) ∧ negHolderNorm (-κ) (v t) ≠ ⊤) ∧
        TendstoNegHolderUniformlyOn (-κ) I
          (fun k t => ∑ j ∈ Finset.range (k + 2), A k j ω t) v atTop :=
    fun h => exists_negHolder_uniform_limit_of_band_bounds hκ hκ₂
      (fun k j => A k j ω) (fun j => e j ω) h.1 h.2.1 h.2.2.1 h.2.2.2
  choose u hu using fun ω => exists_imp_of_imp_exists (hGood ω)
  refine ⟨u, ?_⟩
  filter_upwards [hZ, hP, hBound, hFinite] with ω hz hp hb hfin
  exact hu ω ⟨hz, hp, hb, hfin⟩

/-- The measurable time-uniform negative Hölder norms themselves can serve
as the majorants in the dyadic cutoff summation. -/
theorem ae_tendstoNegHolderUniformlyOn_of_dyadic_band_lintegral_le
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2) {I : Set ℝ}
    (A : ℕ → ℕ → Ω → ℝ → TestDual E) (c : ℕ → ℝ≥0∞) (hc : ∑' j, c j ≠ ⊤)
    (hMeas : ∀ k j, AEMeasurable (fun ω => ⨆ t ∈ I, negHolderNorm (-κ) (A k j ω t)) P)
    (hL1 : ∀ k j, (∫⁻ ω, ⨆ t ∈ I, negHolderNorm (-κ) (A k j ω t) ∂P) ≤ c j)
    (hZero : ∀ k j, k + 2 ≤ j → ∀ᵐ ω ∂P, ∀ t ∈ I, A k j ω t = 0)
    (hPlateau : ∀ k j, j + 3 ≤ k → ∀ᵐ ω ∂P, ∀ t ∈ I, A k j ω t = A (j + 3) j ω t) :
    ∃ u : Ω → ℝ → TestDual E, ∀ᵐ ω ∂P,
      (∀ t ∈ I, IsDistribution (u ω t) ∧ negHolderNorm (-κ) (u ω t) ≠ ⊤) ∧
      TendstoNegHolderUniformlyOn (-κ) I
        (fun k t => ∑ j ∈ Finset.range (k + 2), A k j ω t) (u ω) atTop :=
  ae_tendstoNegHolderUniformlyOn_of_dyadic_band_majorant_lintegral_le hκ hκ₂ A
    (fun k j ω => ⨆ t ∈ I, negHolderNorm (-κ) (A k j ω t)) c hc hMeas
    (fun _ _ => Eventually.of_forall fun _ => le_rfl) hL1 hZero hPlateau

/-- Uniform negative Hölder convergence when the band moment bounds decay geometrically. -/
theorem ae_tendstoNegHolderUniformlyOn_of_dyadic_band_lintegral_le_geometric
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2) {I : Set ℝ}
    (A : ℕ → ℕ → Ω → ℝ → TestDual E) {M r : ℝ} (hM : 0 ≤ M) (hr0 : 0 ≤ r) (hr : r < 1)
    (hMeas : ∀ k j, AEMeasurable (fun ω => ⨆ t ∈ I, negHolderNorm (-κ) (A k j ω t)) P)
    (hL1 : ∀ k j, (∫⁻ ω, ⨆ t ∈ I, negHolderNorm (-κ) (A k j ω t) ∂P) ≤
      ENNReal.ofReal (M * r ^ j))
    (hZero : ∀ k j, k + 2 ≤ j → ∀ᵐ ω ∂P, ∀ t ∈ I, A k j ω t = 0)
    (hPlateau : ∀ k j, j + 3 ≤ k → ∀ᵐ ω ∂P, ∀ t ∈ I, A k j ω t = A (j + 3) j ω t) :
    ∃ u : Ω → ℝ → TestDual E, ∀ᵐ ω ∂P,
      (∀ t ∈ I, IsDistribution (u ω t) ∧ negHolderNorm (-κ) (u ω t) ≠ ⊤) ∧
      TendstoNegHolderUniformlyOn (-κ) I
        (fun k t => ∑ j ∈ Finset.range (k + 2), A k j ω t) (u ω) atTop := by
  refine ae_tendstoNegHolderUniformlyOn_of_dyadic_band_lintegral_le hκ hκ₂ A
    (fun j => ENNReal.ofReal (M * r ^ j)) ?_ hMeas hL1 hZero hPlateau
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg hM (pow_nonneg hr0 j))
    ((summable_geometric_of_lt_one hr0 hr).mul_left M)]
  exact ENNReal.ofReal_ne_top

private theorem tendsto_negHolderNorm_sub_at_time
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {κ : ℝ} {I : Set ℝ} {F : ℕ → ℝ → TestDual E} {u : ℝ → TestDual E} {t : ℝ}
    (ht : t ∈ I) (hUniform : TendstoNegHolderUniformlyOn (-κ) I F u atTop) :
    Tendsto (fun n => negHolderNorm (-κ) (F n t - u t)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUniform
    (fun _ => zero_le) fun n => negHolderNorm_le_supNegHolderOn (F n - u) ht

/-- At each time in the convergence interval, a uniform negative Hölder
limit gives convergence of all smooth test evaluations. -/
theorem tendsto_apply_of_negHolderUniformLimit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2)
    {I : Set ℝ} {F : ℕ → ℝ → TestDual E} {u : ℝ → TestDual E} {t : ℝ}
    (ht : t ∈ I) (hUniform : TendstoNegHolderUniformlyOn (-κ) I F u atTop)
    (φ : testFunctions) : Tendsto (fun n => F n t φ) atTop (𝓝 (u t φ)) := by
  let d (n : ℕ) := negHolderNorm (-κ) (F n t - u t)
  have hPoint : Tendsto d atTop (𝓝 0) := tendsto_negHolderNorm_sub_at_time ht hUniform
  have hFinite : ∀ᶠ n in atTop, d n ≠ ⊤ :=
    ((ENNReal.tendsto_nhds_zero.mp hPoint) 1 one_pos).mono fun n hn =>
      ne_top_of_le_ne_top ENNReal.one_ne_top hn
  have hReal : Tendsto (fun n => (d n).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hPoint
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hUpper := (hReal.const_mul negNormOrderConst).mul_const (cNorm 6 φ)
  rw [mul_zero, zero_mul] at hUpper
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hUpper
  filter_upwards [hFinite] with n hn
  simpa only [d, LinearMap.sub_apply] using
    norm_apply_le_negHolderNorm_mul_cNorm hκ hκ₂ hn φ

/-- At a fixed time in the uniform convergence interval, convergence on the
countable torus modes identifies the negative Hölder limit with the tested
distribution. Little Hölder regularity then passes from the approximants. -/
theorem mem_negHolderSpace_of_uniformLimit_of_trig_tests
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2)
    {I : Set ℝ} {F : ℕ → ℝ → TestDual E} {u : ℝ → TestDual E} {t : ℝ} (ht : t ∈ I)
    (hF : ∀ n, F n t ∈ negHolderSpace (-κ)) (hu : IsDistribution (u t))
    (hUniform : TendstoNegHolderUniformlyOn (-κ) I F u atTop)
    {ψ : TestDual E} (hψ : IsDistribution ψ)
    (hCos : ∀ k, Tendsto (fun n => F n t (trigCos k)) atTop (𝓝 (ψ (trigCos k))))
    (hSin : ∀ k, Tendsto (fun n => F n t (trigSin k)) atTop (𝓝 (ψ (trigSin k)))) :
    u t = ψ ∧ ψ ∈ negHolderSpace (-κ) := by
  have hApply := tendsto_apply_of_negHolderUniformLimit hκ hκ₂ ht hUniform
  have hEq : u t = ψ := by
    apply sub_eq_zero.mp
    apply (hu.sub hψ).eq_zero_of_forall_trig_apply_zero
    · intro k
      exact sub_eq_zero.mpr (tendsto_nhds_unique (hApply (trigCos k)) (hCos k))
    · intro k
      exact sub_eq_zero.mpr (tendsto_nhds_unique (hApply (trigSin k)) (hSin k))
  refine ⟨hEq, ?_⟩
  rw [← hEq]
  exact mem_negHolderSpace_of_tendsto_negHolderNorm (neg_lt_zero.mpr hκ) hF hu
    (tendsto_negHolderNorm_sub_at_time ht hUniform)

/-- On a finite measure space, convergence in measure of the countable torus tests
is enough to identify an almost sure negative Hölder limit with the tested distribution. -/
theorem ae_eq_and_mem_negHolderSpace_of_uniformLimit_of_trig_tests_in_measure
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2) {I : Set ℝ} {t : ℝ} (ht : t ∈ I)
    {F : ℕ → Ω → ℝ → TestDual E} {u : Ω → ℝ → TestDual E} {ψ : Ω → TestDual E}
    (hF : ∀ᵐ ω ∂P, ∀ n, F n ω t ∈ negHolderSpace (-κ))
    (hψ : ∀ᵐ ω ∂P, IsDistribution (ψ ω))
    (hu : ∀ᵐ ω ∂P, IsDistribution (u ω t) ∧
      TendstoNegHolderUniformlyOn (-κ) I (fun n => F n ω) (u ω) atTop)
    (hCosMeas : ∀ k n, AEStronglyMeasurable (fun ω => F n ω t (trigCos k)) P)
    (hSinMeas : ∀ k n, AEStronglyMeasurable (fun ω => F n ω t (trigSin k)) P)
    (hCos : ∀ k, TendstoInMeasure P (fun n ω => F n ω t (trigCos k)) atTop
      (fun ω => ψ ω (trigCos k)))
    (hSin : ∀ k, TendstoInMeasure P (fun n ω => F n ω t (trigSin k)) atTop
      (fun ω => ψ ω (trigSin k))) :
    ∀ᵐ ω ∂P, u ω t = ψ ω ∧ ψ ω ∈ negHolderSpace (-κ) := by
  have hTest (φ : testFunctions)
      (hMeas : ∀ n, AEStronglyMeasurable (fun ω => F n ω t φ) P)
      (hLimit : TendstoInMeasure P (fun n ω => F n ω t φ) atTop (fun ω => ψ ω φ)) :
      ∀ᵐ ω ∂P, Tendsto (fun n => F n ω t φ) atTop (𝓝 (ψ ω φ)) := by
    have hU := hu.mono fun ω h => tendsto_apply_of_negHolderUniformLimit hκ hκ₂ ht h.2 φ
    have hEq := tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_ae hMeas hU) hLimit
    filter_upwards [hU, hEq] with ω hω he
    rwa [← he]
  filter_upwards [hF, hψ, hu,
    ae_all_iff.2 fun k => hTest (trigCos k) (hCosMeas k) (hCos k),
    ae_all_iff.2 fun k => hTest (trigSin k) (hSinMeas k) (hSin k)]
    with ω hFω hψω huω hcos hsin
  exact mem_negHolderSpace_of_uniformLimit_of_trig_tests hκ hκ₂ ht hFω huω.1 huω.2
    hψω hcos hsin

end YangMillsGlobal

end
