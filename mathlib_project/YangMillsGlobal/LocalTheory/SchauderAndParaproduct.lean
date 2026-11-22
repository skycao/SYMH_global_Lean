module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Finset.Max

/-! # Dyadic summation for Schauder and paraproduct estimates

Internal helpers for issue #105, from `Yang-Mills_Global.tex` §7.2–7.3
(L8676–8685, L8902–8917, L8995–9015, and L9114–9126).
-/

public section

open scoped BigOperators

namespace YangMillsGlobal

private theorem dyadic_rpow_eq_pow (m : ℕ) (a : ℝ) :
    ((2 : ℝ) ^ m) ^ a = ((2 : ℝ) ^ a) ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]

/-- Internal (L8676–8685, weighted Schauder, case `K ∼ N ≲ M`; also every `∑_{M ≥ N_lo} M^{-b}`
of §7.3): the dyadic tail `∑_{2^m ≥ x} (2^m)^{-b}` is at most `C x^{-b}` for `b > 0`, uniformly
in the lower cutoff `x > 0` (geometric series from the least dyadic `≥ x`;
`C = (1 - 2^{-b})⁻¹`). -/
theorem sum_dyadic_tail_rpow_neg_le {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → ∀ L : ℕ,
      (∑ m ∈ (Finset.range L).filter (fun m => x ≤ (2 : ℝ) ^ m), ((2 : ℝ) ^ m) ^ (-b)) ≤
        C * x ^ (-b) := by
  have hq : (2 : ℝ) ^ (-b) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hb)
  have hC : 0 < (1 - (2 : ℝ) ^ (-b))⁻¹ := inv_pos.mpr (sub_pos.mpr hq)
  refine ⟨_, hC, ?_⟩
  intro x hx L
  let s := (Finset.range L).filter (fun m => x ≤ (2 : ℝ) ^ m)
  change (∑ m ∈ s, ((2 : ℝ) ^ m) ^ (-b)) ≤ _
  by_cases hs : s.Nonempty
  · let k := s.min' hs
    have hk : x ≤ (2 : ℝ) ^ k := (Finset.mem_filter.mp (s.min'_mem hs)).2
    have hsub : s ⊆ Finset.Ico k L := by
      intro m hm
      exact Finset.mem_Ico.mpr ⟨s.min'_le m hm, Finset.mem_range.mp (Finset.mem_filter.mp hm).1⟩
    calc
      (∑ m ∈ s, ((2 : ℝ) ^ m) ^ (-b))
          ≤ ∑ m ∈ Finset.Ico k L, ((2 : ℝ) ^ m) ^ (-b) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ ≤ ((2 : ℝ) ^ (-b)) ^ k / (1 - (2 : ℝ) ^ (-b)) := by
        simp only [dyadic_rpow_eq_pow]
        exact geom_sum_Ico_le_of_lt_one (by positivity) hq
      _ ≤ (1 - (2 : ℝ) ^ (-b))⁻¹ * x ^ (-b) := by
        rw [← dyadic_rpow_eq_pow, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hx hk (by linarith)) hC.le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
    positivity

/-- Internal (companion of `sum_dyadic_tail_rpow_neg_le`, used in the §7.3 summation cores):
the dyadic head `∑_{2^m ≤ x} (2^m)^a` is at most `C x^a` for `a > 0`, uniformly in `x > 0`. -/
theorem sum_dyadic_head_rpow_le {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → ∀ L : ℕ,
      (∑ m ∈ (Finset.range L).filter (fun m => (2 : ℝ) ^ m ≤ x), ((2 : ℝ) ^ m) ^ a) ≤
        C * x ^ a := by
  have hq : (2 : ℝ) ^ (-a) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos ha)
  have hC : 0 < (1 - (2 : ℝ) ^ (-a))⁻¹ := inv_pos.mpr (sub_pos.mpr hq)
  refine ⟨_, hC, ?_⟩
  intro x hx L
  let s := (Finset.range L).filter (fun m => (2 : ℝ) ^ m ≤ x)
  change (∑ m ∈ s, ((2 : ℝ) ^ m) ^ a) ≤ _
  by_cases hs : s.Nonempty
  · let k := s.max' hs
    have hk : (2 : ℝ) ^ k ≤ x := (Finset.mem_filter.mp (s.max'_mem hs)).2
    have hsub : s ⊆ Finset.range (k + 1) := fun m hm =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (s.le_max' m hm))
    calc
      (∑ m ∈ s, ((2 : ℝ) ^ m) ^ a) ≤ ∑ m ∈ Finset.range (k + 1), ((2 : ℝ) ^ m) ^ a :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ = ((2 : ℝ) ^ k) ^ a * ∑ m ∈ Finset.range (k + 1), ((2 : ℝ) ^ (-a)) ^ m := by
        rw [← Finset.sum_range_reflect (fun m => ((2 : ℝ) ^ m) ^ a), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        have hmk := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
        have hpow : ((2 : ℝ) ^ a) ^ k = ((2 : ℝ) ^ a) ^ (k - m) * ((2 : ℝ) ^ a) ^ m := by
          rw [← pow_add, Nat.sub_add_cancel hmk]
        simp only [Nat.add_sub_cancel, dyadic_rpow_eq_pow]
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_pow, hpow,
          mul_inv_cancel_right₀ (by positivity : ((2 : ℝ) ^ a) ^ m ≠ 0)]
      _ ≤ (1 - (2 : ℝ) ^ (-a))⁻¹ * x ^ a := by
        have hgeom : (∑ m ∈ Finset.range (k + 1), ((2 : ℝ) ^ (-a)) ^ m) ≤
            (1 - (2 : ℝ) ^ (-a))⁻¹ := by
          rw [← one_div, le_div_iff₀ (sub_pos.mpr hq), geom_sum_mul_neg]
          exact sub_le_self _ (by positivity)
        rw [mul_comm _ (x ^ a)]
        exact mul_le_mul (Real.rpow_le_rpow (by positivity) hk ha.le) hgeom
          (Finset.sum_nonneg (by intros; positivity)) (Real.rpow_nonneg hx.le _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
    positivity

private theorem sum_dyadic_rpow_le_of_subset {s t : Finset ℕ} {a B : ℝ} (hst : s ⊆ t)
    (h : (∑ m ∈ t, ((2 : ℝ) ^ m) ^ a) ≤ B) : (∑ m ∈ s, ((2 : ℝ) ^ m) ^ a) ≤ B :=
  (Finset.sum_le_sum_of_subset_of_nonneg hst (by intros; positivity)).trans h

/-- Internal: summing `min(X, 2^n) (2^n)^{-e}` over dyadic indices gives a bound of
order `X^{1-e}` for `0 < e < 1`, uniformly over finite subsets. -/
theorem sum_dyadic_min_rpow_neg_le {e : ℝ} (he : 0 < e) (he' : e < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 0 < X → ∀ (L : ℕ) (s : Finset ℕ), s ⊆ Finset.range L →
      (∑ n ∈ s, min X ((2 : ℝ) ^ n) * ((2 : ℝ) ^ n) ^ (-e)) ≤ C * X ^ (1 - e) := by
  classical
  obtain ⟨A, hA, boundHead⟩ := sum_dyadic_head_rpow_le (sub_pos.mpr he')
  obtain ⟨B, hB, boundTail⟩ := sum_dyadic_tail_rpow_neg_le he
  refine ⟨A + B, add_pos hA hB, ?_⟩
  intro X hX L s hs
  let p : ℕ → Prop := fun n => (2 : ℝ) ^ n ≤ X
  rw [← Finset.sum_filter_add_sum_filter_not s p]
  have hhead : (∑ n ∈ s.filter p, min X ((2 : ℝ) ^ n) * ((2 : ℝ) ^ n) ^ (-e)) ≤
      A * X ^ (1 - e) := by
    calc
      _ = ∑ n ∈ s.filter p, ((2 : ℝ) ^ n) ^ (1 - e) := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [min_eq_right (Finset.mem_filter.mp hn).2, sub_eq_add_neg,
          Real.rpow_add (by positivity), Real.rpow_one]
      _ ≤ _ := sum_dyadic_rpow_le_of_subset
        (fun n hn => Finset.mem_filter.mpr ⟨hs (Finset.mem_filter.mp hn).1,
          (Finset.mem_filter.mp hn).2⟩) (boundHead X hX L)
  have htail : (∑ n ∈ s.filter (fun n => ¬ p n),
      min X ((2 : ℝ) ^ n) * ((2 : ℝ) ^ n) ^ (-e)) ≤ B * X ^ (1 - e) := by
    calc
      _ = X * ∑ n ∈ s.filter (fun n => ¬ p n), ((2 : ℝ) ^ n) ^ (-e) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n hn
        rw [min_eq_left (le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hn).2))]
      _ ≤ X * (B * X ^ (-e)) := by
        apply mul_le_mul_of_nonneg_left _ hX.le
        exact sum_dyadic_rpow_le_of_subset (fun n hn => Finset.mem_filter.mpr
          ⟨hs (Finset.mem_filter.mp hn).1, le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hn).2)⟩)
          (boundTail X hX L)
      _ = _ := by rw [sub_eq_add_neg, Real.rpow_add hX, Real.rpow_one]; ring
  rw [add_mul]
  exact add_le_add hhead htail

/-- Internal (L8902–8917, `local:eq-product-estimate-p1` of `local:lem-product-estimate`):
with `η = η₁ + η₂` and the printed exponent conditions `0 < α, β < 1`, `α + β > 1`,
`γ + ν - η < β - 1`,
`sup_{K ≥ N_lo} ∑_{M,N ≥ N_lo} min(N, max(K, M)) K^{γ+ν-η} M^{-α} N^{-β} ≲ N_lo^{1+γ+ν-η-α-β}`.
Sum in `N` gives `max(K,M)^{1-β}` (`0 < β < 1`); sum in `M` gives
`K^{1+γ+ν-η-β} N_lo^{-α} + K^{γ+ν-η} N_lo^{1-α-β}` (`α > 0`, `α + β > 1`); both `K`-exponents
are negative. -/
theorem sum_dyadic_product_estimate_le {α β γ ν η : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hβ' : β < 1) (hαβ : 1 < α + β) (hγ : γ + ν - η < β - 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ Nlo : ℝ, 1 ≤ Nlo → ∀ K : ℝ, Nlo ≤ K → ∀ L : ℕ,
      (∑ m ∈ (Finset.range L).filter (fun m => Nlo ≤ (2 : ℝ) ^ m),
        ∑ n ∈ (Finset.range L).filter (fun n => Nlo ≤ (2 : ℝ) ^ n),
          (min ((2 : ℝ) ^ n) (max K ((2 : ℝ) ^ m)) * K ^ (γ + ν - η) *
            ((2 : ℝ) ^ m) ^ (-α) * ((2 : ℝ) ^ n) ^ (-β))) ≤
        C * Nlo ^ (1 + γ + ν - η - α - β) := by
  obtain ⟨A, hA, boundMin⟩ := sum_dyadic_min_rpow_neg_le hβ hβ'
  obtain ⟨B, hB, boundTailα⟩ := sum_dyadic_tail_rpow_neg_le hα
  obtain ⟨D, hD, boundTailαβ⟩ := sum_dyadic_tail_rpow_neg_le (sub_pos.mpr hαβ)
  refine ⟨A * (B + D), mul_pos hA (add_pos hB hD), ?_⟩
  intro Nlo hNlo K hK L
  have hNlo' : 0 < Nlo := zero_lt_one.trans_le hNlo
  have hK' : 0 < K := hNlo'.trans_le hK
  let d := fun m : ℕ => (2 : ℝ) ^ m
  let s := (Finset.range L).filter (fun m => Nlo ≤ d m)
  let r := γ + ν - η
  let p := 1 + γ + ν - η - α - β
  have hLeft : K ^ (r + (1 - β)) ≤ Nlo ^ (r + (1 - β)) :=
    Real.rpow_le_rpow_of_nonpos hNlo' hK (by dsimp [r]; linarith)
  have hRight : K ^ r ≤ Nlo ^ r :=
    Real.rpow_le_rpow_of_nonpos hNlo' hK (by dsimp [r]; linarith)
  have hterm (m : ℕ) : (max K (d m)) ^ (1 - β) * K ^ r * d m ^ (-α) ≤
      Nlo ^ (r + (1 - β)) * d m ^ (-α) + Nlo ^ r * d m ^ (-(α + β - 1)) := by
    have hmax : (max K (d m)) ^ (1 - β) ≤ K ^ (1 - β) + d m ^ (1 - β) := by
      rcases le_total K (d m) with hKm | hmK
      · rw [max_eq_right hKm]
        exact le_add_of_nonneg_left (Real.rpow_nonneg hK'.le _)
      · rw [max_eq_left hmK]
        exact le_add_of_nonneg_right (by positivity)
    have hm : 0 < d m := by dsimp [d]; positivity
    have hexp : d m ^ (1 - β) * d m ^ (-α) = d m ^ (-(α + β - 1)) := by
      rw [← Real.rpow_add hm]
      congr 1
      ring
    calc
      _ ≤ (K ^ (1 - β) + d m ^ (1 - β)) * K ^ r * d m ^ (-α) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmax (Real.rpow_nonneg hK'.le _))
          (Real.rpow_nonneg hm.le _)
      _ = K ^ (r + (1 - β)) * d m ^ (-α) + K ^ r * d m ^ (-(α + β - 1)) := by
        rw [Real.rpow_add hK', ← hexp]
        ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hLeft (Real.rpow_nonneg hm.le _))
        (mul_le_mul_of_nonneg_right hRight (Real.rpow_nonneg hm.le _))
  change (∑ m ∈ s, ∑ n ∈ s,
    min (d n) (max K (d m)) * K ^ r * d m ^ (-α) * d n ^ (-β)) ≤ _
  calc
    _ ≤ ∑ m ∈ s, A * (Nlo ^ (r + (1 - β)) * d m ^ (-α) +
        Nlo ^ r * d m ^ (-(α + β - 1))) := by
      apply Finset.sum_le_sum
      intro m _
      have hm : 0 < d m := by dsimp [d]; positivity
      calc
        _ = (K ^ r * d m ^ (-α)) * ∑ n ∈ s, min (max K (d m)) (d n) * d n ^ (-β) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n _
          rw [min_comm (d n)]
          ring
        _ ≤ (K ^ r * d m ^ (-α)) * (A * (max K (d m)) ^ (1 - β)) :=
          mul_le_mul_of_nonneg_left
            (boundMin _ (hK'.trans_le (le_max_left _ _)) L s (Finset.filter_subset _ _))
            (mul_nonneg (Real.rpow_nonneg hK'.le _) (Real.rpow_nonneg hm.le _))
        _ = A * ((max K (d m)) ^ (1 - β) * K ^ r * d m ^ (-α)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hterm m) hA.le
    _ = A * (Nlo ^ (r + (1 - β)) * (∑ m ∈ s, d m ^ (-α)) +
        Nlo ^ r * (∑ m ∈ s, d m ^ (-(α + β - 1)))) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ A * (Nlo ^ (r + (1 - β)) * (B * Nlo ^ (-α)) +
        Nlo ^ r * (D * Nlo ^ (-(α + β - 1)))) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (boundTailα Nlo hNlo' L) (Real.rpow_nonneg hNlo'.le _))
        (mul_le_mul_of_nonneg_left (boundTailαβ Nlo hNlo' L) (Real.rpow_nonneg hNlo'.le _))) hA.le
    _ = A * (B + D) * Nlo ^ p := by
      have hp₁ : Nlo ^ (r + (1 - β)) * Nlo ^ (-α) = Nlo ^ p := by
        rw [← Real.rpow_add hNlo']
        congr 1
        dsimp [r, p]
        ring
      have hp₂ : Nlo ^ r * Nlo ^ (-(α + β - 1)) = Nlo ^ p := by
        rw [← Real.rpow_add hNlo']
        congr 1
        dsimp [r, p]
        ring
      calc
        _ = A * (B * (Nlo ^ (r + (1 - β)) * Nlo ^ (-α)) +
            D * (Nlo ^ r * Nlo ^ (-(α + β - 1)))) := by ring
        _ = _ := by rw [hp₁, hp₂]; ring

private theorem sum_dyadic_low_high_head_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ Nlo N : ℝ, 1 ≤ N → ∀ L : ℕ,
      (∑ m ∈ (Finset.range L).filter
        (fun m => Nlo ≤ (2 : ℝ) ^ m ∧ (2 : ℝ) ^ m ≤ N ^ t), ((2 : ℝ) ^ m) ^ a) ≤
        C * N ^ (t * a) := by
  obtain ⟨C, hC, boundHead⟩ := sum_dyadic_head_rpow_le ha
  refine ⟨C, hC, ?_⟩
  intro Nlo N hN L
  rw [Real.rpow_mul (zero_le_one.trans hN)]
  exact sum_dyadic_rpow_le_of_subset
    (fun m hm => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1,
      (Finset.mem_filter.mp hm).2.2⟩)
    (boundHead _ (zero_lt_one.trans_le (Real.one_le_rpow hN ht)) L)

private theorem sum_dyadic_low_high_powers_le {a β r θ : ℝ} (ha : 0 < a)
    (hθ' : θ < 1) (hβ : (1 - θ) * a < β) (hr : r ≤ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ Nlo : ℝ, 1 ≤ Nlo → ∀ K : ℝ, Nlo ≤ K → ∀ L : ℕ,
      (∑ n ∈ (Finset.range L).filter (fun n => Nlo ≤ (2 : ℝ) ^ n),
        ∑ m ∈ (Finset.range L).filter
            (fun m => Nlo ≤ (2 : ℝ) ^ m ∧ (2 : ℝ) ^ m ≤ ((2 : ℝ) ^ n) ^ (1 - θ)),
          (K ^ r * ((2 : ℝ) ^ m) ^ a * ((2 : ℝ) ^ n) ^ (-β))) ≤
        C * Nlo ^ (r + (1 - θ) * a - β) := by
  obtain ⟨A, hA, boundHead⟩ := sum_dyadic_low_high_head_le ha (sub_nonneg.mpr hθ'.le)
  obtain ⟨B, hB, boundTail⟩ := sum_dyadic_tail_rpow_neg_le (sub_pos.mpr hβ)
  refine ⟨A * B, mul_pos hA hB, ?_⟩
  intro Nlo hNlo K hK L
  have hNlo' : 0 < Nlo := zero_lt_one.trans_le hNlo
  have hK' : 0 < K := hNlo'.trans_le hK
  let d := fun n : ℕ => (2 : ℝ) ^ n
  let s := (Finset.range L).filter (fun n => Nlo ≤ d n)
  let t := fun n => (Finset.range L).filter (fun m => Nlo ≤ d m ∧ d m ≤ d n ^ (1 - θ))
  let b := β - (1 - θ) * a
  change (∑ n ∈ s, ∑ m ∈ t n, K ^ r * d m ^ a * d n ^ (-β)) ≤ _
  calc
    _ ≤ ∑ n ∈ s, (A * K ^ r) * d n ^ (-b) := by
      apply Finset.sum_le_sum
      intro n _
      have hn : 0 < d n := by dsimp [d]; positivity
      calc
        _ = (K ^ r * d n ^ (-β)) * ∑ m ∈ t n, d m ^ a := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro m _
          ring
        _ ≤ (K ^ r * d n ^ (-β)) * (A * d n ^ ((1 - θ) * a)) :=
          mul_le_mul_of_nonneg_left (boundHead Nlo (d n) (one_le_pow₀ (by norm_num)) L)
            (by positivity)
        _ = (A * K ^ r) * d n ^ (-b) := by
          have hexp : d n ^ (-β) * d n ^ ((1 - θ) * a) = d n ^ (-b) := by
            rw [← Real.rpow_add hn]
            congr 1
            dsimp [b]
            ring
          rw [← hexp]
          ring
    _ = (A * K ^ r) * ∑ n ∈ s, d n ^ (-b) := (Finset.mul_sum ..).symm
    _ ≤ (A * K ^ r) * (B * Nlo ^ (-b)) :=
      mul_le_mul_of_nonneg_left (boundTail Nlo hNlo' L) (by positivity)
    _ ≤ (A * Nlo ^ r) * (B * Nlo ^ (-b)) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hNlo' hK hr) hA.le) (by positivity)
    _ = A * B * Nlo ^ (r + (1 - θ) * a - β) := by
      have hexp : Nlo ^ r * Nlo ^ (-b) = Nlo ^ (r + (1 - θ) * a - β) := by
        rw [← Real.rpow_add hNlo']
        congr 1
        dsimp [b]
        ring
      rw [← hexp]
      ring

/-- Internal (L9000–9015, `local:eq-low-high-p2` of `local:lem-low-high`, with the factor
`min(max(K, M), N) ≤ min(K, N) + M` of (e2), whose `M`-part is "treated as in (e1)"): under the
exponent conditions `0 < θ < 1`, `α < 0`, `β < 1`, `γ + ν - η < 0`, `(1-θ)α + β > 1 - θ` and
`(1-θ)α + β > 1 + γ + ν - η`,
`sup_{K ≥ N_lo} ∑_{M ≤ N^{1-θ}} min(max(K, M), N) K^{γ+ν-η} M^{-α} N^{-β}
  ≲ N_lo^{1+γ+ν-η-(1-θ)α-β}`.
For the `min(K, N)` part, the sum in `M` gives `N^{-(1-θ)α}`; with `e = (1-θ)α + β ∈ (1-θ, 1)`
the sum in `N` gives `K^{1+γ+ν-η-e}`, whose exponent is negative. The `M` part is bounded by
`N_lo^{p-θ} ≤ N_lo^p`. -/
theorem sum_dyadic_low_high_le {α β γ ν η θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) (hα : α < 0)
    (hβ' : β < 1) (hγ : γ + ν - η < 0) (h₁ : 1 - θ < (1 - θ) * α + β)
    (h₂ : 1 + γ + ν - η < (1 - θ) * α + β) :
    ∃ C : ℝ, 0 < C ∧ ∀ Nlo : ℝ, 1 ≤ Nlo → ∀ K : ℝ, Nlo ≤ K → ∀ L : ℕ,
      (∑ n ∈ (Finset.range L).filter (fun n => Nlo ≤ (2 : ℝ) ^ n),
        ∑ m ∈ (Finset.range L).filter
            (fun m => Nlo ≤ (2 : ℝ) ^ m ∧ (2 : ℝ) ^ m ≤ ((2 : ℝ) ^ n) ^ (1 - θ)),
          (min (max K ((2 : ℝ) ^ m)) ((2 : ℝ) ^ n) * K ^ (γ + ν - η) *
            ((2 : ℝ) ^ m) ^ (-α) * ((2 : ℝ) ^ n) ^ (-β))) ≤
        C * Nlo ^ (1 + γ + ν - η - (1 - θ) * α - β) := by
  let e := (1 - θ) * α + β
  let r := γ + ν - η
  let p := 1 + γ + ν - η - (1 - θ) * α - β
  have he : 0 < e := (sub_pos.mpr hθ').trans h₁
  have he' : e < 1 := by
    dsimp [e]
    linarith [mul_neg_of_pos_of_neg (sub_pos.mpr hθ') hα]
  have hgap : (1 - θ) * (1 - α) < β := by nlinarith only [h₁]
  obtain ⟨A, hA, boundHead⟩ :=
    sum_dyadic_low_high_head_le (neg_pos.mpr hα) (sub_nonneg.mpr hθ'.le)
  obtain ⟨B, hB, boundMin⟩ := sum_dyadic_min_rpow_neg_le he he'
  obtain ⟨D, hD, boundLow⟩ := sum_dyadic_low_high_powers_le
    (a := 1 - α) (by linarith) hθ' hgap hγ.le
  refine ⟨A * B + D, add_pos (mul_pos hA hB) hD, ?_⟩
  intro Nlo hNlo K hK L
  have hNlo' : 0 < Nlo := zero_lt_one.trans_le hNlo
  have hK' := hNlo'.trans_le hK
  let d := fun n : ℕ => (2 : ℝ) ^ n
  let s := (Finset.range L).filter (fun n => Nlo ≤ d n)
  let t := fun n => (Finset.range L).filter (fun m => Nlo ≤ d m ∧ d m ≤ d n ^ (1 - θ))
  let main := fun n m => min K (d n) * K ^ r * d m ^ (-α) * d n ^ (-β)
  let deriv := fun n m => K ^ r * d m ^ (1 - α) * d n ^ (-β)
  have hmain : (∑ n ∈ s, ∑ m ∈ t n, main n m) ≤ A * B * Nlo ^ p := by
    calc
      _ ≤ ∑ n ∈ s, (A * K ^ r) * (min K (d n) * d n ^ (-e)) := by
        apply Finset.sum_le_sum
        intro n _
        have hn : 0 < d n := by dsimp [d]; positivity
        have hexp : d n ^ (-β) * d n ^ ((1 - θ) * (-α)) = d n ^ (-e) := by
          rw [← Real.rpow_add hn]
          congr 1
          dsimp [e]
          ring
        calc
          _ = (min K (d n) * K ^ r * d n ^ (-β)) * ∑ m ∈ t n, d m ^ (-α) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro m _
            dsimp [main]
            ring
          _ ≤ (min K (d n) * K ^ r * d n ^ (-β)) * (A * d n ^ ((1 - θ) * (-α))) :=
            mul_le_mul_of_nonneg_left (boundHead Nlo (d n) (one_le_pow₀ (by norm_num)) L)
              (by positivity)
          _ = _ := by rw [← hexp]; ring
      _ = (A * K ^ r) * ∑ n ∈ s, min K (d n) * d n ^ (-e) := (Finset.mul_sum ..).symm
      _ ≤ (A * K ^ r) * (B * K ^ (1 - e)) :=
        mul_le_mul_of_nonneg_left (boundMin K hK' L s (Finset.filter_subset _ _)) (by positivity)
      _ = A * B * K ^ p := by
        have hexp : r + (1 - e) = p := by dsimp [r, e, p]; ring
        rw [← hexp, Real.rpow_add hK']
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hNlo' hK (by dsimp [p]; linarith)) (mul_nonneg hA.le hB.le)
  have hderiv : (∑ n ∈ s, ∑ m ∈ t n, deriv n m) ≤ D * Nlo ^ p :=
    (boundLow Nlo hNlo K hK L).trans <| mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hNlo (by dsimp [r, p]; nlinarith only [hθ])) hD.le
  change (∑ n ∈ s, ∑ m ∈ t n, min (max K (d m)) (d n) * K ^ r * d m ^ (-α) *
    d n ^ (-β)) ≤ (A * B + D) * Nlo ^ p
  calc
    _ ≤ ∑ n ∈ s, ∑ m ∈ t n, (main n m + deriv n m) := by
      apply Finset.sum_le_sum
      intro n _
      apply Finset.sum_le_sum
      intro m _
      have hm : 0 < d m := by dsimp [d]; positivity
      have hn : 0 < d n := by dsimp [d]; positivity
      have hmin : min (max K (d m)) (d n) ≤ min K (d n) + d m := by
        rcases le_total K (d m) with hKm | hmK
        · rw [max_eq_right hKm]
          exact (min_le_left _ _).trans (le_add_of_nonneg_left (le_min hK'.le hn.le))
        · rw [max_eq_left hmK]
          exact le_add_of_nonneg_right hm.le
      calc
        _ ≤ (min K (d n) + d m) * K ^ r * d m ^ (-α) * d n ^ (-β) := by gcongr
        _ = _ := by
          dsimp [main, deriv]
          rw [sub_eq_add_neg 1 α, Real.rpow_add hm, Real.rpow_one]
          ring
    _ = (∑ n ∈ s, ∑ m ∈ t n, main n m) + ∑ n ∈ s, ∑ m ∈ t n, deriv n m := by
      simp only [Finset.sum_add_distrib]
    _ ≤ _ := by rw [add_mul]; exact add_le_add hmain hderiv

/-- Internal (L8995–9003, `local:eq-low-high-p1` of `local:lem-low-high`, estimate (e1), whose
computation the source omits): under `θ < 1`, `α < 0`, `γ + ν - η < 0` and
`(1-θ)α + β > 1 - θ`,
`sup_{K ≥ N_lo} ∑_{M ≤ N^{1-θ}} K^{γ+ν-η} M^{1-α} N^{-β} ≲ N_lo^{γ+ν-η+(1-θ)(1-α)-β}`. -/
theorem sum_dyadic_low_high_deriv_low_le {α β γ ν η θ : ℝ} (hθ' : θ < 1) (hα : α < 0)
    (hγ : γ + ν - η < 0) (h₁ : 1 - θ < (1 - θ) * α + β) :
    ∃ C : ℝ, 0 < C ∧ ∀ Nlo : ℝ, 1 ≤ Nlo → ∀ K : ℝ, Nlo ≤ K → ∀ L : ℕ,
      (∑ n ∈ (Finset.range L).filter (fun n => Nlo ≤ (2 : ℝ) ^ n),
        ∑ m ∈ (Finset.range L).filter
            (fun m => Nlo ≤ (2 : ℝ) ^ m ∧ (2 : ℝ) ^ m ≤ ((2 : ℝ) ^ n) ^ (1 - θ)),
          (K ^ (γ + ν - η) * ((2 : ℝ) ^ m) ^ (1 - α) * ((2 : ℝ) ^ n) ^ (-β))) ≤
        C * Nlo ^ (γ + ν - η + (1 - θ) * (1 - α) - β) := by
  exact sum_dyadic_low_high_powers_le (a := 1 - α) (by linarith) hθ'
    (by nlinarith only [h₁]) hγ.le

/-- Internal (L9114–9126, `local:eq-high-high-p2` of `local:lem-high-high`): under the printed
conditions `α < 0`, `0 < β < 1`, `α + (1-θ)β > max(0, γ + ν - η + 1)` (with `0 < θ < 1`), the
resonant sum over `M ∼_θ N` (neither `M ≤ N^{1-θ}` nor `N ≤ M^{1-θ}`, `local:eq-ll-theta`)
`sup_{K ≥ N_lo} ∑_{M ∼_θ N} min(K, max(M, N)) K^{γ+ν-η} M^{-α} N^{-β}
  ≲ N_lo^{1+γ+ν-η-α-(1-θ)β}`.
The part `M < N` is bounded by its mirror image (`β > α`); for `M^{1-θ} < N ≤ M` the sum in `N`
gives `M^{-(1-θ)β}`, and with `e = α + (1-θ)β ∈ (0, 1)` the sum in `M` gives `K^{1+γ+ν-η-e}`. -/
theorem sum_dyadic_high_high_le {α β γ ν η θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) (hα : α < 0)
    (hβ : 0 < β) (hβ' : β < 1) (h : max 0 (γ + ν - η + 1) < α + (1 - θ) * β) :
    ∃ C : ℝ, 0 < C ∧ ∀ Nlo : ℝ, 1 ≤ Nlo → ∀ K : ℝ, Nlo ≤ K → ∀ L : ℕ,
      (∑ m ∈ (Finset.range L).filter (fun m => Nlo ≤ (2 : ℝ) ^ m),
        ∑ n ∈ (Finset.range L).filter
            (fun n => Nlo ≤ (2 : ℝ) ^ n ∧ ¬ ((2 : ℝ) ^ m ≤ ((2 : ℝ) ^ n) ^ (1 - θ)) ∧
              ¬ ((2 : ℝ) ^ n ≤ ((2 : ℝ) ^ m) ^ (1 - θ))),
          (min K (max ((2 : ℝ) ^ m) ((2 : ℝ) ^ n)) * K ^ (γ + ν - η) *
            ((2 : ℝ) ^ m) ^ (-α) * ((2 : ℝ) ^ n) ^ (-β))) ≤
        C * Nlo ^ (1 + γ + ν - η - α - (1 - θ) * β) := by
  classical
  let e := α + (1 - θ) * β
  let r := γ + ν - η
  let p := 1 + γ + ν - η - α - (1 - θ) * β
  have he : 0 < e := (le_max_left _ _).trans_lt h
  have he' : e < 1 := by
    have hβθ := mul_lt_mul_of_pos_right (sub_lt_self 1 hθ) hβ
    dsimp [e]
    linarith
  have hp : p < 0 := by
    have hr := (le_max_right 0 (γ + ν - η + 1)).trans_lt h
    dsimp [p]
    linarith
  obtain ⟨A, hA, boundTail⟩ := sum_dyadic_tail_rpow_neg_le hβ
  obtain ⟨B, hB, boundMin⟩ := sum_dyadic_min_rpow_neg_le he he'
  refine ⟨2 * (A * B), by positivity, ?_⟩
  intro Nlo hNlo K hK L
  have hNlo' : 0 < Nlo := zero_lt_one.trans_le hNlo
  have hK' := hNlo'.trans_le hK
  let d := fun n : ℕ => (2 : ℝ) ^ n
  let s := (Finset.range L).filter (fun n => Nlo ≤ d n)
  let resonant := fun m n => ¬ (d m ≤ d n ^ (1 - θ)) ∧ ¬ (d n ≤ d m ^ (1 - θ))
  let f := fun m n => min K (max (d m) (d n)) * K ^ r * d m ^ (-α) * d n ^ (-β)
  let ordered := fun m n => if resonant m n ∧ d n ≤ d m then f m n else 0
  have hswap (m n : ℕ) (hmn : d m ≤ d n) : f m n ≤ f n m := by
    have hm : 0 < d m := by dsimp [d]; positivity
    dsimp [f]
    rw [max_comm (d m) (d n)]
    have hfactor : 0 ≤ min K (max (d n) (d m)) * K ^ r := by positivity
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm.le hmn (neg_nonneg.mpr hα.le)) hfactor)
      (Real.rpow_le_rpow_of_nonpos hm hmn (neg_nonpos.mpr hβ.le)) (by positivity) (by positivity)
  have hnonneg (m n : ℕ) : 0 ≤ ordered m n := by
    dsimp [ordered]
    split
    · dsimp [f]
      positivity
    · exact le_rfl
  have htranspose : (∑ m ∈ s, ∑ n ∈ s, ordered n m) = ∑ m ∈ s, ∑ n ∈ s, ordered m n :=
    Finset.sum_comm
  have hsym : (∑ m ∈ s, ∑ n ∈ s.filter (resonant m), f m n) ≤
      2 * ∑ m ∈ s, ∑ n ∈ s, ordered m n := by
    calc
      _ = ∑ m ∈ s, ∑ n ∈ s, if resonant m n then f m n else 0 := by
        simp only [Finset.sum_filter]
      _ ≤ ∑ m ∈ s, ∑ n ∈ s, (ordered m n + ordered n m) := by
        apply Finset.sum_le_sum
        intro m _
        apply Finset.sum_le_sum
        intro n _
        by_cases hmn : resonant m n
        · rw [ite_eq_left hmn]
          rcases le_total (d n) (d m) with hnm | hle
          · have hvalue : ordered m n = f m n := ite_eq_left ⟨hmn, hnm⟩
            rw [hvalue]
            exact le_add_of_nonneg_right (hnonneg n m)
          · have hvalue : ordered n m = f n m := ite_eq_left ⟨⟨hmn.2, hmn.1⟩, hle⟩
            rw [hvalue]
            exact (hswap m n hle).trans (le_add_of_nonneg_left (hnonneg m n))
        · rw [ite_eq_right hmn]
          exact add_nonneg (hnonneg m n) (hnonneg n m)
      _ = _ := by simp only [Finset.sum_add_distrib, htranspose, two_mul]
  have hordered : (∑ m ∈ s, ∑ n ∈ s, ordered m n) ≤ A * B * Nlo ^ p := by
    calc
      _ ≤ ∑ m ∈ s, (A * K ^ r) * (min K (d m) * d m ^ (-e)) := by
        apply Finset.sum_le_sum
        intro m _
        have hm : 0 < d m := by dsimp [d]; positivity
        let t := s.filter (fun n => resonant m n ∧ d n ≤ d m)
        have htail : (∑ n ∈ t, d n ^ (-β)) ≤ A * d m ^ (-(1 - θ) * β) := by
          have hcutoff : 0 < d m ^ (1 - θ) := zero_lt_one.trans_le
            (Real.one_le_rpow (one_le_pow₀ (by norm_num)) (sub_nonneg.mpr hθ'.le))
          rw [neg_mul, ← mul_neg, Real.rpow_mul hm.le]
          apply sum_dyadic_rpow_le_of_subset _ (boundTail _ hcutoff L)
          intro n hn
          have hn' := Finset.mem_filter.mp hn
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn'.1).1,
            le_of_lt (lt_of_not_ge hn'.2.1.2)⟩
        have hexp : d m ^ (-α) * d m ^ (-(1 - θ) * β) = d m ^ (-e) := by
          rw [← Real.rpow_add hm]
          congr 1
          dsimp [e]
          ring
        calc
          _ = ∑ n ∈ t, f m n := by simp only [t, Finset.sum_filter, ordered]
          _ = (min K (d m) * K ^ r * d m ^ (-α)) * ∑ n ∈ t, d n ^ (-β) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro n hn
            dsimp [f]
            rw [max_eq_left (Finset.mem_filter.mp hn).2.2]
          _ ≤ (min K (d m) * K ^ r * d m ^ (-α)) * (A * d m ^ (-(1 - θ) * β)) :=
            mul_le_mul_of_nonneg_left htail (by positivity)
          _ = _ := by rw [← hexp]; ring
      _ = (A * K ^ r) * ∑ m ∈ s, min K (d m) * d m ^ (-e) := (Finset.mul_sum ..).symm
      _ ≤ (A * K ^ r) * (B * K ^ (1 - e)) :=
        mul_le_mul_of_nonneg_left (boundMin K hK' L s (Finset.filter_subset _ _)) (by positivity)
      _ = A * B * K ^ p := by
        have hexp : r + (1 - e) = p := by dsimp [r, e, p]; ring
        rw [← hexp, Real.rpow_add hK']
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hNlo' hK hp.le)
        (mul_nonneg hA.le hB.le)
  change (∑ m ∈ s, ∑ n ∈ (Finset.range L).filter (fun n => Nlo ≤ d n ∧ resonant m n),
    f m n) ≤ 2 * (A * B) * Nlo ^ p
  calc
    _ = ∑ m ∈ s, ∑ n ∈ s.filter (resonant m), f m n := by
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.filter_filter]
    _ ≤ 2 * ∑ m ∈ s, ∑ n ∈ s, ordered m n := hsym
    _ ≤ 2 * (A * B * Nlo ^ p) := mul_le_mul_of_nonneg_left hordered (by norm_num)
    _ = _ := by ring

end YangMillsGlobal
