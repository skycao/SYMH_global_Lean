/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Gauge.RoughGaugeAction
import YangMillsGlobal.YMFlow.FlatHeat.Fourier
import Mathlib.Algebra.Order.Field.GeomSum

/-! # Hölder multiplication in negative Hölder norms -/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace YangMillsGlobal

/-! ### The uniform Hölder multiplier estimate in the negative norm -/

section HolderMultiplierNegHolder

open scoped NNReal

/-- Partial geometric sums are bounded by the full series. -/
private theorem sum_range_pow_le_inv_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (K : ℕ) :
    ∑ i ∈ Finset.range K, x ^ i ≤ 1 / (1 - x) := by
  have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := K) hx0 hx1
  rwa [pow_zero, ← Finset.range_eq_Ico] at h

private theorem pow_rpow_comm_of_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (y : ℝ) :
    (x ^ n) ^ y = (x ^ y) ^ n := by
  rw [← Real.rpow_natCast x n, ← Real.rpow_natCast (x ^ y) n, ← Real.rpow_mul hx,
    ← Real.rpow_mul hx, mul_comm (n : ℝ) y]

/-- A finite partial sum split at `m`: geometric growth up to `m`, geometric decay after. -/
theorem sum_range_le_of_twoSidedGeometric {f : ℕ → ℝ} {A D ρ q : ℝ} (hA : 0 ≤ A)
    (hD : 0 ≤ D) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ)
    (hf0 : ∀ n, 0 ≤ f n) (hlow : ∀ n ≤ m, f n ≤ A * ρ ^ (m - n))
    (hhigh : ∀ k, f (m + 1 + k) ≤ D * q ^ k) (N : ℕ) :
    ∑ n ∈ Finset.range N, f n ≤ A / (1 - ρ) + D / (1 - q) := by
  have hrefl : ∑ n ∈ Finset.range (m + 1), ρ ^ (m - n) =
      ∑ n ∈ Finset.range (m + 1), ρ ^ n := by
    have h := Finset.sum_range_reflect (fun n => ρ ^ n) (m + 1)
    simpa only [add_tsub_cancel_right] using h
  calc ∑ n ∈ Finset.range N, f n
      ≤ ∑ n ∈ Finset.range (m + 1 + N), f n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          fun n _ _ => hf0 n
    _ = ∑ n ∈ Finset.range (m + 1), f n + ∑ k ∈ Finset.range N, f (m + 1 + k) :=
        Finset.sum_range_add f (m + 1) N
    _ ≤ ∑ n ∈ Finset.range (m + 1), A * ρ ^ (m - n) + ∑ k ∈ Finset.range N, D * q ^ k :=
        add_le_add
          (Finset.sum_le_sum fun n hn => hlow n (Nat.lt_add_one_iff.1 (Finset.mem_range.1 hn)))
          (Finset.sum_le_sum fun k _ => hhigh k)
    _ = A * ∑ n ∈ Finset.range (m + 1), ρ ^ n + D * ∑ k ∈ Finset.range N, q ^ k := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, hrefl]
    _ ≤ A * (1 / (1 - ρ)) + D * (1 / (1 - q)) :=
        add_le_add (mul_le_mul_of_nonneg_left (sum_range_pow_le_inv_one_sub hρ0 hρ1 _) hA)
          (mul_le_mul_of_nonneg_left (sum_range_pow_le_inv_one_sub hq0 hq1 _) hD)
    _ = A / (1 - ρ) + D / (1 - q) := by ring

/-- Fine (commutator) dyadic sum, uniform in `t ∈ (0,1]` and `N`. -/
theorem exists_dyadic_fine_sum_le {κ β : ℝ} (hκ : 0 < κ) (hκβ : κ < β) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ N : ℕ,
      t ^ (κ / 2) * ∑ n ∈ Finset.range N,
          (3 * (4 : ℝ)⁻¹ ^ (n + 1)) ^ (β / 2) * ((4 : ℝ) ^ (κ / 2)) ^ (n + 1) ≤ K := by
  obtain ⟨lam, hlam⟩ : ∃ l : ℝ, (4 : ℝ) ^ (κ / 2) = l := ⟨_, rfl⟩
  obtain ⟨nu, hnu⟩ : ∃ l : ℝ, (4 : ℝ) ^ (β / 2) = l := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by rw [← hlam]; positivity
  have hlamnu : lam < nu := by
    rw [← hlam, ← hnu]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hnu0 : 0 < nu := hlam0.trans hlamnu
  have hq0 : 0 ≤ lam / nu := by positivity
  have hq1 : lam / nu < 1 := (div_lt_one hnu0).2 hlamnu
  refine ⟨lam / (1 - lam / nu), div_nonneg hlam0.le (by linarith), fun t ht0 ht1 N => ?_⟩
  rw [hlam]
  have hterm (n : ℕ) : (3 * (4 : ℝ)⁻¹ ^ (n + 1)) ^ (β / 2) * lam ^ (n + 1) ≤
      lam * (lam / nu) ^ n := by
    have hle : 3 * (4 : ℝ)⁻¹ ^ (n + 1) ≤ (4 : ℝ)⁻¹ ^ n := by
      rw [pow_succ]
      have : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ n := by positivity
      linarith
    have hpow : ((4 : ℝ)⁻¹ ^ n) ^ (β / 2) = (nu ^ n)⁻¹ := by
      rw [inv_pow, Real.inv_rpow (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) n),
        pow_rpow_comm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) n, hnu]
    calc (3 * (4 : ℝ)⁻¹ ^ (n + 1)) ^ (β / 2) * lam ^ (n + 1)
        ≤ ((4 : ℝ)⁻¹ ^ n) ^ (β / 2) * lam ^ (n + 1) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (by positivity) hle (by linarith)) (by positivity)
      _ = lam * (lam / nu) ^ n := by rw [hpow]; ring
  have hS0 : 0 ≤ ∑ n ∈ Finset.range N,
      (3 * (4 : ℝ)⁻¹ ^ (n + 1)) ^ (β / 2) * lam ^ (n + 1) :=
    Finset.sum_nonneg fun n _ => by positivity
  have hT1 : t ^ (κ / 2) ≤ 1 := Real.rpow_le_one ht0.le ht1 (by linarith)
  calc t ^ (κ / 2) * ∑ n ∈ Finset.range N,
        (3 * (4 : ℝ)⁻¹ ^ (n + 1)) ^ (β / 2) * lam ^ (n + 1)
      ≤ 1 * ∑ n ∈ Finset.range N,
          (3 * (4 : ℝ)⁻¹ ^ (n + 1)) ^ (β / 2) * lam ^ (n + 1) :=
        mul_le_mul_of_nonneg_right hT1 hS0
    _ ≤ ∑ n ∈ Finset.range N, lam * (lam / nu) ^ n := by
        rw [one_mul]; exact Finset.sum_le_sum fun n _ => hterm n
    _ = lam * ∑ n ∈ Finset.range N, (lam / nu) ^ n := by rw [Finset.mul_sum]
    _ ≤ lam * (1 / (1 - lam / nu)) :=
        mul_le_mul_of_nonneg_left (sum_range_pow_le_inv_one_sub hq0 hq1 N) hlam0.le
    _ = lam / (1 - lam / nu) := by ring

/-- Coarse (time-difference) dyadic sum, split at the unique `m` with
`4^{-(m+1)} < t ≤ 4^{-m}`; uniform in `t ∈ (0,1]` and `N`. -/
theorem exists_dyadic_coarse_sum_le {κ C : ℝ} (hκ : 0 < κ) (hκ2 : κ < 2) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ N : ℕ,
      t ^ (κ / 2) * ∑ n ∈ Finset.range N,
          min 2 (C * (3 * (4 : ℝ)⁻¹ ^ (n + 1)) / t) * ((4 : ℝ) ^ (κ / 2)) ^ (n + 1) ≤ K := by
  obtain ⟨lam, hlam⟩ : ∃ l : ℝ, (4 : ℝ) ^ (κ / 2) = l := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ l : ℝ, (4 : ℝ)⁻¹ = l := ⟨_, rfl⟩
  have hlam1 : 1 < lam := by
    rw [← hlam]; exact Real.one_lt_rpow (by norm_num) (by linarith)
  have hlam0 : 0 < lam := zero_lt_one.trans hlam1
  have hlam4 : lam < 4 := by
    rw [← hlam]
    calc (4 : ℝ) ^ (κ / 2) < (4 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      _ = 4 := Real.rpow_one 4
  have hp0 : 0 < p := by rw [← hp]; norm_num
  have hρ0 : 0 ≤ lam⁻¹ := inv_nonneg.2 hlam0.le
  have hρ1 : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam1
  have hq0 : 0 ≤ lam * p := by positivity
  have hq1 : lam * p < 1 := by rw [← hp]; linarith
  refine ⟨2 * lam / (1 - lam⁻¹) + 3 * C / (1 - lam * p),
    add_nonneg (div_nonneg (by positivity) (by linarith))
      (div_nonneg (by positivity) (by linarith)), fun t ht0 ht1 N => ?_⟩
  rw [hlam, hp, Finset.mul_sum]
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near
    (show (1 : ℝ) ≤ 1 / t from (le_div_iff₀ ht0).2 (by linarith)) (by norm_num : (1 : ℝ) < 4)
  have hlow : (4 : ℝ) ^ m * t ≤ 1 := (le_div_iff₀ ht0).1 hm1
  have hhigh : 1 < (4 : ℝ) ^ (m + 1) * t := (div_lt_iff₀ ht0).1 hm2
  refine sum_range_le_of_twoSidedGeometric ?_ ?_ hρ0 hρ1 hq0 hq1 m ?_ ?_ ?_ N
  · positivity
  · positivity
  · intro n
    exact mul_nonneg (by positivity)
      (mul_nonneg (le_min (by norm_num) (by positivity)) (by positivity))
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_sub_cancel_left]
    have hkey : t ^ (κ / 2) * lam ^ (n + k) ≤ 1 := by
      have h := Real.rpow_le_one (by positivity) hlow (by linarith : (0 : ℝ) ≤ κ / 2)
      rwa [Real.mul_rpow (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (n + k)) ht0.le,
        pow_rpow_comm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), hlam, mul_comm] at h
    have hcancel : lam⁻¹ ^ k * lam ^ (n + k) = lam ^ n := by
      rw [pow_add, inv_pow, mul_comm (lam ^ n), ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero k hlam0.ne'), one_mul]
    calc t ^ (κ / 2) * (min 2 (C * (3 * p ^ (n + 1)) / t) * lam ^ (n + 1))
        ≤ t ^ (κ / 2) * (2 * lam ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (by positivity)
      _ = 2 * lam * lam⁻¹ ^ k * (t ^ (κ / 2) * lam ^ (n + k)) := by
          linear_combination (-(2 * lam * t ^ (κ / 2))) * hcancel
      _ ≤ 2 * lam * lam⁻¹ ^ k * 1 := mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = 2 * lam * lam⁻¹ ^ k := mul_one _
  · intro k
    have hkey : lam ^ (m + 1) * p ^ (m + 1) * (t ^ (κ / 2) / t) ≤ 1 := by
      have h := Real.rpow_le_one_of_one_le_of_nonpos hhigh.le (by linarith : κ / 2 - 1 ≤ 0)
      rw [Real.mul_rpow (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (m + 1)) ht0.le,
        Real.rpow_sub_one (pow_ne_zero (m + 1) (by norm_num : (4 : ℝ) ≠ 0)),
        Real.rpow_sub_one ht0.ne', pow_rpow_comm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
        hlam] at h
      have he : lam ^ (m + 1) * p ^ (m + 1) = lam ^ (m + 1) / (4 : ℝ) ^ (m + 1) := by
        rw [← hp, inv_pow, div_eq_mul_inv]
      rw [he]; exact h
    calc t ^ (κ / 2) * (min 2 (C * (3 * p ^ (m + 1 + k + 1)) / t) * lam ^ (m + 1 + k + 1))
        ≤ t ^ (κ / 2) * (C * (3 * p ^ (m + 1 + k + 1)) / t * lam ^ (m + 1 + k + 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) (by positivity)
      _ = 3 * C * (lam * p) ^ (k + 1) *
            (lam ^ (m + 1) * p ^ (m + 1) * (t ^ (κ / 2) / t)) := by ring
      _ ≤ 3 * C * (lam * p) ^ (k + 1) * 1 := mul_le_mul_of_nonneg_left hkey (by positivity)
      _ ≤ 3 * C * (lam * p) ^ k := by
          rw [mul_one, pow_succ]
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (pow_nonneg hq0 k) hq1.le) (by positivity)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Dyadic telescoping `v = H₁v + Σ_{n<N} (w_n − H_{r_n} w_n) + (v − H_{4^{-N}} v)` with
`w_n = H_{4^{-(n+1)}} v`, `r_n = 3·4^{-(n+1)}`, pushed through any linear map. -/
theorem flatHeatEvolution_dyadic_telescope {G : Type*} [AddCommGroup G] [Module ℝ G]
    (Ψ : C(Torus2, E) →ₗ[ℝ] G) (v : C(Torus2, E)) (N : ℕ) :
    Ψ v = Ψ (flatHeatEvolution 1 v) +
      ∑ n ∈ Finset.range N, Ψ (flatHeatEvolution ((4 : ℝ≥0)⁻¹ ^ (n + 1)) v -
        flatHeatEvolution (3 * (4 : ℝ≥0)⁻¹ ^ (n + 1))
          (flatHeatEvolution ((4 : ℝ≥0)⁻¹ ^ (n + 1)) v)) +
      Ψ (v - flatHeatEvolution ((4 : ℝ≥0)⁻¹ ^ N) v) := by
  have hstep (n : ℕ) : flatHeatEvolution (3 * (4 : ℝ≥0)⁻¹ ^ (n + 1))
      (flatHeatEvolution ((4 : ℝ≥0)⁻¹ ^ (n + 1)) v) =
        flatHeatEvolution ((4 : ℝ≥0)⁻¹ ^ n) v := by
    have hsum : 3 * (4 : ℝ≥0)⁻¹ ^ (n + 1) + (4 : ℝ≥0)⁻¹ ^ (n + 1) = (4 : ℝ≥0)⁻¹ ^ n :=
      NNReal.eq (by push_cast; ring)
    rw [← flatHeatEvolution_add, hsum]
  simp_rw [hstep, map_sub]
  have htel := Finset.sum_range_sub (fun n => Ψ (flatHeatEvolution ((4 : ℝ≥0)⁻¹ ^ n) v)) N
  simp only [pow_zero] at htel
  rw [htel]
  abel

/-- `‖H_{4^{-n}} v‖_∞ ≤ ‖u‖_{𝒞^{-κ}} · (4^{κ/2})ⁿ` from the frozen negative norm. -/
theorem IsRepresentedBy.norm_flatHeatEvolution_inv_four_pow_le {κ : ℝ} (hκ : 0 < κ)
    (v : C(Torus2, E)) {u : TestDual E} (hu : IsRepresentedBy u v) (n : ℕ) :
    ‖flatHeatEvolution ((4 : ℝ≥0)⁻¹ ^ n) v‖ ≤
      (negHolderNorm (-κ) u).toReal * ((4 : ℝ) ^ (κ / 2)) ^ n := by
  have hdist : IsDistribution u :=
    hu.isDistribution (integrable_of_continuous_torus v.continuous)
  have hfin : negHolderNorm (-κ) u ≠ ⊤ :=
    ((hu.negHolderNorm_le (α := -κ) (by linarith) v).trans_lt ENNReal.ofReal_lt_top).ne
  have hcoe : (((4 : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ) = (4 : ℝ)⁻¹ ^ n := by
    simp only [NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat]
  have hs0 : (0 : ℝ) < (4 : ℝ)⁻¹ ^ n := by positivity
  have hs1 : (4 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hsl : ((4 : ℝ)⁻¹ ^ n) ^ (κ / 2) * ((4 : ℝ) ^ (κ / 2)) ^ n = 1 := by
    rw [inv_pow, Real.inv_rpow (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) n),
      pow_rpow_comm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) n,
      inv_mul_cancel₀ (pow_ne_zero n (by positivity : (0 : ℝ) < (4 : ℝ) ^ (κ / 2)).ne')]
  refine (ContinuousMap.norm_le _ (mul_nonneg ENNReal.toReal_nonneg (by positivity))).2
    fun x => ?_
  have heq := flatHeatEvolution_eq_heatFlow (t := (((4 : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ))
    (by rw [hcoe]; exact hs0) v hu x
  rw [Real.toNNReal_coe] at heq
  have h := le_negHolderNorm_of_isDistribution (by linarith : -κ < 0) hdist
    (t := (((4 : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ) ) ⟨by rw [hcoe]; exact hs0, by rw [hcoe]; exact hs1⟩ x
  rw [neg_neg, ← heq, ← ofReal_norm,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (NNReal.coe_nonneg _) _)] at h
  have h2 := (ENNReal.ofReal_le_iff_le_toReal hfin).1 h
  rw [hcoe] at h2
  calc ‖flatHeatEvolution ((4 : ℝ≥0)⁻¹ ^ n) v x‖
      = (((4 : ℝ)⁻¹ ^ n) ^ (κ / 2) * ((4 : ℝ) ^ (κ / 2)) ^ n) *
          ‖flatHeatEvolution ((4 : ℝ≥0)⁻¹ ^ n) v x‖ := by rw [hsl, one_mul]
    _ = ((4 : ℝ) ^ (κ / 2)) ^ n * (((4 : ℝ)⁻¹ ^ n) ^ (κ / 2) *
          ‖flatHeatEvolution ((4 : ℝ≥0)⁻¹ ^ n) v x‖) := by ring
    _ ≤ ((4 : ℝ) ^ (κ / 2)) ^ n * (negHolderNorm (-κ) u).toReal :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := mul_comm _ _

/-- **Uniform Hölder multiplier estimate (#99).** For `0 < κ < β < 1`, a bounded
`β`-Hölder operator field `M` multiplies continuous represented fields with
`‖M v‖_{𝒞^{-κ}} ≤ K (B + L) ‖v‖_{𝒞^{-κ}}`, `K` depending only on `κ, β`. -/
theorem exists_negHolderNorm_holderMultiplier_le {κ : ℝ} {β : ℝ≥0} (hκ : 0 < κ)
    (hκβ : κ < β) (hβ1 : (β : ℝ) < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : Torus2 → E →L[ℝ] F) (B : ℝ) (L : ℝ≥0),
      (∀ y, ‖M y‖ ≤ B) → HolderWith L β M →
      ∀ (v : C(Torus2, E)) (u : TestDual E) (U : TestDual F),
        IsRepresentedBy u v → IsRepresentedBy U (fun y => M y (v y)) →
        negHolderNorm (-κ) U ≤ ENNReal.ofReal (K * (B + L)) * negHolderNorm (-κ) u := by
  obtain ⟨C, hC, hdiff⟩ := exists_integral_abs_torusHeatKernel_add_sub_le
  obtain ⟨Kc, hKc, hcoarse⟩ := exists_dyadic_coarse_sum_le hκ (by linarith : κ < 2) hC
  obtain ⟨Kf, hKf, hfine⟩ := exists_dyadic_fine_sum_le (β := (β : ℝ)) hκ hκβ
  refine ⟨1 + Kc + Real.pi ^ 2 * Kf, by positivity, ?_⟩
  intro M B L hB hM v u U hu hU
  have hβ0' : (0 : ℝ) < β := hκ.trans hκβ
  have hβ0 : 0 < β := NNReal.coe_pos.1 hβ0'
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hMc : Continuous M := hM.continuous hβ0
  have hfin : negHolderNorm (-κ) u ≠ ⊤ :=
    ((hu.negHolderNorm_le (α := -κ) (by linarith) v).trans_lt ENNReal.ofReal_lt_top).ne
  have hNv0 : 0 ≤ (negHolderNorm (-κ) u).toReal := ENNReal.toReal_nonneg
  have hUd : IsDistribution U :=
    hU.isDistribution (integrable_of_continuous_torus (hMc.clm_apply v.continuous))
  let Mop : C(Torus2, E) →ₗ[ℝ] C(Torus2, F) :=
    { toFun := fun g => ⟨fun y => M y (g y), hMc.clm_apply g.continuous⟩
      map_add' := fun g h => by ext y; simp
      map_smul' := fun c g => by ext y; simp }
  have hMop (g : C(Torus2, E)) : ‖Mop g‖ ≤ B * ‖g‖ :=
    (ContinuousMap.norm_le _ (mul_nonneg hB0 (norm_nonneg g))).2 fun y =>
      ((M y).le_opNorm (g y)).trans
        (mul_le_mul (hB y) (g.norm_coe_le_norm y) (norm_nonneg _) hB0)
  have hH (s : ℝ≥0) (g : C(Torus2, F)) (y : Torus2) : ‖flatHeatEvolution s g y‖ ≤ ‖g‖ :=
    ((flatHeatEvolution s g).norm_coe_le_norm y).trans
      (((flatHeatEvolution s).le_opNorm g).trans
        (mul_le_of_le_one_left (norm_nonneg g) (norm_flatHeatEvolution_le_one s)))
  have hUeq : negHolderNorm (-κ) U = ⨆ t ∈ Set.Ioc (0 : ℝ) 1, ⨆ x : Torus2,
      ENNReal.ofReal (t ^ (-(-κ) / 2)) * ‖heatFlow t U x‖ₑ := by
    rw [negHolderNorm, ite_eq_left ⟨by linarith, hUd⟩]
  rw [hUeq]
  refine iSup₂_le fun t ht => iSup_le fun x => ?_
  obtain ⟨ht0, ht1⟩ := ht
  have htpos : (0 : ℝ) < (t.toNNReal : ℝ) := by rw [Real.coe_toNNReal t ht0.le]; exact ht0
  let Ψ : C(Torus2, E) →ₗ[ℝ] F :=
    { toFun := fun g => flatHeatEvolution t.toNNReal (Mop g) x
      map_add' := fun g h => by simp only [map_add, ContinuousMap.add_apply]
      map_smul' := fun c g => by
        simp only [map_smul, ContinuousMap.smul_apply, RingHom.id_apply] }
  have hΨ (g : C(Torus2, E)) : ‖Ψ g‖ ≤ B * ‖g‖ :=
    (hH t.toNNReal (Mop g) x).trans (hMop g)
  have hΨv : heatFlow t U x = Ψ v := (flatHeatEvolution_eq_heatFlow ht0 (Mop v) hU x).symm
  -- one dyadic piece: exact commutator + time difference + fractional moment
  have hpiece (r : ℝ≥0) (hr : (0 : ℝ) < r) (g : C(Torus2, E)) :
      ‖Ψ (g - flatHeatEvolution r g)‖ ≤
        (B * min 2 (C * r / t) + L * (Real.pi ^ 2 * (r : ℝ) ^ ((β : ℝ) / 2))) * ‖g‖ := by
    have hrep : Ψ (g - flatHeatEvolution r g) =
        ∫ y, torusHeatKernel t (x - y) • M y (g y - flatHeatEvolution r g y) := by
      have h1 := flatHeatEvolution_apply_pos_kernel_sub htpos
        (Mop (g - flatHeatEvolution r g)) x
      rw [Real.coe_toNNReal t ht0.le] at h1
      exact h1
    have hD : (∫ z, |torusHeatKernel t z - torusHeatKernel (t + r) z|) ≤
        min 2 (C * r / t) := by
      calc (∫ z, |torusHeatKernel t z - torusHeatKernel (t + r) z|)
          = ∫ z, |torusHeatKernel (t + r) z - torusHeatKernel t z| :=
            integral_congr_ae (Filter.Eventually.of_forall fun z => abs_sub_comm _ _)
        _ ≤ _ := hdiff t r ht0 r.coe_nonneg
    have hmom := integral_torusHeatKernel_mul_norm_rpow_le hr hβ0' (by linarith : (β : ℝ) ≤ 2)
    rw [hrep]
    refine (norm_integral_torusHeatKernel_smul_sub_flatHeat_le ht0 hr M hB hβ0 hM g x).trans ?_
    exact mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hD hB0)
        (mul_le_mul_of_nonneg_left hmom L.coe_nonneg)) (norm_nonneg g)
  have hg (n : ℕ) := hu.norm_flatHeatEvolution_inv_four_pow_le hκ v n
  have hrr (n : ℕ) : (((3 * (4 : ℝ≥0)⁻¹ ^ (n + 1) : ℝ≥0)) : ℝ) = 3 * (4 : ℝ)⁻¹ ^ (n + 1) := by
    simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat]
  have hpieceN (n : ℕ) :
      ‖Ψ (flatHeatEvolution ((4 : ℝ≥0)⁻¹ ^ (n + 1)) v -
          flatHeatEvolution (3 * (4 : ℝ≥0)⁻¹ ^ (n + 1))
            (flatHeatEvolution ((4 : ℝ≥0)⁻¹ ^ (n + 1)) v))‖ ≤
        (negHolderNorm (-κ) u).toReal *
          (B * (min 2 (C * (3 * (4 : ℝ)⁻¹ ^ (n + 1)) / t) * ((4 : ℝ) ^ (κ / 2)) ^ (n + 1)) +
            L * Real.pi ^ 2 *
              ((3 * (4 : ℝ)⁻¹ ^ (n + 1)) ^ ((β : ℝ) / 2) * ((4 : ℝ) ^ (κ / 2)) ^ (n + 1))) := by
    have hr : (0 : ℝ) < ((3 * (4 : ℝ≥0)⁻¹ ^ (n + 1) : ℝ≥0) : ℝ) := by rw [hrr]; positivity
    have h := hpiece _ hr (flatHeatEvolution ((4 : ℝ≥0)⁻¹ ^ (n + 1)) v)
    rw [hrr] at h
    have hfac : 0 ≤ B * min 2 (C * (3 * (4 : ℝ)⁻¹ ^ (n + 1)) / t) +
        L * (Real.pi ^ 2 * (3 * (4 : ℝ)⁻¹ ^ (n + 1)) ^ ((β : ℝ) / 2)) :=
      add_nonneg (mul_nonneg hB0 (le_min (by norm_num) (by positivity))) (by positivity)
    calc _ ≤ _ := h
      _ ≤ (B * min 2 (C * (3 * (4 : ℝ)⁻¹ ^ (n + 1)) / t) +
            L * (Real.pi ^ 2 * (3 * (4 : ℝ)⁻¹ ^ (n + 1)) ^ ((β : ℝ) / 2))) *
          ((negHolderNorm (-κ) u).toReal * ((4 : ℝ) ^ (κ / 2)) ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left (hg (n + 1)) hfac
      _ = _ := by ring
  have hT0 : 0 ≤ t ^ (κ / 2) := Real.rpow_nonneg ht0.le _
  have hT1 : t ^ (κ / 2) ≤ 1 := Real.rpow_le_one ht0.le ht1 (by linarith)
  have h0 : ‖flatHeatEvolution 1 v‖ ≤ (negHolderNorm (-κ) u).toReal := by
    simpa only [pow_zero, mul_one] using hg 0
  -- uniform finite-N bound
  have hN (N : ℕ) : t ^ (κ / 2) * ‖Ψ v‖ ≤
      (B + B * Kc + L * Real.pi ^ 2 * Kf) * (negHolderNorm (-κ) u).toReal +
        B * ‖v - flatHeatEvolution ((4 : ℝ≥0)⁻¹ ^ N) v‖ := by
    obtain ⟨SA, hSA⟩ : ∃ s : ℝ, ∑ n ∈ Finset.range N,
        min 2 (C * (3 * (4 : ℝ)⁻¹ ^ (n + 1)) / t) * ((4 : ℝ) ^ (κ / 2)) ^ (n + 1) = s :=
      ⟨_, rfl⟩
    obtain ⟨SB, hSB⟩ : ∃ s : ℝ, ∑ n ∈ Finset.range N,
        (3 * (4 : ℝ)⁻¹ ^ (n + 1)) ^ ((β : ℝ) / 2) * ((4 : ℝ) ^ (κ / 2)) ^ (n + 1) = s :=
      ⟨_, rfl⟩
    have hc : t ^ (κ / 2) * SA ≤ Kc := by rw [← hSA]; exact hcoarse t ht0 ht1 N
    have hf : t ^ (κ / 2) * SB ≤ Kf := by rw [← hSB]; exact hfine t ht0 ht1 N
    have hsum : ‖∑ n ∈ Finset.range N, Ψ (flatHeatEvolution ((4 : ℝ≥0)⁻¹ ^ (n + 1)) v -
          flatHeatEvolution (3 * (4 : ℝ≥0)⁻¹ ^ (n + 1))
            (flatHeatEvolution ((4 : ℝ≥0)⁻¹ ^ (n + 1)) v))‖ ≤
        (negHolderNorm (-κ) u).toReal * (B * SA + L * Real.pi ^ 2 * SB) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => hpieceN n).trans_eq ?_)
      rw [← hSA, ← hSB, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        Finset.mul_sum]
    have h0' : ‖Ψ (flatHeatEvolution 1 v)‖ ≤ B * (negHolderNorm (-κ) u).toReal :=
      (hΨ _).trans (mul_le_mul_of_nonneg_left h0 hB0)
    rw [flatHeatEvolution_dyadic_telescope Ψ v N]
    calc _ ≤ t ^ (κ / 2) * (B * (negHolderNorm (-κ) u).toReal +
            (negHolderNorm (-κ) u).toReal * (B * SA + L * Real.pi ^ 2 * SB) +
            B * ‖v - flatHeatEvolution ((4 : ℝ≥0)⁻¹ ^ N) v‖) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
            (add_le_add ((norm_add_le _ _).trans (add_le_add h0' hsum)) (hΨ _))) hT0
      _ = t ^ (κ / 2) * (B * (negHolderNorm (-κ) u).toReal) +
            (negHolderNorm (-κ) u).toReal * B * (t ^ (κ / 2) * SA) +
            (negHolderNorm (-κ) u).toReal * L * Real.pi ^ 2 * (t ^ (κ / 2) * SB) +
            t ^ (κ / 2) * (B * ‖v - flatHeatEvolution ((4 : ℝ≥0)⁻¹ ^ N) v‖) := by ring
      _ ≤ 1 * (B * (negHolderNorm (-κ) u).toReal) +
            (negHolderNorm (-κ) u).toReal * B * Kc +
            (negHolderNorm (-κ) u).toReal * L * Real.pi ^ 2 * Kf +
            1 * (B * ‖v - flatHeatEvolution ((4 : ℝ≥0)⁻¹ ^ N) v‖) :=
          add_le_add (add_le_add (add_le_add
            (mul_le_mul_of_nonneg_right hT1 (mul_nonneg hB0 hNv0))
            (mul_le_mul_of_nonneg_left hc (mul_nonneg hNv0 hB0)))
            (mul_le_mul_of_nonneg_left hf (by positivity)))
            (mul_le_mul_of_nonneg_right hT1 (mul_nonneg hB0 (norm_nonneg _)))
      _ = _ := by ring
  -- N → ∞
  have hτ : Tendsto (fun N : ℕ => (4 : ℝ≥0)⁻¹ ^ N) atTop (𝓝 0) :=
    NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (inv_lt_one_of_one_lt₀ (by norm_num))
  have hHv : Tendsto (fun N : ℕ => flatHeatEvolution ((4 : ℝ≥0)⁻¹ ^ N) v) atTop (𝓝 v) := by
    have h := (continuousAt_flatHeatEvolution_zero v).tendsto.comp hτ
    simp only [flatHeatEvolution_zero, ContinuousLinearMap.id_apply] at h
    exact h
  have hε : Tendsto (fun N : ℕ => ‖v - flatHeatEvolution ((4 : ℝ≥0)⁻¹ ^ N) v‖)
      atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hHv).congr fun N => norm_sub_rev _ _
  have hlim := (hε.const_mul B).const_add
    ((B + B * Kc + L * Real.pi ^ 2 * Kf) * (negHolderNorm (-κ) u).toReal)
  rw [mul_zero, add_zero] at hlim
  have hmain : t ^ (κ / 2) * ‖heatFlow t U x‖ ≤
      (1 + Kc + Real.pi ^ 2 * Kf) * (B + L) * (negHolderNorm (-κ) u).toReal := by
    rw [hΨv]
    refine (ge_of_tendsto' hlim hN).trans ?_
    have : 0 ≤ (L * (1 + Kc) + B * Real.pi ^ 2 * Kf) * (negHolderNorm (-κ) u).toReal := by
      positivity
    linarith
  rw [neg_neg, ← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _),
    ← ENNReal.ofReal_toReal hfin,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (1 + Kc + Real.pi ^ 2 * Kf) * (B + L))]
  exact ENNReal.ofReal_le_ofReal hmain

end HolderMultiplierNegHolder

end YangMillsGlobal

end
