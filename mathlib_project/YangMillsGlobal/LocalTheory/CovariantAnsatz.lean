module

public import YangMillsGlobal.Frozen.Renorm.RhoEps
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison

/-!
# Covariant ansatz: lag cutoffs and the low dyadic scale

Internal helpers for issue #105, from `Yang-Mills_Global.tex` L7853–7902 in §6.2.
-/

public section

open Set

namespace YangMillsGlobal

/-- Internal (L7861): the lag multiplier `ρ_ε(u) χ_N(u)` of `local:eq-qB-eps-N` vanishes
identically once `N ≥ 4/ε` (stated sign-free as `16 ≤ (εN)²`): on the support of `χ_N` one has
`u ≤ 16/N² ≤ ε²`, where `ρ_ε = 0`. -/
theorem rhoEps_mul_chi_sq_eq_zero_of_sixteen_le_sq {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16) {ε N : ℝ} (hε : 0 < ε)
    (hN : 16 ≤ (ε * N) ^ 2) (u : ℝ) :
    rhoEps ρ ε u * χ (N ^ 2 * u) = 0 := by
  by_cases hχ : χ (N ^ 2 * u) = 0
  · rw [hχ, mul_zero]
  obtain ⟨hlo, hhi⟩ := hSupp (Function.mem_support.mpr hχ)
  have hlag : 0 < N ^ 2 * u := (by norm_num : (0 : ℝ) < 1 / 16).trans_le hlo
  have hu : 0 < u := pos_of_mul_pos_right hlag (sq_nonneg N)
  have hNpos : 0 < N ^ 2 := pos_of_mul_pos_left hlag hu.le
  have hscaled : N ^ 2 * u ≤ N ^ 2 * ε ^ 2 :=
    hhi.trans (by simpa only [mul_pow, mul_comm] using hN)
  have hτ : u ∈ Icc (0 : ℝ) (ε ^ 2) := ⟨hu.le, le_of_mul_le_mul_left hscaled hNpos⟩
  rw [rhoEps_eq_zero_of_mem_Icc_lag hρ hε hτ, zero_mul]

/-- Internal (L7866): for `N ≤ (4√2 ε)⁻¹` (stated as `32 (εN)² ≤ 1`) the factor `ρ_ε(u)`
is one on the support of `χ_N`, so the lag multiplier equals `χ_N(u)`: there
`u ≥ 1/(16N²) ≥ 2ε²`. -/
theorem rhoEps_mul_chi_sq_eq_chi_sq_of_sq_le {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16) {ε N : ℝ} (hε : 0 < ε)
    (hN : 32 * (ε * N) ^ 2 ≤ 1) (u : ℝ) :
    rhoEps ρ ε u * χ (N ^ 2 * u) = χ (N ^ 2 * u) := by
  by_cases hχ : χ (N ^ 2 * u) = 0
  · rw [hχ, mul_zero]
  have hlo := (hSupp (Function.mem_support.mpr hχ)).1
  have hlag : 0 < N ^ 2 * u := (by norm_num : (0 : ℝ) < 1 / 16).trans_le hlo
  have hu : 0 < u := pos_of_mul_pos_right hlag (sq_nonneg N)
  have hNpos : 0 < N ^ 2 := pos_of_mul_pos_left hlag hu.le
  have hscaled : N ^ 2 * (2 * ε ^ 2) ≤ 1 / 16 := by
    rw [mul_pow] at hN
    nlinarith only [hN]
  have hτ : 2 * ε ^ 2 ≤ u := le_of_mul_le_mul_left (hscaled.trans hlo) hNpos
  rw [rhoEps_eq_one_of_two_sq_le_lag hρ hε hτ, one_mul]

/-- Internal (L7861, L7866): the lag multiplier `ρ_ε(u) χ_N(u)` vanishes outside the band
`1/(16N²) ≤ u ≤ 16/N²`. -/
theorem rhoEps_mul_chi_sq_eq_zero_of_notMem_band {χ : ℝ → ℝ}
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16) (ρ : ℝ → ℝ) (ε : ℝ) {N u : ℝ}
    (hu : u < 1 / (16 * N ^ 2) ∨ 16 / N ^ 2 < u) :
    rhoEps ρ ε u * χ (N ^ 2 * u) = 0 := by
  suffices hχ : χ (N ^ 2 * u) = 0 by rw [hχ, mul_zero]
  by_contra hχ
  obtain ⟨hlo, hhi⟩ := hSupp (Function.mem_support.mpr hχ)
  have hlag : 0 < N ^ 2 * u := (by norm_num : (0 : ℝ) < 1 / 16).trans_le hlo
  have hupos : 0 < u := pos_of_mul_pos_right hlag (sq_nonneg N)
  have hNpos : 0 < N ^ 2 := pos_of_mul_pos_left hlag hupos.le
  have hlower : 1 / (16 * N ^ 2) ≤ u := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [hlo]
  have hupper : u ≤ 16 / N ^ 2 := (le_div_iff₀ hNpos).2 (by simpa only [mul_comm] using hhi)
  exact hu.elim (not_lt_of_ge hlower) (not_lt_of_ge hupper)

private theorem lowScale_sq {T : ℝ} (hT : 0 < T) :
    ((32 * T) ^ (-(1 / 2 : ℝ))) ^ 2 = (32 * T)⁻¹ := by
  rw [← Real.rpow_mul_natCast (by positivity),
    show -(1 / 2 : ℝ) * (↑(2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]

private theorem two_le_lowScale {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 128) :
    2 ≤ (32 * T) ^ (-(1 / 2 : ℝ)) := by
  apply (sq_le_sq₀ (by norm_num) (by positivity)).1
  rw [lowScale_sq hT, ← one_div]
  exact (le_div_iff₀ (by positivity)).2 (by linarith only [hT'])

/-- Internal (L7894–7902, `local:eq-N-lo`): for `0 < T ≤ 1/128` the largest dyadic number not
exceeding `(32T)^{-1/2}` exists (the set contains `1` and `2^j → ∞`). -/
theorem exists_isGreatest_dyadic_le_lowScale {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 128) :
    ∃ Nlo : ℝ, IsGreatest
      {N : ℝ | N ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) ∧ N ≤ (32 * T) ^ (-(1 / 2 : ℝ))} Nlo := by
  have htwo : (1 : ℝ) < 2 := by norm_num
  have hscale : 1 ≤ (32 * T) ^ (-(1 / 2 : ℝ)) := htwo.le.trans (two_le_lowScale hT hT')
  obtain ⟨j, hj, hnext⟩ := exists_nat_pow_near hscale htwo
  refine ⟨(2 : ℝ) ^ j, ⟨⟨j, rfl⟩, hj⟩, ?_⟩
  rintro N ⟨⟨k, rfl⟩, hk⟩
  apply le_of_not_gt
  intro hjk
  have hindices := (pow_lt_pow_iff_right₀ htwo).1 hjk
  have hpowers := (pow_le_pow_iff_right₀ htwo).2 (Nat.succ_le_of_lt hindices)
  exact (not_lt_of_ge hk) (hnext.trans_le hpowers)

private theorem half_lowScale_lt_of_isGreatest {T Nlo : ℝ}
    (hNlo : IsGreatest
      {N : ℝ | N ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) ∧ N ≤ (32 * T) ^ (-(1 / 2 : ℝ))} Nlo) :
    (32 * T) ^ (-(1 / 2 : ℝ)) / 2 < Nlo := by
  obtain ⟨j, rfl⟩ := hNlo.1.1
  have hnext : (2 : ℝ) ^ j * 2 ∈ Set.range (fun k : ℕ => (2 : ℝ) ^ k) := ⟨j + 1, pow_succ _ _⟩
  apply (div_lt_iff₀ (by norm_num)).2
  apply lt_of_not_ge
  intro hle
  have hmax : (2 : ℝ) ^ j * 2 ≤ (2 : ℝ) ^ j := hNlo.2 ⟨hnext, hle⟩
  have hpos : 0 < (2 : ℝ) ^ j := by positivity
  linarith only [hmax, hpos]

/-- Internal (L7899–7902, L8874 "N_lo ∼ T^{-1/2}"): for `0 < T ≤ 1/128`, N_lo satisfies
`N_lo ≥ 2` and `(32T)^{-1/2}/2 < N_lo ≤ (32T)^{-1/2}`; here `(32T)^{-1/2} ≥ 2`, and
`2 N_lo` is dyadic, so maximality forces `2 N_lo > (32T)^{-1/2}`. -/
theorem isGreatest_dyadic_lowScale_bounds {T Nlo : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 128)
    (hNlo : IsGreatest
      {N : ℝ | N ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) ∧ N ≤ (32 * T) ^ (-(1 / 2 : ℝ))} Nlo) :
    2 ≤ Nlo ∧ (32 * T) ^ (-(1 / 2 : ℝ)) / 2 < Nlo ∧ Nlo ≤ (32 * T) ^ (-(1 / 2 : ℝ)) := by
  have htwo : (2 : ℝ) ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) := ⟨1, pow_one _⟩
  exact ⟨hNlo.2 ⟨htwo, two_le_lowScale hT hT'⟩, half_lowScale_lt_of_isGreatest hNlo, hNlo.1.2⟩

/-- Internal (L8874, L10659–10664): every `N ≥ N_lo` satisfies `N^{-a} ≤ (128T)^{a/2}` for `a ≥ 0`,
since `N ≥ N_lo > (32T)^{-1/2}/2` and `((32T)^{-1/2}/2)^{-2} = 128T`. -/
theorem rpow_neg_le_of_isGreatest_lowScale_le {T Nlo N a : ℝ} (hT : 0 < T)
    (hNlo : IsGreatest
      {N : ℝ | N ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) ∧ N ≤ (32 * T) ^ (-(1 / 2 : ℝ))} Nlo)
    (ha : 0 ≤ a) (hN : Nlo ≤ N) :
    N ^ (-a) ≤ (128 * T) ^ (a / 2) := by
  have hbase : 0 < (32 * T) ^ (-(1 / 2 : ℝ)) / 2 := by positivity
  have hinv : ((32 * T) ^ (-(1 / 2 : ℝ)) / 2) ^ (-(2 : ℝ)) = 128 * T := by
    rw [Real.rpow_neg hbase.le, Real.rpow_two, div_pow, lowScale_sq hT, inv_div,
      div_eq_mul_inv, inv_inv]
    ring
  calc
    N ^ (-a) ≤ ((32 * T) ^ (-(1 / 2 : ℝ)) / 2) ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos hbase ((half_lowScale_lt_of_isGreatest hNlo).le.trans hN)
        (neg_nonpos.mpr ha)
    _ = (128 * T) ^ (a / 2) := by
      rw [← hinv, ← Real.rpow_mul hbase.le]
      congr 1
      ring

/-- Internal (L7894–7898, `local:eq-Duhamel-N`): dyadic blocks below N_lo vanish at every lag
`u ≤ T`: a dyadic `2^j < N_lo` satisfies `2^j ≤ N_lo/2`, so `4^j u ≤ T/(128T) < 1/16`. -/
theorem chi_sq_eq_zero_of_lt_isGreatest_lowScale {χ : ℝ → ℝ}
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16) {T Nlo : ℝ} (hT : 0 < T)
    (hNlo : IsGreatest
      {N : ℝ | N ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) ∧ N ≤ (32 * T) ^ (-(1 / 2 : ℝ))} Nlo)
    {j : ℕ} (hj : (2 : ℝ) ^ j < Nlo) {u : ℝ} (hu : u ≤ T) :
    χ (((2 : ℝ) ^ j) ^ 2 * u) = 0 := by
  have htwo : (1 : ℝ) < 2 := by norm_num
  have hdyadic : (2 : ℝ) ^ j ≤ Nlo / 2 := by
    obtain ⟨k, rfl⟩ := hNlo.1.1
    have hjk : j < k := (pow_lt_pow_iff_right₀ htwo).1 hj
    have hnext : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ k :=
      (pow_le_pow_iff_right₀ htwo).2 (Nat.succ_le_of_lt hjk)
    rw [pow_succ] at hnext
    exact (le_div_iff₀ (by norm_num)).2 hnext
  have hscale : (2 : ℝ) ^ j ≤ (32 * T) ^ (-(1 / 2 : ℝ)) / 2 :=
    hdyadic.trans (div_le_div_of_nonneg_right hNlo.1.2 (by norm_num))
  have hsq := pow_le_pow_left₀ (by positivity) hscale 2
  have hcutoff : ((2 : ℝ) ^ j) ^ 2 * u < 1 / 16 := calc
    _ ≤ ((2 : ℝ) ^ j) ^ 2 * T := mul_le_mul_of_nonneg_left hu (sq_nonneg _)
    _ ≤ ((32 * T) ^ (-(1 / 2 : ℝ)) / 2) ^ 2 * T := mul_le_mul_of_nonneg_right hsq hT.le
    _ = 1 / 128 := by
      rw [div_pow, lowScale_sq hT]
      field_simp [hT.ne']
      ring
    _ < _ := by norm_num
  by_contra hχ
  exact (not_lt_of_ge (hSupp (Function.mem_support.mpr hχ)).1) hcutoff

/-- Internal (L7894–7898, `local:eq-Duhamel-N` at the level of the lag multiplier): for lags
`u ∈ (0, T]` the dyadic partition of unity restricted to `N ≥ N_lo` still sums to one, with
summability (only finitely many `j` have `4^j u ≤ 16`, and the omitted blocks vanish). -/
theorem hasSum_indicator_chi_sq_ge_lowScale {χ : ℝ → ℝ}
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (hPart : ∀ u ∈ Ioc (0 : ℝ) 1, (∑' j : ℕ, χ (((2 : ℝ) ^ j) ^ 2 * u)) = 1)
    {T Nlo : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 128)
    (hNlo : IsGreatest
      {N : ℝ | N ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) ∧ N ≤ (32 * T) ^ (-(1 / 2 : ℝ))} Nlo)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) T) :
    HasSum ({j : ℕ | Nlo ≤ (2 : ℝ) ^ j}.indicator (fun j => χ (((2 : ℝ) ^ j) ^ 2 * u))) 1 := by
  let f : ℕ → ℝ := fun j => χ (((2 : ℝ) ^ j) ^ 2 * u)
  have htwo : (1 : ℝ) < 2 := by norm_num
  have hsum : Summable f := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (16 / u) htwo
    apply summable_of_ne_finset_zero (s := Finset.range k)
    intro j hj
    have hkj : k ≤ j := Nat.le_of_not_gt fun h => hj (Finset.mem_range.mpr h)
    have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ j := (pow_le_pow_iff_right₀ htwo).2 hkj
    have hsq : (2 : ℝ) ^ j ≤ ((2 : ℝ) ^ j) ^ 2 :=
      le_self_pow₀ (one_le_pow₀ htwo.le) (by decide)
    have hupper : 16 < ((2 : ℝ) ^ j) ^ 2 * u :=
      (div_lt_iff₀ hu.1).1 (hk.trans_le (hpow.trans hsq))
    by_contra hχ
    exact (not_lt_of_ge (hSupp (Function.mem_support.mpr hχ)).2) hupper
  have htotal : (∑' j, f j) = 1 := hPart u ⟨hu.1, hu.2.trans (hT'.trans (by norm_num))⟩
  have hindicator : {j : ℕ | Nlo ≤ (2 : ℝ) ^ j}.indicator f = f := by
    funext j
    by_cases hj : j ∈ {k : ℕ | Nlo ≤ (2 : ℝ) ^ k}
    · exact indicator_of_mem hj f
    · have hlt : (2 : ℝ) ^ j < Nlo := lt_of_not_ge hj
      have hzero : f j = 0 := chi_sq_eq_zero_of_lt_isGreatest_lowScale hSupp hT hNlo hlt hu.2
      rw [indicator_of_notMem hj, hzero]
  change HasSum ({j : ℕ | Nlo ≤ (2 : ℝ) ^ j}.indicator f) 1
  rw [hindicator, ← htotal]
  exact hsum.hasSum

end YangMillsGlobal
