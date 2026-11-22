module

public import YangMillsGlobal.Frozen.Renorm.RhoEps
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Frozen.Renorm.RenormA
public import YangMillsGlobal.Frozen.Renorm.RenormPhi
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

/-- Internal (L7938–7943, `local:eq-ll-theta`): for `0 < θ < 1` and `M, N ≥ 1`, the resonant
relation `M ∼_θ N` (neither `M ≤ N^{1-θ}` nor `N ≤ M^{1-θ}`) holds iff
`max(M, N)^{1-θ} < min(M, N)`, as stated after the definition. For `M ≤ N` the condition
`N > M^{1-θ}` follows from `M > N^{1-θ} ≥ M^{1-θ}`; symmetrically for `N ≤ M`. -/
theorem not_le_rpow_and_not_le_rpow_iff_max_rpow_lt_min {θ M N : ℝ} (hθ' : θ < 1)
    (hM : 1 ≤ M) (hN : 1 ≤ N) :
    (¬ M ≤ N ^ (1 - θ) ∧ ¬ N ≤ M ^ (1 - θ)) ↔ max M N ^ (1 - θ) < min M N := by
  simp only [not_le]
  have hexponent : 0 ≤ 1 - θ := sub_nonneg.mpr hθ'.le
  rcases le_total M N with hMN | hNM
  · rw [max_eq_right hMN, min_eq_left hMN]
    have hpow := Real.rpow_le_rpow (zero_le_one.trans hM) hMN hexponent
    exact ⟨And.left, fun h => ⟨h, (hpow.trans_lt h).trans_le hMN⟩⟩
  · rw [max_eq_left hNM, min_eq_right hNM]
    have hpow := Real.rpow_le_rpow (zero_le_one.trans hN) hNM hexponent
    exact ⟨And.right, fun h => ⟨(hpow.trans_lt h).trans_le hNM, h⟩⟩

/-- Internal (L7938–7943, trichotomy of `≪_θ`, `≫_θ`, `∼_θ`): for `θ > 0` and `M, N ≥ 1`,
`M ≪_θ N` and `M ≫_θ N` hold simultaneously only for `M = N = 1`; hence on dyadic scales
`≥ N_lo ≥ 2` exactly one of `M ≪_θ N`, `M ≫_θ N`, `M ∼_θ N` holds. Both relations give
`M ≤ N^{1-θ} ≤ N ≤ M^{1-θ} ≤ M`, so `M = N ≤ M^{1-θ}`, which forces `M = 1` since `θ > 0`. -/
theorem le_rpow_and_le_rpow_iff_eq_one {θ M N : ℝ} (hθ : 0 < θ) (hM : 1 ≤ M) (hN : 1 ≤ N) :
    (M ≤ N ^ (1 - θ) ∧ N ≤ M ^ (1 - θ)) ↔ (M = 1 ∧ N = 1) := by
  constructor
  · rintro ⟨hMN, hNM⟩
    have hexponent : 1 - θ < 1 := sub_lt_self 1 hθ
    have hpowM : M ^ (1 - θ) ≤ M := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hM hexponent.le
    have hpowN : N ^ (1 - θ) ≤ N := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN hexponent.le
    have heq : N = M := le_antisymm (hNM.trans hpowM) (hMN.trans hpowN)
    subst N
    have hMone : M = 1 := by
      refine le_antisymm (le_of_not_gt ?_) hM
      intro hgt
      have hlt : M ^ (1 - θ) < M := by
        simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hgt hexponent
      exact hlt.not_ge hNM
    exact ⟨hMone, hMone⟩
  · rintro ⟨rfl, rfl⟩
    simp only [Real.one_rpow, le_refl, and_self]

section Counterterms

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (L8192, connection part): the highlighted counterterms of
`local:eq-Y-final-new-1`, `-1p`, `-2` (L8133, L8137, L8140),
`(σ²_{ρ,ε} + C_ρ)(Cov^𝔤_𝔤 Ψ + Cov^𝔤_V Ψ + (Cov^𝔤_𝔤 + Cov^𝔤_V) W)`, of `-8`, `-9` (L8155, L8157),
`-σ²_{ρ,ε} Cov^𝔤_𝔤 (Ψ + W) - σ²_{ρ,ε} Cov^𝔤_V (Ψ + W)`, and of `-10` (L8159),
`-(1/8π) Cov^𝔤_V (Ψ + W)`, add up to the counterterm `C^A_ρ (Ψ + W)` of `local:eq-Z-new-7`
(L7787), by `main:eq-renormalization-operators` (L1765–1768). Stated pointwise for one
`𝔤`-component (`Ψ` the linear object, `W` the remainder); the `σ²` terms cancel by linearity. -/
theorem counterterms_Y_sum_eq_renormA (S : YMHSetting n 𝔤 V) (ρ : ℝ → ℝ) (ε : ℝ) (Ψ W : 𝔤) :
    (sigmaSq ρ ε + cRho ρ ε) • casimirGG S (stdOrthonormalBasis ℝ 𝔤) Ψ
      + (sigmaSq ρ ε + cRho ρ ε) • casimirGV S (stdOrthonormalBasis ℝ V) Ψ
      + (sigmaSq ρ ε + cRho ρ ε) •
          (casimirGG S (stdOrthonormalBasis ℝ 𝔤) + casimirGV S (stdOrthonormalBasis ℝ V)) W
      - sigmaSq ρ ε • casimirGG S (stdOrthonormalBasis ℝ 𝔤) (Ψ + W)
      - sigmaSq ρ ε • casimirGV S (stdOrthonormalBasis ℝ V) (Ψ + W)
      - (1 / (8 * Real.pi)) • casimirGV S (stdOrthonormalBasis ℝ V) (Ψ + W) =
      renormA S ρ ε (Ψ + W) := by
  simp only [renormA, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, map_add]
  module

/-- Internal (L8192, Higgs part): the highlighted counterterms of `local:eq-y-final-new-1`,
`-2` (L8168, L8173), `(σ²_{ρ,ε} + C_ρ)(Cov^V_𝔤 Φ + Cov^V_𝔤 φ)`, of `-6` (L8186),
`-2σ²_{ρ,ε} Cov^V_𝔤 (Φ + φ)`, of `-7` (L8188), `(dim V + 2) σ²_{ρ,ε} (Φ + φ)`, and of `-last`
(L8189), `-𝖬 (Φ + φ)`, add up to the counterterm `C^Φ_{ρ,ε} (Φ + φ)` of `local:eq-z-new-4`
(L7795), by `main:eq-renormalization-operators` (L1765–1768): `(σ² + C_ρ) - 2σ² = -σ² + C_ρ`.
Stated pointwise (`Φ` the linear object, `φ` the remainder). -/
theorem counterterms_y_sum_eq_renormPhi (S : YMHSetting n 𝔤 V) (ρ : ℝ → ℝ) (ε : ℝ) (Φ φ : V) :
    (sigmaSq ρ ε + cRho ρ ε) • casimirVG S (stdOrthonormalBasis ℝ 𝔤) Φ
      + (sigmaSq ρ ε + cRho ρ ε) • casimirVG S (stdOrthonormalBasis ℝ 𝔤) φ
      - (2 * sigmaSq ρ ε) • casimirVG S (stdOrthonormalBasis ℝ 𝔤) (Φ + φ)
      + (((Module.finrank ℝ V : ℝ) + 2) * sigmaSq ρ ε) • (Φ + φ)
      - S.mass (Φ + φ) =
      renormPhi S ρ ε (Φ + φ) := by
  simp only [renormPhi, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, ContinuousLinearMap.coe_coe, map_add]
  module

end Counterterms

end YangMillsGlobal
