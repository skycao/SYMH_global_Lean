/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Renorm.RhoEps
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Frozen.Renorm.RenormA
public import YangMillsGlobal.Frozen.Renorm.RenormPhi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import YangMillsGlobal.Frozen.SYMHEps.IsSYMHEpsSol
public import YangMillsGlobal.YMFlow.RoughBackground
public import YangMillsGlobal.Frozen.Local.IsYEquivariant
public import YangMillsGlobal.Frozen.Local.YAct
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Local.YKernel
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.DyadicKernel
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.LocalTheory.SchauderInterfaces

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.Deriv.Add
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.FlowCalculus
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exponential
import YangMillsGlobal.Gauge.MatrixRepresentation
import YangMillsGlobal.YMFlow.Gauge.ExpChart
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.Heat.CurvatureKernelBounds
import YangMillsGlobal.Heat.CurvatureKernelWordEvolution
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeL1Smoothing

/-!
# Covariant ansatz: lag cutoffs, dyadic scales, the equation for C and equivariant products

Internal helpers for issue #105, from `Yang-Mills_Global.tex` §6: the lag cutoffs and the low
dyadic scale (L7853–7902), the θ-sectors (L7938–7943), the counterterm bookkeeping (L8192), the
equation for `C = A − B` (`local:eq-C`, L7706–7736, with the needed parts of
`prelim:lem-linearization`, L2783–2836), the bilinear equivariant product rule (L2708–2731) with
its Laplacian and heat forms (L8764–8775), and a finite form of `local:lem-rewriting-high-high`
(L8038–8052), together with helpers used in §8: slice C¹ regularity (L8541–8546), linear
intertwiners (L10169–10200), the slice Leibniz rule (L10231–10236), and recovery of the
regularized velocities from `local:eq-C` for the local convergence argument
(L7705–7714, L10688–10697).
-/

public section

open Set
open scoped TensorProduct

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

/-! ## Equation for the perturbation (#105, L2783–2836 and L7706–7736) -/

section EquationForC

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem differentiable_covD_lift_of_contDiff_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {B : Torus2 → OneFormVal 𝔤}
    (hB : ContDiff ℝ 1 (B ∘ torusProj)) {u : Torus2 → E}
    (hu : ContDiff ℝ 2 (u ∘ torusProj)) (j : Fin 2) :
    Differentiable ℝ (covD act B j u ∘ torusProj) := by
  have hB' := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp hB
  have hAct := (act.toContinuousBilinearMap.differentiable.comp
    (hB'.differentiable (by norm_num))).clm_apply (hu.differentiable (by norm_num))
  exact (differentiable_torusPartial_lift hu j).add hAct

omit [FiniteDimensional ℝ 𝔤] in
private theorem covD_apply_add_of_differentiable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : Torus2 → OneFormVal 𝔤) {u v : Torus2 → E}
    (hu : Differentiable ℝ (u ∘ torusProj)) (hv : Differentiable ℝ (v ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    covD act B j (u + v) x = covD act B j u x + covD act B j v x := by
  simp only [covD, torusPartial_add_lift hu hv, Pi.add_apply, map_add]
  abel

/-- Internal (L2791 with its proof L2825–2829, first step of `prelim:eq-linearization-4` of
`prelim:lem-linearization`, used at L7705–7706): the frozen codifferential of `A − B` at
`A = B + C` is `−∇_B^j C_j`.
Indeed `∇_{A,j} C_j = ∇_{B,j} C_j + [C_j, C_j]` by `covD_add_connection`, and `[C_j, C_j] = 0`;
no regularity is needed. -/
theorem covCodiff_add_connection_sub (S : YMHSetting n 𝔤 V) (B C : Torus2 → OneFormVal 𝔤)
    (x : Torus2) :
    covCodiff S.bracket (B + C) (fun y => (B + C) y - B y) x =
      -backgroundCovDivergence S B C x := by
  simp only [covCodiff, backgroundCovDivergence, Pi.add_apply, add_sub_cancel_left,
    covD_add_connection, S.bracket_self, add_zero]

/-- Internal (L2792–2794, `prelim:eq-linearization-5` of `prelim:lem-linearization`; proof
L2829–2836), for any infinitesimal action `act` turning the bracket into the commutator: at
`A = B + C`, `Δ_A Ψ − act(∇_B^j C_j) Ψ = Δ_B Ψ + 2 act(C_j) ∇_{B,j} Ψ + act(C_j) act(C_j) Ψ`
(the source's `∇_A^j C_j` equals `∇_B^j C_j`, `covCodiff_add_connection_sub`).
Expand `∇_{A,j} = ∇_{B,j} + act(C_j)` twice and apply the equivariant Leibniz rule
`covD_act_apply` to `∇_{B,j}(act(C_j) Ψ)`; the term `act(∇_{B,j} C_j) Ψ` it produces cancels
the subtracted one. -/
theorem covLap_add_connection_sub_act_backgroundCovDivergence (S : YMHSetting n 𝔤 V)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {B C : Torus2 → OneFormVal 𝔤} (hB : ContDiff ℝ 1 (B ∘ torusProj))
    (hC : ContDiff ℝ 1 (C ∘ torusProj)) {Ψ : Torus2 → E} (hΨ : ContDiff ℝ 2 (Ψ ∘ torusProj))
    (x : Torus2) :
    covLap act (B + C) Ψ x - act (backgroundCovDivergence S B C x) (Ψ x) =
      covLap act B Ψ x + (∑ j : Fin 2, (2 : ℝ) • act (C x j) (covD act B j Ψ x))
        + ∑ j : Fin 2, act (C x j) (act (C x j) (Ψ x)) := by
  have hΨd := hΨ.differentiable (by norm_num)
  have hCj (j : Fin 2) : Differentiable ℝ ((fun y => C y j) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).differentiable.comp
      (hC.differentiable (by norm_num))
  have hExpand (j : Fin 2) :
      covD act (B + C) j (covD act (B + C) j Ψ) x -
          act (covD S.bracket B j (fun y => C y j) x) (Ψ x) =
        covD act B j (covD act B j Ψ) x
          + (2 : ℝ) • act (C x j) (covD act B j Ψ x)
          + act (C x j) (act (C x j) (Ψ x)) := by
    have hProd : Differentiable ℝ ((fun y => act (C y j) (Ψ y)) ∘ torusProj) :=
      (act.toContinuousBilinearMap.differentiable.comp (hCj j)).clm_apply hΨd
    have hSplit : covD act (B + C) j Ψ =
        covD act B j Ψ + (fun y => act (C y j) (Ψ y)) :=
      funext (covD_add_connection act B C j Ψ)
    rw [covD_add_connection act B C j (covD act (B + C) j Ψ) x, hSplit,
      covD_apply_add_of_differentiable act B
        (differentiable_covD_lift_of_contDiff_two act hB hΨ j) hProd,
      covD_act_apply S act hact B (hCj j) hΨd j x]
    simp only [Pi.add_apply, map_add, two_smul]
    abel
  simp only [covLap, backgroundCovDivergence, map_sum, LinearMap.sum_apply,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => hExpand j

/-- Internal (L7706–7714, Higgs line of `local:eq-C`; same line of `local:eq-C-simplified`,
L7728–7736): the frozen Higgs right-hand side at `A = B + C`, rewritten around the background,
is `Δ_B Φ + 2ρ(C_j)∇_{B,j}Φ + ρ(C_j)ρ(C_j)Φ − |Φ|²Φ + C^Φ Φ + ζ`. Combine
`covCodiff_add_connection_sub` with `covLap_add_connection_sub_act_backgroundCovDivergence`
for `act = ρ_*` (`YMHSetting.ρStar_act`). -/
theorem symhEpsRhsHiggs_add_connection (S : YMHSetting n 𝔤 V) (CΦ : V →ₗ[ℝ] V)
    {B C : Torus2 → OneFormVal 𝔤} {Φ : Torus2 → V} (ζε : Torus2 → V)
    (hB : ContDiff ℝ 1 (B ∘ torusProj)) (hC : ContDiff ℝ 1 (C ∘ torusProj))
    (hΦ : ContDiff ℝ 2 (Φ ∘ torusProj)) (x : Torus2) :
    symhEpsRhsHiggs S CΦ (B + C) B Φ ζε x =
      covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) B Φ x
        + (∑ j : Fin 2, (2 : ℝ) • S.ρStar (C x j)
            (covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) B j Φ x))
        + (∑ j : Fin 2, S.ρStar (C x j) (S.ρStar (C x j) (Φ x)))
        - ‖Φ x‖ ^ 2 • Φ x + CΦ (Φ x) + ζε x := by
  rw [symhEpsRhsHiggs, covCodiff_add_connection_sub, map_neg, neg_apply,
    ← sub_eq_add_neg]
  have h := covLap_add_connection_sub_act_backgroundCovDivergence S
    ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) S.ρStar_act hB hC hΦ x
  exact congrArg (fun w => w - ‖Φ x‖ ^ 2 • Φ x + CΦ (Φ x) + ζε x) h

/-- Internal (L7706–7714, connection line of `local:eq-C`; same line of
`local:eq-C-simplified`, L7728–7736): the frozen connection right-hand side at `A = B + C`,
rewritten around the background, is
`−∇_B^* F_B + (Δ_B + 2ad(F_B))C + [C_j, 2∇_B^j C − ∇_B C^j] + [C_j,[C^j, C]]
 + 𝐁(Φ ⊗ ∇_B Φ) + 𝐁(Φ ⊗ C Φ) + C^A C + ξ`.
By `covCodiff_add_connection_sub` the DeTurck part becomes `backgroundDeturckRhs S B C`, which
`backgroundDeturckRhs_eq` expands (`prelim:eq-linearization-3`, `-4` and their two
cancellations); `covD_add_connection` splits `∇_A Φ = ∇_B Φ + ρ_*(C)Φ` inside `𝐁`. The term
`−∇_B^* F_B` is the background velocity and drops out in the time form below. -/
theorem symhEpsRhsConn_add_connection (S : YMHSetting n 𝔤 V) (CA : 𝔤 →ₗ[ℝ] 𝔤)
    {B C : Torus2 → OneFormVal 𝔤} (hB : ContDiff ℝ 2 (B ∘ torusProj))
    (hC : ContDiff ℝ 2 (C ∘ torusProj)) (Φ : Torus2 → V) (ξε : Torus2 → OneFormVal 𝔤)
    (x : Torus2) :
    symhEpsRhsConn S CA (B + C) B Φ ξε x =
      -covDivCurvature S B x + covLapCurv S S.bracket B C x + backgroundDeturckForce S B C x
        + WithLp.toLp 2 (fun k =>
            bil S (Φ x ⊗ₜ[ℝ] covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) B k Φ x))
        + WithLp.toLp 2 (fun k => bil S (Φ x ⊗ₜ[ℝ] S.ρStar (C x k) (Φ x)))
        + WithLp.toLp 2 (fun k => CA (C x k)) + ξε x := by
  have hCodiff : covCodiff S.bracket (B + C) (fun y => (B + C) y - B y) =
      -backgroundCovDivergence S B C :=
    funext (covCodiff_add_connection_sub S B C)
  have hNeg (k : Fin 2) :
      covD S.bracket (B + C) k (-backgroundCovDivergence S B C) x =
        -covD S.bracket (B + C) k (backgroundCovDivergence S B C) x := by
    simp only [covD, torusPartial, Pi.neg_apply, deriv.fun_neg, map_neg, neg_add]
  have hDeTurck :
      -covDivCurvature S (B + C) x -
          WithLp.toLp 2 (fun k => covD S.bracket (B + C) k
            (covCodiff S.bracket (B + C) (fun y => (B + C) y - B y)) x) =
        backgroundDeturckRhs S B C x := by
    rw [hCodiff, backgroundDeturckRhs]
    apply PiLp.ext
    intro k
    simp only [PiLp.sub_apply, PiLp.add_apply, hNeg, sub_neg_eq_add]
  rw [symhEpsRhsConn, hDeTurck, backgroundDeturckRhs_eq S hB hC]
  apply PiLp.ext
  intro k
  simp only [PiLp.add_apply, Pi.add_apply, add_sub_cancel_left, covD_add_connection,
    TensorProduct.tmul_add, map_add, add_assoc]
  rfl

/-- Internal (L7706–7714, time form of the connection line of `local:eq-C`): along a smooth
Yang–Mills flow `B`, at an interior time, `B + C` has the frozen SYMH-ε connection velocity iff
`C` solves `(∂_t − Δ_B − 2ad(F_B))C = [C_j, 2∇_B^j C − ∇_B C^j] + [C_j, [C^j, C]]
 + 𝐁(Φ⊗∇_BΦ) + 𝐁(Φ⊗CΦ) + C^A C + ξ` (the first two terms are `backgroundDeturckForce`).
Rewrite by `symhEpsRhsConn_add_connection` (the slice `B t` is C² by `contDiff_torus_slice`)
and subtract `∂_t B = −∇_B^* F_B`, as in `hasDerivAt_backgroundDeturck_iff`. -/
theorem hasDerivAt_add_symhEpsRhsConn_iff (S : YMHSetting n 𝔤 V) (CA : 𝔤 →ₗ[ℝ] 𝔤)
    {I : Set ℝ} {B C : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S I B) {t : ℝ}
    (ht : t ∈ interior I) (hC : ContDiff ℝ 2 (C t ∘ torusProj)) (Φ : Torus2 → V)
    (ξε : Torus2 → OneFormVal 𝔤) (x : Torus2) :
    HasDerivAt (fun s => B s x + C s x) (symhEpsRhsConn S CA (B t + C t) (B t) Φ ξε x) t ↔
      HasDerivAt (fun s => C s x)
        (covLapCurv S S.bracket (B t) (C t) x + backgroundDeturckForce S (B t) (C t) x
          + WithLp.toLp 2 (fun k =>
              bil S (Φ x ⊗ₜ[ℝ] covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t) k Φ x))
          + WithLp.toLp 2 (fun k => bil S (Φ x ⊗ₜ[ℝ] S.ρStar (C t x k) (Φ x)))
          + WithLp.toLp 2 (fun k => CA (C t x k)) + ξε x) t := by
  have hSlice : ContDiff ℝ 2 (B t ∘ torusProj) :=
    contDiff_torus_slice (f := B) (hB.1.of_le (by simp)) (interior_subset ht)
  rw [symhEpsRhsConn_add_connection S CA hSlice hC]
  simp only [add_assoc]
  constructor
  · intro h
    have hSub : ((fun s => B s x + C s x) - fun s => B s x) = fun s => C s x :=
      funext fun s => add_sub_cancel_left (B s x) (C s x)
    simpa only [hSub, add_sub_cancel_left] using h.sub (hB.2 t ht x)
  · intro h
    exact (hB.2 t ht x).add h

/-- Internal (L7705–7714, "From Lemma `prelim:lem-linearization`, it follows that
`local:eq-C`"): if `(A, Φ)` solves SYMH-ε on `(0, T]` with background `B`, and `B` is a smooth
Yang–Mills flow on a time set containing `(0, T)`, then `C = A − B` and `Φ` solve both lines of
`local:eq-C` at every interior time. Only interior times enter, so `B(0) = A₀` of
`local:eq-B` (L7659–7661) plays no role, and `I` may be the flow's whole existence interval.
The slices `A t`, `B t`, `Φ t` are C^∞ (`t ∈ interior I` since `Ioo 0 T` is open), so
`hasDerivAt_add_symhEpsRhsConn_iff` (with `C = A − B`, `B t + C t = A t`) and
`symhEpsRhsHiggs_add_connection` apply. -/
theorem hasDerivAt_sub_background_of_isSYMHEpsSol (S : YMHSetting n 𝔤 V) {κ T : ℝ}
    {A₀ : TestDual (OneFormVal 𝔤)} {Φ₀ : TestDual V} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {CA : 𝔤 →ₗ[ℝ] 𝔤} {CΦ : V →ₗ[ℝ] V} {ξε : ℝ → Torus2 → OneFormVal 𝔤} {ζε : ℝ → Torus2 → V}
    {A : ℝ → Torus2 → OneFormVal 𝔤} {Φ : ℝ → Torus2 → V}
    (hsol : IsSYMHEpsSol S κ T A₀ Φ₀ B CA CΦ ξε ζε A Φ) {I : Set ℝ} (hB : IsYMFlowOn S I B)
    (hI : Ioo 0 T ⊆ I) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Torus2) :
    HasDerivAt (fun s => A s x - B s x)
        (covLapCurv S S.bracket (B t) (A t - B t) x
          + backgroundDeturckForce S (B t) (A t - B t) x
          + WithLp.toLp 2 (fun k => bil S
              (Φ t x ⊗ₜ[ℝ] covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t) k (Φ t) x))
          + WithLp.toLp 2 (fun k => bil S (Φ t x ⊗ₜ[ℝ] S.ρStar ((A t - B t) x k) (Φ t x)))
          + WithLp.toLp 2 (fun k => CA ((A t - B t) x k)) + ξε t x) t ∧
      HasDerivAt (fun s => Φ s x)
        (covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t) (Φ t) x
          + (∑ j : Fin 2, (2 : ℝ) • S.ρStar ((A t - B t) x j)
              (covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t) j (Φ t) x))
          + (∑ j : Fin 2, S.ρStar ((A t - B t) x j) (S.ρStar ((A t - B t) x j) (Φ t x)))
          - ‖Φ t x‖ ^ 2 • Φ t x + CΦ (Φ t x) + ζε t x) t := by
  have htI : t ∈ interior I := interior_mono hI (by rwa [interior_Ioo])
  have ht' : t ∈ Ioc 0 T := Ioo_subset_Ioc_self ht
  have hAt : ContDiff ℝ 2 (A t ∘ torusProj) :=
    contDiff_torus_slice (f := A) (hsol.2.1.of_le (by simp)) ht'
  have hBt : ContDiff ℝ 2 (B t ∘ torusProj) :=
    contDiff_torus_slice (f := B) (hB.1.of_le (by simp)) (hI ht)
  have hΦt : ContDiff ℝ 2 (Φ t ∘ torusProj) :=
    contDiff_torus_slice (f := Φ) (hsol.2.2.1.of_le (by simp)) ht'
  have hCt : ContDiff ℝ 2 ((A t - B t) ∘ torusProj) := hAt.sub hBt
  have hSum (s : ℝ) : B s + (A s - B s) = A s := add_sub_cancel _ _
  obtain ⟨hAd, hΦd⟩ := hsol.2.2.2.1 t ht x
  constructor
  · apply (hasDerivAt_add_symhEpsRhsConn_iff S CA (C := A - B) hB htI hCt (Φ t) (ξε t) x).mp
    simpa only [Pi.sub_apply, add_sub_cancel, hSum] using hAd
  · rw [← symhEpsRhsHiggs_add_connection S CΦ (ζε t)
      (hBt.of_le (by norm_num)) (hCt.of_le (by norm_num)) hΦt, hSum]
    exact hΦd

/-- Internal, TeX L7705–7714 and L10688–10697. Convert the two coordinate
velocities into the regularized pair of velocities on the same interior time.
Use `hasDerivAt_add_symhEpsRhsConn_iff` and `symhEpsRhsHiggs_add_connection`. -/
theorem hasDerivAt_symhEpsRhs_of_coordinate_velocities (S : YMHSetting n 𝔤 V)
    (CA : 𝔤 →ₗ[ℝ] 𝔤) (CΦ : V →ₗ[ℝ] V) {I : Set ℝ}
    {B C : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S I B)
    {t : ℝ} (ht : t ∈ interior I) (hC : ContDiff ℝ 2 (C t ∘ torusProj))
    (Φ : ℝ → Torus2 → V) (hΦ : ContDiff ℝ 2 (Φ t ∘ torusProj))
    (ξε : Torus2 → OneFormVal 𝔤) (ζε : Torus2 → V) (x : Torus2)
    (hconn : HasDerivAt (fun s => C s x)
      (covLapCurv S S.bracket (B t) (C t) x + backgroundDeturckForce S (B t) (C t) x
        + WithLp.toLp 2 (fun k => bil S (Φ t x ⊗ₜ[ℝ]
            covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t) k (Φ t) x))
        + WithLp.toLp 2 (fun k => bil S (Φ t x ⊗ₜ[ℝ] S.ρStar (C t x k) (Φ t x)))
        + WithLp.toLp 2 (fun k => CA (C t x k)) + ξε x) t)
    (hhiggs : HasDerivAt (fun s => Φ s x)
      (covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t) (Φ t) x
        + (∑ j : Fin 2, (2 : ℝ) • S.ρStar (C t x j)
            (covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t) j (Φ t) x))
        + (∑ j : Fin 2, S.ρStar (C t x j) (S.ρStar (C t x j) (Φ t x)))
        - ‖Φ t x‖ ^ 2 • Φ t x + CΦ (Φ t x) + ζε x) t) :
    HasDerivAt (fun s => B s x + C s x) (symhEpsRhsConn S CA (B t + C t) (B t) (Φ t) ξε x) t ∧
    HasDerivAt (fun s => Φ s x) (symhEpsRhsHiggs S CΦ (B t + C t) (B t) (Φ t) ζε x) t := by
  refine ⟨(hasDerivAt_add_symhEpsRhsConn_iff S CA hB ht hC (Φ t) ξε x).mpr hconn, ?_⟩
  have hBt : ContDiff ℝ 1 (B t ∘ torusProj) :=
    contDiff_torus_slice (f := B) (hB.1.of_le (by simp)) (interior_subset ht)
  rw [symhEpsRhsHiggs_add_connection S CΦ ζε hBt (hC.of_le (by norm_num)) hΦ]
  exact hhiggs

end EquationForC

/-! ## Equivariant products and finite high-high rewriting (#105, L2708–2731, L8764–8775,
and L8038–8052) -/

section EquivariantProductRule

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]

/-- Internal (L2716–2719, `prelim:eq-equivariant-product-rule` of
`prelim:lem-equivariant-product-rule`, bilinear case): for a continuous bilinear `Q` with
`act₃(X) Q(u, v) = Q(act₁(X) u, v) + Q(u, act₂(X) v)`,
`∇_{A,j} Q(u, v) = Q(∇_{A,j} u, v) + Q(u, ∇_{A,j} v)`. The printed hypothesis is group-level
equivariance `Q(ρ₁(g)u, ρ₂(g)v) = ρ₃(g) Q(u, v)` (author decision Q14); its derivative at
`g = e^{sX}`, `s = 0` is the infinitesimal identity assumed here (L2723–2731), whose derivation
waits for the group-level freeze. Proof: Euclidean product rule for `∂_j` plus the hypothesis at
`X = A_j(x)`. -/
theorem covD_bilin_apply (act₁ : 𝔤 →ₗ[ℝ] E₁ →ₗ[ℝ] E₁) (act₂ : 𝔤 →ₗ[ℝ] E₂ →ₗ[ℝ] E₂)
    (act₃ : 𝔤 →ₗ[ℝ] E₃ →ₗ[ℝ] E₃) (Q : E₁ →L[ℝ] E₂ →L[ℝ] E₃)
    (hQ : ∀ X u v, act₃ X (Q u v) = Q (act₁ X u) v + Q u (act₂ X v))
    (A : Torus2 → OneFormVal 𝔤) {u : Torus2 → E₁} {v : Torus2 → E₂}
    (hu : Differentiable ℝ (u ∘ torusProj)) (hv : Differentiable ℝ (v ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    covD act₃ A j (fun y => Q (u y) (v y)) x =
      Q (covD act₁ A j u x) (v x) + Q (u x) (covD act₂ A j v x) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hd := Q.hasFDerivAt_of_bilinear (hu y).hasFDerivAt (hv y).hasFDerivAt
  change HasFDerivAt ((fun z => Q (u z) (v z)) ∘ torusProj) _ y at hd
  simp only [covD, torusPartial_torusProj hd.differentiableAt j,
    torusPartial_torusProj (hu y) j, torusPartial_torusProj (hv y) j, hd.fderiv,
    add_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
    Function.comp_apply, hQ, map_add]
  abel

/-- Internal (L8764–8767, proof of `kernel:lem-commutator-integral` (L8736); uses
`prelim:lem-equivariant-product-rule` twice): the covariant Laplacian of an equivariant
bilinear product, `Δ_B Q(G, ψ) = Q(Δ_B G, ψ) + 2 Σ_ℓ Q(∇_ℓ G, ∇_ℓ ψ) + Q(G, Δ_B ψ)`.
Apply `covD_bilin_apply` to `Q(G, ψ)` and then to each `Q(∇_ℓ G, ψ)`, `Q(G, ∇_ℓ ψ)`; the
second application needs `∇_ℓ G`, `∇_ℓ ψ` differentiable (C² data, C¹ connection). Finite
dimensionality makes the frozen linear actions continuous. -/
theorem covLap_bilin_apply [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E₁]
    [FiniteDimensional ℝ E₂] (act₁ : 𝔤 →ₗ[ℝ] E₁ →ₗ[ℝ] E₁) (act₂ : 𝔤 →ₗ[ℝ] E₂ →ₗ[ℝ] E₂)
    (act₃ : 𝔤 →ₗ[ℝ] E₃ →ₗ[ℝ] E₃) (Q : E₁ →L[ℝ] E₂ →L[ℝ] E₃)
    (hQ : ∀ X u v, act₃ X (Q u v) = Q (act₁ X u) v + Q u (act₂ X v))
    {B : Torus2 → OneFormVal 𝔤} (hB : ContDiff ℝ 1 (B ∘ torusProj))
    {G : Torus2 → E₁} {ψ : Torus2 → E₂}
    (hG : ContDiff ℝ 2 (G ∘ torusProj)) (hψ : ContDiff ℝ 2 (ψ ∘ torusProj)) (x : Torus2) :
    covLap act₃ B (fun y => Q (G y) (ψ y)) x =
      Q (covLap act₁ B G x) (ψ x)
        + (2 : ℝ) • (∑ l : Fin 2, Q (covD act₁ B l G x) (covD act₂ B l ψ x))
        + Q (G x) (covLap act₂ B ψ x) := by
  have hGd := hG.differentiable (by norm_num)
  have hψd := hψ.differentiable (by norm_num)
  have hTerm (l : Fin 2) :
      covD act₃ B l (covD act₃ B l (fun y => Q (G y) (ψ y))) x =
        Q (covD act₁ B l (covD act₁ B l G) x) (ψ x)
          + (2 : ℝ) • Q (covD act₁ B l G x) (covD act₂ B l ψ x)
          + Q (G x) (covD act₂ B l (covD act₂ B l ψ) x) := by
    have hDG := differentiable_covD_lift_of_contDiff_two act₁ hB hG l
    have hDψ := differentiable_covD_lift_of_contDiff_two act₂ hB hψ l
    have hSplit : covD act₃ B l (fun y => Q (G y) (ψ y)) =
        (fun y => Q (covD act₁ B l G y) (ψ y)) +
        (fun y => Q (G y) (covD act₂ B l ψ y)) :=
      funext (covD_bilin_apply act₁ act₂ act₃ Q hQ B hGd hψd l)
    rw [hSplit, covD_apply_add_of_differentiable act₃ B
        (u := fun y => Q (covD act₁ B l G y) (ψ y))
        (v := fun y => Q (G y) (covD act₂ B l ψ y))
        ((Q.differentiable.comp hDG).clm_apply hψd)
        ((Q.differentiable.comp hGd).clm_apply hDψ),
      covD_bilin_apply act₁ act₂ act₃ Q hQ B hDG hψd,
      covD_bilin_apply act₁ act₂ act₃ Q hQ B hGd hDψ, two_smul]
    abel
  simp only [covLap, map_sum, sum_apply, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => hTerm l

/-- Internal (L8764–8767, first equality): the covariant heat operator of an equivariant
bilinear product at one point and time, `(∂_t − Δ_B) Q(G, ψ) = Q((∂_t − Δ_B)G, ψ)
 − 2 Σ_ℓ Q(∇_ℓ G, ∇_ℓ ψ) + Q(G, (∂_t − Δ_B)ψ)`, stated as a `HasDerivAt` with the velocities
`g`, `p` of `G`, `ψ` at `(t, x)`. Combine the bilinear time product rule with
`covLap_bilin_apply` at the slice `t`. -/
theorem hasDerivAt_bilin_heat [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E₁]
    [FiniteDimensional ℝ E₂] (act₁ : 𝔤 →ₗ[ℝ] E₁ →ₗ[ℝ] E₁) (act₂ : 𝔤 →ₗ[ℝ] E₂ →ₗ[ℝ] E₂)
    (act₃ : 𝔤 →ₗ[ℝ] E₃ →ₗ[ℝ] E₃) (Q : E₁ →L[ℝ] E₂ →L[ℝ] E₃)
    (hQ : ∀ X u v, act₃ X (Q u v) = Q (act₁ X u) v + Q u (act₂ X v))
    {B : Torus2 → OneFormVal 𝔤} (hB : ContDiff ℝ 1 (B ∘ torusProj))
    {G : ℝ → Torus2 → E₁} {ψ : ℝ → Torus2 → E₂} {t : ℝ}
    (hG : ContDiff ℝ 2 (G t ∘ torusProj)) (hψ : ContDiff ℝ 2 (ψ t ∘ torusProj))
    {x : Torus2} {g : E₁} {p : E₂} (hGt : HasDerivAt (fun s => G s x) g t)
    (hψt : HasDerivAt (fun s => ψ s x) p t) :
    HasDerivAt (fun s => Q (G s x) (ψ s x))
      (covLap act₃ B (fun y => Q (G t y) (ψ t y)) x
        + (Q (g - covLap act₁ B (G t) x) (ψ t x)
          - (2 : ℝ) • (∑ l : Fin 2, Q (covD act₁ B l (G t) x) (covD act₂ B l (ψ t) x))
          + Q (G t x) (p - covLap act₂ B (ψ t) x))) t := by
  have hProd : HasDerivAt (fun s => Q (G s x) (ψ s x))
      (Q (G t x) p + Q g (ψ t x)) t := by
    simpa using (Q.hasFDerivAt_of_bilinear hGt.hasFDerivAt hψt.hasFDerivAt).hasDerivAt
  rw [covLap_bilin_apply act₁ act₂ act₃ Q hQ hB hG hψ]
  convert hProd using 1
  simp only [map_sub, sub_apply]
  abel

/-- Internal (L8038–8052, `local:lem-rewriting-high-high`, for a finite family of dyadic block
pairs split by any decidable predicate `P` on exponent pairs):
`Σ_s Q(U_M, ∇_j V_N) = −Σ_{s, P} Q(∇_j U_M, V_N) + ∇_j Σ_{s, P} Q(U_M, V_N)
 + Σ_{s, ¬P} Q(U_M, ∇_j V_N)`, with `M = 2^m`, `N = 2^n` for `(m, n) ∈ s`.
The source's instance is `P (m, n) := M ∼_θ N`, i.e.
`¬ (2:ℝ)^m ≤ ((2:ℝ)^n)^(1-θ) ∧ ¬ (2:ℝ)^n ≤ ((2:ℝ)^m)^(1-θ)` (`local:eq-ll-theta`, L7938–7943),
so that the three sums are `Q(∇_j U ⊙∼ V)`, `Q(U ⊙∼ V)` and `Q(U ⊙≁ ∇_j V)` restricted to `s`.
Split `s` by `Finset.sum_filter_add_sum_filter_not` and apply `covD_bilin_apply` to each term
with `P`; `∇_j` commutes with the finite sum since those blocks are differentiable. The infinite
paraproducts of `local:def-paraproduct` (pending, Q6) are not used; `s` is any finite set of
exponent pairs (e.g. those with `2^m, 2^n ≥ N_lo`). -/
theorem sum_bilin_covD_eq_filter_add (act₁ : 𝔤 →ₗ[ℝ] E₁ →ₗ[ℝ] E₁) (act₂ : 𝔤 →ₗ[ℝ] E₂ →ₗ[ℝ] E₂)
    (act₃ : 𝔤 →ₗ[ℝ] E₃ →ₗ[ℝ] E₃) (Q : E₁ →L[ℝ] E₂ →L[ℝ] E₃)
    (hQ : ∀ X u v, act₃ X (Q u v) = Q (act₁ X u) v + Q u (act₂ X v))
    (A : Torus2 → OneFormVal 𝔤) (P : ℕ × ℕ → Prop) [DecidablePred P] (s : Finset (ℕ × ℕ))
    {U : ℕ → Torus2 → E₁} {W : ℕ → Torus2 → E₂}
    (hU : ∀ p ∈ s, P p → Differentiable ℝ (U p.1 ∘ torusProj))
    (hW : ∀ p ∈ s, P p → Differentiable ℝ (W p.2 ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    ∑ p ∈ s, Q (U p.1 x) (covD act₂ A j (W p.2) x) =
      -(∑ p ∈ s.filter P, Q (covD act₁ A j (U p.1) x) (W p.2 x))
        + covD act₃ A j (fun y => ∑ p ∈ s.filter P, Q (U p.1 y) (W p.2 y)) x
        + ∑ p ∈ s.filter (fun p => ¬ P p), Q (U p.1 x) (covD act₂ A j (W p.2) x) := by
  let f (p : ℕ × ℕ) (y : Torus2) := Q (U p.1 y) (W p.2 y)
  have hDiff (p : ℕ × ℕ) (hp : p ∈ s.filter P) :
      Differentiable ℝ (f p ∘ torusProj) := by
    obtain ⟨hs, hP⟩ := Finset.mem_filter.mp hp
    exact (Q.differentiable.comp (hU p hs hP)).clm_apply (hW p hs hP)
  have hPartial : torusPartial j (fun y => ∑ p ∈ s.filter P, f p y) x =
      ∑ p ∈ s.filter P, torusPartial j (f p) x := by
    obtain ⟨y, rfl⟩ := torusProj_surjective x
    have hd (p : ℕ × ℕ) (hp : p ∈ s.filter P) := hDiff p hp y
    have hLift : (fun z => ∑ p ∈ s.filter P, f p z) ∘ torusProj =
        fun z => ∑ p ∈ s.filter P, (f p ∘ torusProj) z := rfl
    have hSumDiff : DifferentiableAt ℝ ((fun z => ∑ p ∈ s.filter P, f p z) ∘ torusProj) y :=
      DifferentiableAt.fun_sum hd
    rw [torusPartial_torusProj hSumDiff j, hLift, fderiv_fun_sum hd, sum_apply]
    exact Finset.sum_congr rfl fun p hp => (torusPartial_torusProj (hd p hp) j).symm
  have hSum : covD act₃ A j (fun y => ∑ p ∈ s.filter P, f p y) x =
      ∑ p ∈ s.filter P, covD act₃ A j (f p) x := by
    simp only [covD, hPartial, map_sum, Finset.sum_add_distrib]
  change _ = _ + covD act₃ A j (fun y => ∑ p ∈ s.filter P, f p y) x + _
  rw [← Finset.sum_filter_add_sum_filter_not s P, hSum]
  congr 1
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hs, hP⟩ := Finset.mem_filter.mp hp
  dsimp only [f]
  rw [covD_bilin_apply act₁ act₂ act₃ Q hQ A (hU p hs hP) (hW p hs hP), neg_add_cancel_left]

end EquivariantProductRule

section Equivariance

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

open scoped Matrix.Norms.Operator in
/-- The exponential adjoint path starts at the identity and has bracket velocity at zero. -/
private theorem gaugeExpAdjoint_line_at_zero (S : YMHSetting n 𝔤 V) (X Y : 𝔤) :
    S.gaugeExpAdjoint (0 : 𝔤) Y = Y ∧
      HasDerivAt (fun s : ℝ => S.gaugeExpAdjoint (s • X) Y) (S.bracket X Y) 0 := by
  let matrixMetric : MetricSpace (GaugeMatrixSpace n) := inferInstance
  let : TopologicalSpace (GaugeMatrixSpace n) :=
    matrixMetric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let f (s : ℝ) := S.gaugeExpAdjoint (s • X) Y
  let e (s : ℝ) := S.gaugeExpMatrix (s • X)
  have hLine : HasDerivAt (fun s : ℝ => s • X) X 0 := by
    simpa only [id, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const X
  have he : HasDerivAt e (S.ι X) 0 := by
    have hd := (S.contDiff_gaugeExpMatrix.differentiable (by simp) 0).hasFDerivAt
    have h := S.iota_gaugeExpRightLogDifferential 0 X
    rw [S.gaugeExpRightLogDifferential_zero, ContinuousLinearMap.id_apply,
      YMHSetting.gaugeExpMatrix, map_zero, NormedSpace.exp_zero, Matrix.transpose_one,
      mul_one] at h
    exact (hd.comp_hasDerivAt_of_eq 0 hLine (zero_smul ℝ X).symm).congr_deriv h.symm
  have he₀ : e 0 = 1 := by simp [e, YMHSetting.gaugeExpMatrix]
  have hConj : (fun s => S.ι (f s) * e s) = fun s => e s * S.ι Y := by
    funext s
    let g := S.gaugeExpElement (s • X)
    change S.ι (S.gaugeExpAdjoint (s • X) Y) * e s = e s * S.ι Y
    have hg : S.matrixOf g = e s := S.coe_gaugeExpElement (s • X)
    rw [← hg, S.gaugeExpAdjoint_eq, S.iota_matrixAdjointOperator]
    change S.matrixOf g * S.ι Y * S.matrixOf g⁻¹ * S.matrixOf g = S.matrixOf g * S.ι Y
    rw [mul_assoc (S.matrixOf g * S.ι Y), ← S.matrixOf_mul, inv_mul_cancel,
      S.matrixOf_one, mul_one]
  have hf₀ : f 0 = Y := by
    apply S.ι_injective
    simpa only [he₀, mul_one, one_mul] using congrFun hConj 0
  have hf : DifferentiableAt ℝ f 0 :=
    ((S.contDiff_gaugeExpAdjoint.differentiable (by simp) _).comp 0
      hLine.differentiableAt).clm_apply (differentiableAt_const Y)
  have hιf := S.ι.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hf.hasDerivAt
  have hRight := he.mul_const (S.ι Y)
  rw [← hConj] at hRight
  have h := (hιf.mul he).unique hRight
  change S.ι (deriv f 0) * e 0 + S.ι (f 0) * S.ι X = S.ι X * S.ι Y at h
  rw [he₀, hf₀, mul_one, ← eq_sub_iff_add_eq] at h
  exact ⟨by simpa only [f, zero_smul] using hf₀,
    hf.hasDerivAt.congr_deriv (S.ι_injective (h.trans (S.ι_bracket X Y).symm))⟩

/-- The gauge exponential gives a path through each noise vector with velocity `yAct`. -/
private theorem exists_yRepRelated_exp_line (S : YMHSetting n 𝔤 V) (X : 𝔤) (u : NoiseSpace 𝔤 V) :
    ∃ f : ℝ → NoiseSpace 𝔤 V, f 0 = u ∧ HasDerivAt f (yAct S X u) 0 ∧
      ∀ s : ℝ, IsYRepRelated S (S.gaugeExpElement (s • X)) u (f s) := by
  let γ (s : ℝ) := S.gaugeExpElement (s • X)
  let a (s : ℝ) (j : Fin 2) := S.gaugeExpAdjoint (s • X) (u.fst j)
  let b (s : ℝ) := S.ρ (γ s) u.snd
  have hρ (s : ℝ) : (S.ρ (γ s) : V →L[ℝ] V) = NormedSpace.exp (s • S.ρStar X) :=
    S.ρ_exp X s (γ s) (by simpa only [YMHSetting.gaugeExpMatrix, map_smul] using
      S.coe_gaugeExpElement (s • X))
  have hb : HasDerivAt b (S.ρStar X u.snd) 0 := by
    have hExp : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • S.ρStar X)) (S.ρStar X) 0 := by
      simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
        hasDerivAt_exp_smul_const (S.ρStar X) (0 : ℝ)
    change HasDerivAt (fun s => (S.ρ (γ s) : V →L[ℝ] V) u.snd) _ _
    simpa only [← hρ, map_zero, add_zero] using
      hExp.clm_apply (hasDerivAt_const (0 : ℝ) u.snd)
  have ha : HasDerivAt a (fun j => S.bracket X (u.fst j)) 0 :=
    hasDerivAt_pi.mpr fun j => (gaugeExpAdjoint_line_at_zero S X (u.fst j)).2
  let toOneForm := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm
  let toNoise := (WithLp.prodContinuousLinearEquiv 2 ℝ (OneFormVal 𝔤) V).symm
  have hOneForm := toOneForm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 ha
  refine ⟨fun s => toNoise (toOneForm (a s), b s), ?_, ?_, ?_⟩
  · apply WithLp.ofLp_injective 2
    refine Prod.ext (PiLp.ext fun j => ?_) ?_
    · change a 0 j = u.fst j
      simpa only [a, zero_smul] using (gaugeExpAdjoint_line_at_zero S X (u.fst j)).1
    · change b 0 = u.snd
      simp only [b, γ, zero_smul, S.gaugeExpElement_zero, map_one]
      rfl
  · exact toNoise.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hOneForm.prodMk hb)
  · intro s
    exact ⟨fun j => S.iota_matrixAdjointOperator (γ s) (u.fst j), rfl⟩

/-- Injectivity of `ι` makes the relational gauge action single-valued. -/
private theorem yRepRelated_target_eq (S : YMHSetting n 𝔤 V) {γ : S.G}
    {u v w : NoiseSpace 𝔤 V} (hv : IsYRepRelated S γ u v) (hw : IsYRepRelated S γ u w) :
    v = w :=
  WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun j => S.ι_injective ((hv.1 j).trans (hw.1 j).symm))
    (hv.2.trans hw.2.symm))

/-- Internal: the infinitesimal form of the equivariance hypothesis on `L` in the frozen third
trichotomy estimate. The hypothesis `hL` is that hypothesis verbatim.

The proof builds, for `γ_s = S.gaugeExpElement (s • X)`, a `u_s` with `IsYRepRelated S γ_s u u_s`
(`gaugeExpAdjoint`, `ρ_exp`). Then `hL` and `ι_injective` give `L u_s = ρ_Y(γ_s) (L u)`, and
the claim follows by differentiating at `s = 0` (`ι_bracket`, `ρ_exp`). -/
theorem yAct_commute_linear_of_rep (S : YMHSetting n 𝔤 V)
    (L : NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V)
    (hL : ∀ (γ : S.G) (u u' : NoiseSpace 𝔤 V), IsYRepRelated S γ u u' →
      IsYRepRelated S γ (L u) (L u')) (X : 𝔤) (u : NoiseSpace 𝔤 V) :
    yAct S X (L u) = L (yAct S X u) := by
  obtain ⟨f, _, hf, hRep⟩ := exists_yRepRelated_exp_line S X u
  obtain ⟨g, _, hg, hRepL⟩ := exists_yRepRelated_exp_line S X (L u)
  have hEq : (fun s => L (f s)) = g := funext fun s =>
    yRepRelated_target_eq S (hL _ _ _ (hRep s)) (hRepL s)
  have hLf : HasDerivAt (fun s => L (f s)) (L (yAct S X u)) 0 :=
    L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hf
  rw [hEq] at hLf
  exact hg.unique hLf

/-- Internal: the infinitesimal form of the equivariance hypothesis on `Q` in the frozen second
trichotomy estimate.

The derivation is the one for `yAct_commute_linear_of_rep`, applied to the bilinear `Q`. The
conclusion is the `hQ` premise of `covD_bilin_apply` (after `LinearMap.toContinuousLinearMap`). -/
theorem yAct_bilin_of_equivariant (S : YMHSetting n 𝔤 V)
    (Q : NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V)
    (hQ : IsYEquivariant S Q) (X : 𝔤) (u v : NoiseSpace 𝔤 V) :
    yAct S X (Q u v) = Q (yAct S X u) v + Q u (yAct S X v) := by
  obtain ⟨f, hf₀, hf, hRepU⟩ := exists_yRepRelated_exp_line S X u
  obtain ⟨g, hg₀, hg, hRepV⟩ := exists_yRepRelated_exp_line S X v
  obtain ⟨k, _, hk, hRepQ⟩ := exists_yRepRelated_exp_line S X (Q u v)
  have hEq : (fun s => Q (f s) (g s)) = k := funext fun s =>
    yRepRelated_target_eq S (hQ _ _ _ _ _ (hRepU s) (hRepV s)) (hRepQ s)
  have hQg : HasDerivAt (fun s => Q (f s) (g s))
      (Q (yAct S X u) v + Q u (yAct S X v)) 0 := by
    simpa [hf₀, hg₀, add_comm] using
      (Q.toContinuousBilinearMap.hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt).hasDerivAt
  rw [hEq] at hQg
  exact hk.unique hQg

end Equivariance

namespace Proofs

open Filter MeasureTheory
open scoped ENNReal

private theorem schauderCylinder_eq_restrict (T : ℝ) :
    schauderCylinder T = volume.restrict (Ioc (0 : ℝ) T ×ˢ (univ : Set Torus2)) :=
  Measure.restrict_prod_eq_prod_univ _

private theorem schauderCylinder_ae_time_pos (T : ℝ) :
    ∀ᵐ z ∂schauderCylinder T, 0 < z.1 := by
  rw [schauderCylinder_eq_restrict]
  exact (ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun _ hz => hz.1.1

section WeightedJointNorm

variable {E E₁ E₂ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]

omit [CompleteSpace E] [CompleteSpace E₁] [CompleteSpace E₂] in
/-- TeX L8634–8641 and L8648–8650. Use the operator norm of the continuous bilinear map
after multiplying the weights. If one norm is zero the product field vanishes almost everywhere. -/
theorem weightedJointENorm_bilinear_le
    (Q : E₁ →L[ℝ] E₂ →L[ℝ] E) {T η₁ η₂ : ℝ} (f : SchauderCylinderField E₁)
    (g : SchauderCylinderField E₂) :
    schauderWeightedJointENorm T (η₁ + η₂) (fun t x => Q (f t x) (g t x)) ≤
      (1 + ‖Q‖ₑ) * (schauderWeightedJointENorm T η₁ f * schauderWeightedJointENorm T η₂ g) := by
  let μ := schauderCylinder T
  let F := Function.uncurry (schauderWeightedField η₁ f)
  let G := Function.uncurry (schauderWeightedField η₂ g)
  let W₁ := eLpNorm F ⊤ μ
  let W₂ := eLpNorm G ⊤ μ
  have hWeight : Function.uncurry
      (schauderWeightedField (η₁ + η₂) (fun t x => Q (f t x) (g t x)))
      =ᵐ[μ] fun z => Q (F z) (G z) := by
    filter_upwards [schauderCylinder_ae_time_pos T] with z hz
    change z.1 ^ (-(η₁ + η₂) / 2) • Q (f z.1 z.2) (g z.1 z.2) =
      Q (z.1 ^ (-η₁ / 2) • f z.1 z.2) (z.1 ^ (-η₂ / 2) • g z.1 z.2)
    rw [show -(η₁ + η₂) / 2 = -η₂ / 2 + -η₁ / 2 by ring, Real.rpow_add hz]
    simp only [map_smul, smul_apply, smul_smul]
  change eLpNorm _ ⊤ μ ≤ (1 + ‖Q‖ₑ) * (W₁ * W₂)
  rw [eLpNorm_congr_ae hWeight]
  by_cases h₁ : W₁ = 0
  · have hF : F =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff ENNReal.top_ne_zero).mp h₁
    rw [eLpNorm_eq_zero_of_ae_zero (hF.mono fun z hz => by simp [hz]), h₁, zero_mul, mul_zero]
  by_cases h₂ : W₂ = 0
  · have hG : G =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff ENNReal.top_ne_zero).mp h₂
    rw [eLpNorm_eq_zero_of_ae_zero (hG.mono fun z hz => by simp [hz]), h₂, mul_zero, mul_zero]
  have hQ : (1 + ‖Q‖ₑ) ≠ 0 := by positivity
  by_cases h₁' : W₁ = ⊤
  · rw [h₁', ENNReal.top_mul h₂, ENNReal.mul_top hQ]
    exact le_top
  by_cases h₂' : W₂ = ⊤
  · rw [h₂', ENNReal.mul_top h₁, ENNReal.mul_top hQ]
    exact le_top
  have hF := aestronglyMeasurable_of_eLpNorm_ne_top h₁'
  have hG := aestronglyMeasurable_of_eLpNorm_ne_top h₂'
  have hFBound : ∀ᵐ z ∂μ, ‖F z‖ₑ ≤ W₁ := by
    simpa only [W₁, eLpNorm_exponent_top hF] using enorm_ae_le_eLpNormEssSup F μ
  have hGBound : ∀ᵐ z ∂μ, ‖G z‖ₑ ≤ W₂ := by
    simpa only [W₂, eLpNorm_exponent_top hG] using enorm_ae_le_eLpNormEssSup G μ
  rw [eLpNorm_exponent_top (Q.aestronglyMeasurable_comp₂ hF hG)]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  filter_upwards [hFBound, hGBound] with z hzF hzG
  have hOp : ‖Q (F z) (G z)‖ ≤ ‖Q‖ * ‖F z‖ * ‖G z‖ :=
    ((Q (F z)).le_opNorm (G z)).trans
      (mul_le_mul_of_nonneg_right (Q.le_opNorm (F z)) (norm_nonneg _))
  have hOpₑ : ‖Q (F z) (G z)‖ₑ ≤ ‖Q‖ₑ * ‖F z‖ₑ * ‖G z‖ₑ := by
    simpa only [← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg Q),
      ENNReal.ofReal_mul (mul_nonneg (norm_nonneg Q) (norm_nonneg (F z)))] using
      ENNReal.ofReal_le_ofReal hOp
  rw [mul_assoc] at hOpₑ
  exact hOpₑ.trans (mul_le_mul' le_add_self (mul_le_mul' hzF hzG))

omit [CompleteSpace E] in
/-- TeX L8637–8641 and L8648–8650. Integrate t^(η/2) against the a.e. bound and recover
joint measurability from the finite L∞ norm by division by the positive time weight. -/
theorem integrable_of_weightedJointENorm_lt_top
    {T η : ℝ} (hT : 0 < T) (hη : -2 < η) {f : SchauderCylinderField E}
    (hf : schauderWeightedJointENorm T η f < ⊤) :
    Integrable (Function.uncurry f) (schauderCylinder T) := by
  let μ := schauderCylinder T
  let F := Function.uncurry (schauderWeightedField η f)
  let W := eLpNorm F ⊤ μ
  have hW : W ≠ ⊤ := hf.ne
  have hF := aestronglyMeasurable_of_eLpNorm_ne_top hW
  have hpow : Integrable (fun z : ℝ × Torus2 => z.1 ^ (η / 2)) μ := by
    have hI := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T)
      (r := η / 2) (by linarith)
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hI).comp_fst volume
  have hRecover : (fun z : ℝ × Torus2 => z.1 ^ (η / 2) • F z) =ᵐ[μ] Function.uncurry f := by
    filter_upwards [schauderCylinder_ae_time_pos T] with z hz
    change z.1 ^ (η / 2) • (z.1 ^ (-η / 2) • f z.1 z.2) = f z.1 z.2
    rw [smul_smul, ← Real.rpow_add hz, show η / 2 + -η / 2 = 0 by ring,
      Real.rpow_zero, one_smul]
  have hBound : ∀ᵐ z ∂μ, ‖F z‖ₑ ≤ W := by
    simpa only [W, eLpNorm_exponent_top hF] using enorm_ae_le_eLpNormEssSup F μ
  refine (hpow.mul_const W.toReal).mono' (hpow.aestronglyMeasurable.smul hF |>.congr hRecover) ?_
  filter_upwards [schauderCylinder_ae_time_pos T, hRecover, hBound] with z hz hEq hLe
  rw [← hEq, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hz.le _)]
  exact mul_le_mul_of_nonneg_left (by simpa only [toReal_enorm] using ENNReal.toReal_mono hW hLe)
    (Real.rpow_nonneg hz.le _)

end WeightedJointNorm

section DyadicRows

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

private theorem continuousOn_schauder_sourceRow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : ℝ → (Torus2 → E) → Torus2 → E} {T t : ℝ} {K : OperatorKernel E}
    (hK : IsFundamentalSolOn L T K) (ht : t ≤ T) (x : Torus2) :
    ContinuousOn (fun z : ℝ × Torus2 => K z.1 z.2 t x) (Ioo 0 t ×ˢ univ) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let P : ℝ × (Fin 2 → ℝ) → ℝ × Torus2 := Prod.map id torusProj
  have hP : IsOpenQuotientMap P := IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
  rw [continuousOn_iff_continuous_domRestrict]
  apply (hP.restrictPreimage (Ioo 0 t ×ˢ univ)).continuous_comp_iff.mp
  let R (z : ℝ × (Fin 2 → ℝ)) := (z.1, z.2, t, ξ)
  have hR : Continuous R := continuous_fst.prodMk
    (continuous_snd.prodMk (continuous_const.prodMk continuous_const))
  exact hK.1.continuousOn.comp_continuous (hR.comp continuous_subtype_val)
    (fun z => ⟨z.property.1.1, z.property.1.2, ht⟩)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem schauder_norm_yEndSum_le_max
    (a : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) (b : V →L[ℝ] V) :
    ‖yEndSum a b‖ ≤ max ‖a‖ ‖b‖ := by
  let M := max ‖a‖ ‖b‖
  have hM : 0 ≤ M := (norm_nonneg a).trans (le_max_left _ _)
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro z
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg z))).mp
  change ‖WithLp.toLp 2 (a z.fst, b z.snd)‖ ^ 2 ≤ (M * ‖z‖) ^ 2
  rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2 z,
    mul_add, ← mul_pow, ← mul_pow]
  refine add_le_add ?_ ?_ <;> apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  · exact (a.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact (b.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- TeX L8344–8351, L8440–8449 and L8653–8657. Use the zeroth-order scalar and
curvature-kernel estimates on the positive lag window. Finite loss gives a finite
uniform row bound and the kernel is jointly measurable there. -/
theorem section7_dyadic_rows_preserveL1_of_finite_loss (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ (ϰ : ℝ) (χ : ℝ → ℝ), χ ∈ dyadicCutoffClass →
    ∀ {T N : ℝ} {B : SchauderCylinderField (OneFormVal 𝔤)}
      {p : OperatorKernel V} {K : OperatorKernel Y},
      0 < T → T ≤ 1 / 128 → 0 < N → IsYMFlowOn S (Ioc 0 T) B →
      IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
      SchauderKernelChoice S T B p K →
      lossFactor S C₀ ϰ T B < ⊤ → DyadicRowsPreserveL1 K χ T N := by
  let c := 2 * ‖S.bracket.toContinuousBilinearMap‖
  have hc : 0 ≤ c :=
    mul_nonneg zero_le_two (ContinuousLinearMap.opNorm_nonneg S.bracket.toContinuousBilinearMap)
  filter_upwards [eventually_ge_atTop c] with C₀ hC₀
  intro ϰ χ hχ T N B p K _ hTsmall hN hB hp hK hLoss f hf t ht x
  let F := fun r => curvature S (B r)
  let Gr := gronwallFactor C₀ F 0 T
  have hGrLoss : Gr ≤ lossFactor S C₀ ϰ T B := by
    unfold lossFactor
    refine le_mul_of_one_le_right' (one_le_pow₀ ?_)
    rw [add_assoc]
    exact le_self_add
  have hGr : Gr ≠ ⊤ := (hGrLoss.trans_lt hLoss).ne
  let A := max 1 Gr.toReal
  have hA : 0 ≤ A := zero_le_one.trans (le_max_left _ _)
  have hExp {s : ℝ} (hs : s ∈ Ioo 0 t) :
      Real.exp (c * ∫ r in s..t, ⨆ y : Torus2, ‖F r y 0 1‖) ≤ A := by
    apply le_trans _ (le_max_right _ _)
    apply (ENNReal.ofReal_le_iff_le_toReal hGr).mp
    exact (ofReal_exp_curvature01_le_gronwallFactor S B hc hs.2.le).trans
      ((gronwallFactor_mono_const hC₀ F s t).trans
        (gronwallFactor_mono_interval (hc.trans hC₀) F hs.1.le ht.2))
  have hSmooth {s : ℝ} (hs : s ∈ Ioo 0 t) :
      ∀ r ∈ Ioo s t, ContDiff ℝ 1 (B r ∘ torusProj) := by
    intro r hr
    exact contDiff_torusLift_slice (hB.1.of_le (by simp))
      ⟨hs.1.trans hr.1, hr.2.le.trans ht.2⟩
  have hpBound {s : ℝ} (hs : s ∈ Ioo 0 t) (y : Torus2) :
      ‖p s y t x‖ ≤ torusHeatKernel (t - s) (x - y) :=
    norm_isCovHeatKernel_le_torusHeatKernel_of_skew _ S.inner_rhoStar_left hp
      hs.1 hs.2 ht.2 (hSmooth hs) y x
  have hFirst : ∃ q : OperatorKernel (OneFormVal 𝔤), K = yKernel q p ∧
      ContinuousOn (fun z : ℝ × Torus2 => q z.1 z.2 t x) (Ioo 0 t ×ˢ univ) ∧
      ∀ s ∈ Ioo 0 t, ∀ y : Torus2, ‖q s y t x‖ ≤ A * torusHeatKernel (t - s) (x - y) := by
    rcases hK with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · refine ⟨q, rfl, continuousOn_schauder_sourceRow hq ht.2 x, fun s hs y => ?_⟩
      exact (norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel S hB hq hs.1 hs.2 ht.2 y x).trans
        (mul_le_mul_of_nonneg_right (hExp hs) (torusHeatKernel_pos (sub_pos.mpr hs.2) _).le)
    · refine ⟨q, rfl, continuousOn_schauder_sourceRow hq ht.2 x, fun s hs y => ?_⟩
      exact (norm_isCovHeatKernel_le_torusHeatKernel_of_skew _
        (oneFormAct_skew S.bracket S.inner_bracket_left) hq hs.1 hs.2 ht.2 (hSmooth hs) y x).trans
        (le_mul_of_one_le_left (torusHeatKernel_pos (sub_pos.mpr hs.2) _).le (le_max_left _ _))
  obtain ⟨q, rfl, hqCont, hqBound⟩ := hFirst
  let D : Set (ℝ × Torus2) := Ioo 0 t ×ˢ univ
  let row (z : ℝ × Torus2) := dyadicKernel (yKernel q p) χ N t x z.1 z.2
  have hD : MeasurableSet D := measurableSet_Ioo.prod MeasurableSet.univ
  have hμ : volume.restrict D ≤ schauderCylinder T := by
    rw [schauderCylinder_eq_restrict]
    exact Measure.restrict_mono_set _
      (prod_mono (fun _ hs => ⟨hs.1, hs.2.le.trans ht.2⟩) Subset.rfl)
  have hfD := hf.mono_measure hμ
  have hRowCont : ContinuousOn row D := by
    have hpCont : ContinuousOn (fun z : ℝ × Torus2 => p z.1 z.2 t x) D :=
      continuousOn_schauder_sourceRow hp ht.2 x
    let P := WithLp.prodContinuousLinearEquiv 2 ℝ (OneFormVal 𝔤) V
    have hSum : ContinuousOn (fun z : ℝ × Torus2 => yKernel q p z.1 z.2 t x) D := by
      change ContinuousOn (fun z : ℝ × Torus2 => P.symm.toContinuousLinearMap.comp
        (((q z.1 z.2 t x).prodMap (p z.1 z.2 t x)).comp P.toContinuousLinearMap)) D
      exact continuousOn_const.clm_comp
        ((ContinuousOn.prod_mapL ℝ hqCont hpCont).clm_comp continuousOn_const)
    have hCut : Continuous (fun z : ℝ × Torus2 => χ (N ^ 2 * (t - z.1))) :=
      hχ.1.continuous.comp (continuous_const.mul (continuous_const.sub continuous_fst))
    exact hCut.continuousOn.smul hSum
  obtain ⟨C, hC, hHeat⟩ := exists_norm_torusHeatKernel_le_small
  let M := A * (C * (16 * N ^ 2))
  have hRowBound {s : ℝ} (hs : s ∈ Ioo 0 t) (y : Torus2) : ‖row (s, y)‖ ≤ M := by
    change ‖χ (N ^ 2 * (t - s)) • yEndSum (q s y t x) (p s y t x)‖ ≤ M
    refine (ContinuousLinearMap.opNorm_smul_le (χ (N ^ 2 * (t - s)))
      (yEndSum (q s y t x) (p s y t x))).trans ?_
    have hLag := sub_pos.mpr hs.2
    have hLag₁ : t - s ≤ 1 := by linarith [ht.2, hs.1]
    have hN₂ : 0 < N ^ 2 := sq_pos_of_pos hN
    by_cases hCut : χ (N ^ 2 * (t - s)) = 0
    · rw [hCut, norm_zero, zero_mul]
      exact mul_nonneg hA (mul_nonneg hC (by positivity))
    have hSupport := (hχ.2.2.1 (Function.mem_support.mpr hCut)).1
    have hInv : (t - s)⁻¹ ≤ 16 * N ^ 2 := by
      rw [← one_div]
      apply (div_le_iff₀ hLag).2
      nlinarith only [hSupport]
    have hHeatBound : torusHeatKernel (t - s) (x - y) ≤ C * (16 * N ^ 2) :=
      (le_abs_self _).trans ((hHeat _ hLag hLag₁ _).trans (mul_le_mul_of_nonneg_left hInv hC))
    have hCutNorm : ‖χ (N ^ 2 * (t - s))‖ ≤ 1 := by
      obtain ⟨hlo, hhi⟩ := hχ.2.1 _ (mul_nonneg hN₂.le hLag.le)
      rwa [Real.norm_of_nonneg hlo]
    have hDiag : ‖yEndSum (q s y t x) (p s y t x)‖ ≤
        A * torusHeatKernel (t - s) (x - y) := by
      refine (schauder_norm_yEndSum_le_max _ _).trans (max_le (hqBound s hs y) ?_)
      exact (hpBound hs y).trans
        (le_mul_of_one_le_left (torusHeatKernel_pos hLag _).le (le_max_left _ _))
    exact (mul_le_of_le_one_left
      (ContinuousLinearMap.opNorm_nonneg (yEndSum (q s y t x) (p s y t x))) hCutNorm).trans
      (hDiag.trans (mul_le_mul_of_nonneg_left hHeatBound hA))
  have hMeas : AEStronglyMeasurable (fun z => row z (f z.1 z.2)) (volume.restrict D) :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂
      (hRowCont.aestronglyMeasurable hD) hfD.aestronglyMeasurable
  refine (hfD.norm.const_mul M).mono' hMeas ?_
  filter_upwards [ae_restrict_mem hD] with z hz
  exact ((row z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hRowBound hz.1 _) (norm_nonneg _))

end DyadicRows

section SliceAndLinear

open scoped Topology

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

private theorem covariantAnsatz_torusProj_add_single (y : Fin 2 → ℝ) (i : Fin 2) (s : ℝ) :
    torusProj (y + s • Pi.single i 1) =
      torusProj y + Pi.single i (s : AddCircle (2 * Real.pi)) := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [torusProj]
  · simp [torusProj, hj]

/-- Internal, TeX L8541–8546 and L10231–10253. Recover continuous ordinary coordinate
partials from the genuine covariant first word and the continuous connection. -/
theorem schauderSliceC1_of_parabolic
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤) {T : ℝ}
    (hB : IsYMFlowOn S (Ioc 0 T) B) (f : ℝ → Torus2 → Y)
    (hf : IsParabolicC10On (yAct S) B T f) :
    schauderSliceC1 T f := by
  intro t ht
  have hs : Continuous torusProj := continuous_pi fun i =>
    (AddCircle.continuous_mk' (2 * Real.pi)).comp (continuous_apply i)
  have hslice : ∀ u : ℝ → Torus2 → Y,
      ContinuousOn (Function.uncurry u) (Ioc 0 T ×ˢ univ) → Continuous (u t) := by
    intro u hu
    exact hu.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨ht, mem_univ x⟩)
  have hBslice : Continuous (fun y : Fin 2 → ℝ => B t (torusProj y)) :=
    hB.1.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun y => ⟨ht, mem_univ y⟩)
  have hf₀ : Continuous (f t) := hslice f (hf [] (by decide)).1
  have hpartial (i : Fin 2) :
      Continuous (fun y : Fin 2 → ℝ => torusPartial i (f t) (torusProj y)) := by
    have hcov : Continuous (covD (yAct S) (B t) i (f t)) :=
      hslice _ (hf [some i] (by simp [parabolicOrder])).1
    have hBi : Continuous (fun y : Fin 2 → ℝ => B t (torusProj y) i) :=
      (PiLp.continuous_apply 2 _ i).comp hBslice
    have hact : Continuous (fun y : Fin 2 → ℝ => yAct S (B t (torusProj y) i)
        (f t (torusProj y))) :=
      ((yAct S).toContinuousBilinearMap.continuous.comp hBi).clm_apply (hf₀.comp hs)
    have heq (y : Fin 2 → ℝ) : torusPartial i (f t) (torusProj y) =
        covD (yAct S) (B t) i (f t) (torusProj y) -
          yAct S (B t (torusProj y) i) (f t (torusProj y)) := by
      rw [covD, add_sub_cancel_right]
    rw [show (fun y => torusPartial i (f t) (torusProj y)) = _ from funext heq]
    exact (hcov.comp hs).sub hact
  let e := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let F (a b : ℝ) := f t (torusProj (e.symm (a, b)))
  let D (i : Fin 2) (p : ℝ × ℝ) : ℝ →L[ℝ] Y :=
    ContinuousLinearMap.toSpanSingleton ℝ (torusPartial i (f t) (torusProj (e.symm p)))
  have hD (i : Fin 2) : Continuous (D i) :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ Y) (ContinuousLinearMap.id ℝ ℝ)).continuous.comp
      ((hpartial i).comp e.symm.continuous)
  have hline (p : ℝ × ℝ) (i : Fin 2) :
      HasDerivAt (fun s : ℝ => f t (torusProj (e.symm p + s • Pi.single i 1)))
        (torusPartial i (f t) (torusProj (e.symm p))) 0 := by
    simp only [covariantAnsatz_torusProj_add_single, torusPartial]
    exact ((hf [] (by decide)).2.2 (by decide) t ht (torusProj (e.symm p)) i).hasDerivAt
  have hfirst (p : ℝ × ℝ) : HasFDerivAt (fun a => F a p.2) (D 0 p) p.1 := by
    have heq (a : ℝ) : e.symm (a, p.2) = e.symm p + (a - p.1) • Pi.single 0 1 := by
      ext j
      fin_cases j <;> simp [e]
    have hd := (hline p 0).scomp_of_eq p.1 ((hasDerivAt_id p.1).sub_const p.1) (sub_self p.1).symm
    have hF : (fun a => F a p.2) =
        fun a => f t (torusProj (e.symm p + (a - p.1) • Pi.single 0 1)) :=
      funext fun a => congrArg (f t ∘ torusProj) (heq a)
    rw [hF]
    rw [one_smul] at hd
    exact hd.hasFDerivAt
  have hsecond (p : ℝ × ℝ) : HasFDerivAt (F p.1) (D 1 p) p.2 := by
    have heq (b : ℝ) : e.symm (p.1, b) = e.symm p + (b - p.2) • Pi.single 1 1 := by
      ext j
      fin_cases j <;> simp [e]
    have hd := (hline p 1).scomp_of_eq p.2 ((hasDerivAt_id p.2).sub_const p.2) (sub_self p.2).symm
    have hF : F p.1 = fun b => f t (torusProj (e.symm p + (b - p.2) • Pi.single 1 1)) :=
      funext fun b => congrArg (f t ∘ torusProj) (heq b)
    rw [hF]
    rw [one_smul] at hd
    exact hd.hasFDerivAt
  have hder (p : ℝ × ℝ) :
      HasFDerivAt (Function.uncurry F) ((D 0 p).coprod (D 1 p)) p :=
    (hasStrictFDerivAt_uncurry_coprod (f₁ := Function.curry (D 0))
      (f₂ := Function.curry (D 1)) (Eventually.of_forall hfirst) (Eventually.of_forall hsecond)
      (hD 0).continuousAt (hD 1).continuousAt).hasFDerivAt
  have hF : ContDiff ℝ 1 (Function.uncurry F) := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun p => (hder p).differentiableAt, ?_⟩
    simp only [show fderiv ℝ (Function.uncurry F) = fun p => (D 0 p).coprod (D 1 p)
      from funext fun p => (hder p).fderiv, ← ContinuousLinearMap.comp_fst_add_comp_snd]
    exact ((hD 0).clm_comp continuous_const).add ((hD 1).clm_comp continuous_const)
  have hLift := hF.comp e.contDiff
  change ContDiff ℝ 1 (fun ξ => f t (torusProj (e.symm (e ξ)))) at hLift
  simpa only [e.symm_apply_apply] using hLift

private theorem isParabolicC10On_linear_comp
    (S : YMHSetting n 𝔤 V) (L : Y →ₗ[ℝ] Y)
    (hL : ∀ (γ : S.G) (u u' : Y), IsYRepRelated S γ u u' →
      IsYRepRelated S γ (L u) (L u'))
    {T : ℝ} (B : ℝ → Torus2 → OneFormVal 𝔤) (g : ℝ → Torus2 → Y)
    (hg : IsParabolicC10On (yAct S) B T g) :
    IsParabolicC10On (yAct S) B T (fun t x => L (g t x)) ∧
      ∀ w : List (Option (Fin 2)), parabolicOrder w ≤ 10 →
        ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
          spaceTimeDerivativeWord (yAct S) B T (fun s y => L (g s y)) w t x =
            L (spaceTimeDerivativeWord (yAct S) B T g w t x) := by
  let A := L.toContinuousLinearMap
  let W := spaceTimeDerivativeWord (yAct S) B T g
  let W' := spaceTimeDerivativeWord (yAct S) B T (fun s y => L (g s y))
  have hword (w : List (Option (Fin 2))) (hw : parabolicOrder w ≤ 10) :
      ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2, W' w t x = L (W w t x) := by
    induction w with
    | nil => intros; rfl
    | cons a w ih =>
      intro t ht x
      cases a with
      | none =>
        have h8 : parabolicOrder w ≤ 8 := by
          simp only [parabolicOrder, List.map_cons, List.sum_cons, Option.elim_none] at hw ⊢
          omega
        have h10 : parabolicOrder w ≤ 10 := h8.trans (by decide)
        have heq : EqOn (fun s => W' w s x) (fun s => A (W w s x)) (Ioc 0 T) :=
          fun s hs => ih h10 s hs x
        have hd := (hg w h10).2.1 h8 t ht x
        have hu := uniqueDiffOn_Ioc 0 T t ht
        change derivWithin (fun s => W' w s x) (Ioc 0 T) t =
          A (derivWithin (fun s => W w s x) (Ioc 0 T) t)
        rw [derivWithin_congr heq (heq ht)]
        exact (A.hasFDerivAt.comp_hasDerivWithinAt t hd.hasDerivWithinAt).derivWithin hu
      | some i =>
        have h9 : parabolicOrder w ≤ 9 := by
          simp only [parabolicOrder, List.map_cons, List.sum_cons, Option.elim_some] at hw ⊢
          omega
        have h10 : parabolicOrder w ≤ 10 := h9.trans (by decide)
        have heq : W' w t = fun y => L (W w t y) := funext (ih h10 t ht)
        have hd := (hg w h10).2.2 h9 t ht x i
        have hp := (A.hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt).deriv
        change covD (yAct S) (B t) i (W' w t) x = L (covD (yAct S) (B t) i (W w t) x)
        rw [heq, covD, covD, torusPartial, torusPartial, map_add,
          yAct_commute_linear_of_rep S L hL]
        exact congrArg (fun u => u + L (yAct S (B t x i) (W w t x))) hp
  refine ⟨?_, hword⟩
  intro w hw
  obtain ⟨hc, ht', hx⟩ := hg w hw
  refine ⟨(A.continuous.comp_continuousOn hc).congr
    (fun p hp => hword w hw p.1 hp.1 p.2), ?_, ?_⟩
  · intro h8 t ht x
    exact (A.differentiableAt.comp_differentiableWithinAt t (ht' h8 t ht x)).congr
      (fun s hs => hword w hw s hs x) (hword w hw t ht x)
  · intro h9 t ht x i
    change DifferentiableAt ℝ (fun s : ℝ => W' w t
      (x + Pi.single i (s : AddCircle (2 * Real.pi)))) 0
    rw [show W' w t = fun y => A (W w t y) from funext (hword w hw t ht)]
    exact A.differentiableAt.comp 0 (hx h9 t ht x i)

private theorem timeRegLrENorm_clm_comp_le
    (A : Y →L[ℝ] Y) {C T a : ℝ} (hC : 0 < C) (hA : ∀ u : Y, ‖A u‖ ≤ C * ‖u‖)
    {r : ℝ≥0∞} {g : ℝ → Torus2 → Y} (ha : a < 0) (hg : timeRegLrENorm T a r g < ⊤) :
    timeRegLrENorm T a r (fun t x => A (g t x)) ≤
      ENNReal.ofReal C * timeRegLrENorm T a r g := by
  classical
  have hgGuard : AEStronglyMeasurable (Function.uncurry g)
      ((volume.restrict (Ioc 0 T)).prod volume) ∧
      ∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => g s x) (Ioc 0 T) := by
    by_contra h
    simp only [timeRegLrENorm, ite_eq_left ha, ite_eq_right h, lt_self_iff_false] at hg
  have hAGuard : AEStronglyMeasurable (Function.uncurry (fun t x => A (g t x)))
      ((volume.restrict (Ioc 0 T)).prod volume) ∧
      ∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => A (g s x)) (Ioc 0 T) :=
    ⟨A.continuous.comp_aestronglyMeasurable hgGuard.1,
      hgGuard.2.mono fun _ hx => A.integrable_comp hx⟩
  simp only [timeRegLrENorm, ite_eq_left ha, ite_eq_left hgGuard, ite_eq_left hAGuard]
  let G (t : ℝ) (x : Torus2) := ∫ s in (0 : ℝ)..t, g s x
  let H (t : ℝ) (x : Torus2) := ∫ s in (0 : ℝ)..t, A (g s x)
  have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : H t =ᵐ[volume] fun x => A (G t x) := by
    filter_upwards [hgGuard.2] with x hx
    exact A.intervalIntegral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
        (hx.mono_set (Ioc_subset_Ioc_right ht.2)))
  have hLp (F : Torus2 → Y) :
      eLpNorm (fun x => A (F x)) r volume ≤ ENNReal.ofReal C * eLpNorm F r volume := by
    by_cases hF : AEStronglyMeasurable F volume
    · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (A.continuous.comp_aestronglyMeasurable hF)
        (Eventually.of_forall fun x => hA (F x)) r
    · rw [eLpNorm_of_not_aestronglyMeasurable hF, ENNReal.mul_top (by simp [hC])]
      exact le_top
  change timeHolderLrENorm T (1 + a) r H ≤ ENNReal.ofReal C * timeHolderLrENorm T (1 + a) r G
  simp only [timeHolderLrENorm, mul_add, ENNReal.mul_iSup]
  refine add_le_add (iSup₂_le fun t ht => ?_) (iSup₂_le fun s hs => iSup₂_le fun t ht => ?_)
  · rw [eLpNorm_congr_ae (heq t ht)]
    exact le_iSup₂_of_le t ht (hLp (G t))
  · have ht' : t ∈ Icc (0 : ℝ) T := ⟨hs.1.trans ht.1.le, ht.2⟩
    have hdiff : H t - H s =ᵐ[volume] fun x => A ((G t - G s) x) := by
      filter_upwards [heq t ht', heq s hs] with x htx hsx
      simp only [Pi.sub_apply, map_sub, htx, hsx]
    rw [eLpNorm_congr_ae hdiff]
    refine le_iSup₂_of_le s hs (le_iSup₂_of_le t ht ?_)
    simpa only [div_eq_mul_inv, mul_assoc] using
      mul_le_mul_left (hLp (G t - G s)) (ENNReal.ofReal ((t - s) ^ (1 + a)))⁻¹

/-- Internal, TeX L10169–10174 and L10197–10200. Push an intertwiner through genuine
space-time words, then through the primitive and its spatial L^r norm. -/
theorem parabolic_and_timeReg_linear_of_rep
    (S : YMHSetting n 𝔤 V) (L : Y →ₗ[ℝ] Y)
    (hL : ∀ (γ : S.G) (u u' : Y), IsYRepRelated S γ u u' →
      IsYRepRelated S γ (L u) (L u')) :
    ∃ C : ℝ, 0 < C ∧ (∀ u : Y, ‖L u‖ ≤ C * ‖u‖) ∧
      ∀ {T : ℝ} (B : ℝ → Torus2 → OneFormVal 𝔤) (g : ℝ → Torus2 → Y),
        (IsParabolicC10On (yAct S) B T g →
          IsParabolicC10On (yAct S) B T (fun t x => L (g t x)) ∧
          ∀ w : List (Option (Fin 2)), parabolicOrder w ≤ 10 →
            ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
              spaceTimeDerivativeWord (yAct S) B T (fun s y => L (g s y)) w t x =
                L (spaceTimeDerivativeWord (yAct S) B T g w t x)) ∧
        ∀ {a : ℝ} {r : ℝ≥0∞}, -1 ≤ a → a < 0 → 1 ≤ r →
          timeRegLrENorm T a r g < ⊤ →
          timeRegLrENorm T a r (fun t x => L (g t x)) ≤
            ENNReal.ofReal C * timeRegLrENorm T a r g := by
  let A := L.toContinuousLinearMap
  let C := 1 + ‖A‖
  have hC : 0 < C := by dsimp [C]; positivity
  have hBound (u : Y) : ‖L u‖ ≤ C * ‖u‖ :=
    (A.le_opNorm u).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (norm_nonneg u))
  refine ⟨C, hC, hBound, fun {T} B g => ⟨isParabolicC10On_linear_comp S L hL B g, ?_⟩⟩
  intro a r _ ha _ hg
  exact timeRegLrENorm_clm_comp_le A hC hBound ha hg

/-- Internal, TeX L10231–10236. The covariant Leibniz rule on every positive time slice. -/
theorem covD_bilinear_eq_add_of_sliceC1
    (S : YMHSetting n 𝔤 V) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (hQ : IsYEquivariant S Q) {T : ℝ}
    (B : ℝ → Torus2 → OneFormVal 𝔤) (W g : ℝ → Torus2 → Y)
    (hW : schauderSliceC1 T W) (hg : schauderSliceC1 T g) (i : Fin 2) :
    ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      covD (yAct S) (B t) i (fun y => Q (W t y) (g t y)) x =
        Q (W t x) (covD (yAct S) (B t) i (g t) x) + Q (covD (yAct S) (B t) i (W t) x) (g t x) := by
  intro t ht x
  have hDiffW : Differentiable ℝ (W t ∘ torusProj) := (hW t ht).differentiable (by simp)
  have hDiffg : Differentiable ℝ (g t ∘ torusProj) := (hg t ht).differentiable (by simp)
  simpa only [LinearMap.toContinuousBilinearMap_apply, add_comm] using
    covD_bilin_apply (yAct S) (yAct S) (yAct S) Q.toContinuousBilinearMap
      (fun X u v => yAct_bilin_of_equivariant S Q hQ X u v) (B t) hDiffW hDiffg i x

end SliceAndLinear

end Proofs

end YangMillsGlobal
