/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.NearYMDecayCutoffModes

import YangMillsGlobal.Stochastic.NearYMDecay

/-! # The signed curvature Mehler trace bound -/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace YangMillsGlobal.Proofs

/-- The fixed-source torus integral of the cutoff Mehler curvature trace
has the negative contribution from a maximal positive mode, a bound on
the negative eigenmodes, and the Gaussian cutoff error (TeX L12758–12802).
The cutoff constants are uniform in the curvature operator and the basis. -/
theorem exists_uniform_neg_half_integral_torus_mehler_trace_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι]
    {χ : (Fin 2 → ℝ) → ℝ} (hχ : Continuous χ) (hχN : ∀ z, |χ z| ≤ 1)
    (hχs : ∀ z, χ z ≠ 0 → planeSq z ≤ (1 / 10 : ℝ) ^ 2)
    (hχ₁ : ∀ z, planeSq z ≤ (1 / 20 : ℝ) ^ 2 → χ z = 1) :
    ∃ c U₀ : ℝ, 0 < c ∧ 0 < U₀ ∧
      ∀ {T : E →ₗ[ℝ] E} (hT : ∀ u v : E, inner ℝ (T u) v = -inner ℝ u (T v))
        (e : OrthonormalBasis ι ℝ (OneFormVal E)) (y : Fin 2 → ℝ) {τ U : ℝ},
      let K := ‖T.toContinuousLinearMap‖
      0 < τ → τ ≤ U → U ≤ U₀ →
      -(1 / 2) * (∫ x : Torus2,
        let z := centredCellLift y x - y
        let A := χ z • stationaryMehlerF T hT τ z
        ∑ i, inner ℝ (A (e i)) (rotBlock T (A (e i)))) ≤
        -(1 / (4 * Real.pi)) * K ^ 2 * Real.exp (2 * K * τ) +
          (Module.finrank ℝ (OneFormVal E) : ℝ) * ((1 / (8 * Real.pi)) * (K ^ 2 + K / τ)) +
          (1 / 2) * (K * Real.exp (4 * K * τ) * Real.exp (-(c / U))) := by
  classical
  obtain ⟨c, U₀, hc, hU₀, hCut⟩ := exists_integral_cutoff_mehlerKernel_sq_error_le
    hχ hχN (show (0 : ℝ) < 1 / 20 by norm_num) hχ₁
  refine ⟨c, U₀, hc, hU₀, ?_⟩
  intro T hT e y τ U K hτ hτU hU
  rw [integral_torus_inner_stationaryMehlerF_rotBlock_eq_modes hT e y hχ hχN hχs hτ,
    Finset.mul_sum]
  let ν := rotEigVal T hT
  let J (l : ℝ) := ∫ z : Fin 2 → ℝ, χ z ^ 2 * mehlerKernel l τ z ^ 2
  let M (l : ℝ) := -(1 / 2) * (l * Real.exp (4 * l * τ) * J l)
  let C := (1 / (8 * Real.pi)) * (K ^ 2 + K / τ)
  let N := -(1 / (4 * Real.pi)) * K ^ 2 * Real.exp (2 * K * τ)
  let D := (1 / 2) * (K * Real.exp (4 * K * τ) * Real.exp (-(c / U)))
  change (∑ i, M (ν i)) ≤ N + (Module.finrank ℝ (OneFormVal E) : ℝ) * C + D
  have hK : 0 ≤ K := norm_nonneg _
  have hν (i : Fin (Module.finrank ℝ (OneFormVal E))) : |ν i| ≤ K :=
    abs_rotEigVal_le hT hK T.toContinuousLinearMap.le_opNorm i
  have hJ (l : ℝ) : 0 ≤ J l := integral_nonneg fun z => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hMode (i : Fin (Module.finrank ℝ (OneFormVal E))) : M (ν i) ≤ C := by
    by_cases hni : 0 ≤ ν i
    · exact (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
        (mul_nonneg (mul_nonneg hni (Real.exp_pos _).le) (hJ _))).trans hC
    · let l := -ν i
      have hl : 0 < l := neg_pos.mpr (lt_of_not_ge hni)
      have hlK : l ≤ K := by
        simpa only [l, abs_of_neg (lt_of_not_ge hni)] using hν i
      have hv : ν i = -l := by simp [l]
      have hEven : J (-l) = J l := by
        simp only [J, mehlerKernel, mehlerAmp_neg, mehlerRate_neg]
      have hDec := half_mul_exp_neg_integral_mehlerKernel_sq_le hl hτ
      calc
        _ = (1 / 2) * (l * Real.exp (-(4 * l * τ)) * J l) := by
          dsimp only [M]
          rw [hv, hEven, show 4 * -l * τ = -(4 * l * τ) by ring]
          ring
        _ ≤ (1 / 2) * (l * Real.exp (-(4 * l * τ)) *
            ∫ z : Fin 2 → ℝ, mehlerKernel l τ z ^ 2) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hCut l hτ hτU hU).1 (by positivity)) (by norm_num)
        _ ≤ (1 / (8 * Real.pi)) * (l ^ 2 + l / τ) := hDec
        _ ≤ C := by
          dsimp only [C]
          gcongr
  by_cases hn : 0 < K
  · obtain ⟨j, hj⟩ := exists_rotEigVal_eq_opNorm hT hn
    have hj' : ν j = K := hj
    have hNeg := neg_half_mul_exp_integral_mehlerKernel_sq_le hn hτ
    have hKcut := (hCut K hτ hτU hU).2
    have hWeight := mul_le_mul_of_nonneg_left hKcut
      (show 0 ≤ (1 / 2) * (K * Real.exp (4 * K * τ)) by positivity)
    have hjMode : M (ν j) ≤ N + D := by
      rw [hj']
      dsimp only [M, N, D, J]
      linarith only [hNeg, hWeight]
    let I := (Finset.univ : Finset (Fin (Module.finrank ℝ (OneFormVal E)))).erase j
    have hOther : (∑ i ∈ I, M (ν i)) ≤ (Module.finrank ℝ (OneFormVal E) : ℝ) * C := by
      calc
        _ ≤ ∑ _i ∈ I, C := Finset.sum_le_sum fun i _ => hMode i
        _ = (I.card : ℝ) * C := by simp
        _ ≤ _ := by
          have hCard : I.card ≤ Module.finrank ℝ (OneFormVal E) := by
            simpa only [Fintype.card_fin] using I.card_le_univ
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) hC
    calc
      _ = (∑ i ∈ I, M (ν i)) + M (ν j) :=
        (Finset.sum_erase_add _ _ (Finset.mem_univ j)).symm
      _ ≤ _ := by linarith only [hOther, hjMode]
  · have hK₀ : K = 0 := le_antisymm (le_of_not_gt hn) hK
    have hν₀ (i : Fin (Module.finrank ℝ (OneFormVal E))) : ν i = 0 :=
      abs_eq_zero.mp (le_antisymm ((hν i).trans_eq hK₀) (abs_nonneg _))
    simp [hν₀, hK₀, M, N, D, C]

/-- Specialization of the signed Mehler trace estimate to a fixed curvature operator. -/
theorem exists_neg_half_integral_torus_mehler_trace_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T : E →ₗ[ℝ] E} (hT : ∀ u v : E, inner ℝ (T u) v = -inner ℝ u (T v))
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (OneFormVal E))
    {χ : (Fin 2 → ℝ) → ℝ} (hχ : Continuous χ) (hχN : ∀ z, |χ z| ≤ 1)
    (hχs : ∀ z, χ z ≠ 0 → planeSq z ≤ (1 / 10 : ℝ) ^ 2)
    (hχ₁ : ∀ z, planeSq z ≤ (1 / 20 : ℝ) ^ 2 → χ z = 1) :
    let K := ‖T.toContinuousLinearMap‖
    ∃ c U₀ : ℝ, 0 < c ∧ 0 < U₀ ∧ ∀ (y : Fin 2 → ℝ) {τ U : ℝ},
      0 < τ → τ ≤ U → U ≤ U₀ →
      -(1 / 2) * (∫ x : Torus2,
        let z := centredCellLift y x - y
        let A := χ z • stationaryMehlerF T hT τ z
        ∑ i, inner ℝ (A (e i)) (rotBlock T (A (e i)))) ≤
        -(1 / (4 * Real.pi)) * K ^ 2 * Real.exp (2 * K * τ) +
          (Module.finrank ℝ (OneFormVal E) : ℝ) * ((1 / (8 * Real.pi)) * (K ^ 2 + K / τ)) +
          (1 / 2) * (K * Real.exp (4 * K * τ) * Real.exp (-(c / U))) := by
  obtain ⟨c, U₀, hc, hU₀, h⟩ :=
    exists_uniform_neg_half_integral_torus_mehler_trace_le (E := E) (ι := ι) hχ hχN hχs hχ₁
  exact ⟨c, U₀, hc, hU₀, h hT e⟩

end YangMillsGlobal.Proofs
