/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Stochastic.TransportedFlatBandRows

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Dyadic summability of the transported flat covariance cutoff defect -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace YangMillsGlobal

open Classical in
/-- The numerical cutoff bound in L11133–11135 is summable on dyadic pairs.
On overlap the reciprocal tenth power is bounded by a product of two geometric sequences. -/
theorem summable_flatBandCutoffBound (C : ℝ) (hC : 0 ≤ C) :
    Summable (fun p : ℕ × ℕ =>
      if FlatBandOverlap ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2)
        then C / ((2 : ℝ) ^ p.2) ^ 10 else 0) := by
  let g (j : ℕ) := (((2 : ℝ) ^ j) ^ 5)⁻¹
  have hg0 (j : ℕ) : 0 ≤ g j := by dsimp [g]; positivity
  have hEq (j : ℕ) : g j = ((1 : ℝ) / 32) ^ j := by
    dsimp only [g]
    rw [← pow_mul, Nat.mul_comm j 5, pow_mul, ← inv_pow, ← one_div]
    norm_num
  have hg : Summable g := by
    exact (summable_geometric_of_lt_one (r := (1 : ℝ) / 32)
      (by norm_num) (by norm_num)).congr fun j => (hEq j).symm
  have hprod : Summable (fun p : ℕ × ℕ => g p.1 * g p.2) := by
    refine (summable_prod_of_nonneg (fun p => mul_nonneg (hg0 p.1) (hg0 p.2))).2 ?_
    refine ⟨fun j => hg.mul_left (g j), ?_⟩
    simpa only [tsum_mul_left] using hg.mul_right (∑' j : ℕ, g j)
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_)
    (hprod.mul_left (C * (16 : ℝ) ^ 5))
  · split <;> positivity
  · let M := (2 : ℝ) ^ p.1
    let N := (2 : ℝ) ^ p.2
    have hM : 0 < M := by dsimp [M]; positivity
    have hN : 0 < N := by dsimp [N]; positivity
    change (if FlatBandOverlap M N then C / N ^ 10 else 0) ≤
      C * 16 ^ 5 * ((M ^ 5)⁻¹ * (N ^ 5)⁻¹)
    by_cases h : FlatBandOverlap M N
    · rw [ite_eq_left h]
      have hMN : M ^ 5 * N ^ 5 ≤ 16 ^ 5 * N ^ 10 := calc
        _ ≤ (16 * N) ^ 5 * N ^ 5 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM.le h.2 5) (pow_nonneg hN.le _)
        _ = _ := by ring
      calc
        _ ≤ (C * 16 ^ 5) / (M ^ 5 * N ^ 5) := by
          apply (le_div_iff₀ (by positivity)).2
          rw [div_mul_eq_mul_div]
          apply (div_le_iff₀ (pow_pos hN _)).2
          calc
            _ ≤ C * (16 ^ 5 * N ^ 10) := mul_le_mul_of_nonneg_left hMN hC
            _ = _ := by ring
        _ = _ := by field_simp [hM.ne', hN.ne']
    · rw [ite_eq_right h]
      positivity

variable {𝔤 Y : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Ω → ℝ → TestDual Y}
  [IsProbabilityMeasure P]

/-- The actual transported flat-band covariance defects are summable over both dyadic
bands above the paper's low cutoff. Every pair uses the same family of same-noise rows. -/
theorem IsCylindricalWiener.exists_summable_transportedFlatBand_covarianceDefect
    (hW : IsCylindricalWiener 𝓕 P W)
    (act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ)) {c : ℝ} (hc : 0 < c)
    {ρ χ : ℝ → ℝ} {ψ : (Fin 2 → ℝ) → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : χ ∈ dyadicCutoffClass) (hψ : Continuous ψ) (hψ01 : ∀ z, ψ z ∈ Icc (0 : ℝ) 1)
    (hψone : ∀ z, ‖z‖ < c → ψ z = 1) {ε t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (x : Torus2) :
    ∃ R : ℕ → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
      (∀ j i, (R j i : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn
          (transportedFlatBandKernel act hSkew hB ρ χ ψ ε ((2 : ℝ) ^ j) t x) i 0 t) ∧
      ∀ u v : Y, Summable (fun p :
        {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j} × {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j} =>
          (∫ ω, inner ℝ u (hW.cylindricalVectorIntegral (R p.1) ω) *
            inner ℝ v (hW.cylindricalVectorIntegral (R p.2) ω) ∂P) -
          flatBandSigmaSq ρ χ ε ((2 : ℝ) ^ (p.1 : ℕ)) ((2 : ℝ) ^ (p.2 : ℕ)) t x *
            inner ℝ u v) := by
  classical
  choose R hR using fun j : ℕ =>
    exists_cylindricalClosureRows_transportedFlatBand act hSkew hB hρ hχ hψ.measurable
      hψ01 ε ((2 : ℝ) ^ j) t x
  obtain ⟨C, hC, hCov⟩ :=
    hW.exists_abs_transportedFlatBand_covariance_sub_sigmaSq_le act hSkew hB hc
  refine ⟨R, hR, fun u v => ?_⟩
  let J := {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}
  let embed : J × J → ℕ × ℕ := Prod.map Subtype.val Subtype.val
  have hEmbed : Function.Injective embed :=
    Subtype.val_injective.prodMap Subtype.val_injective
  have hSum := ((summable_flatBandCutoffBound C hC.le).comp_injective hEmbed).mul_right
    |inner ℝ u v|
  apply hSum.of_norm_bounded
  intro p
  rw [Real.norm_eq_abs]
  exact hCov hρ hχ hψ hψ01 hψone (one_le_pow₀ one_le_two) (one_le_pow₀ one_le_two)
    ht₀ ht₁ x (R p.1) (R p.2) u v (hR p.1) (hR p.2)

end YangMillsGlobal

end
