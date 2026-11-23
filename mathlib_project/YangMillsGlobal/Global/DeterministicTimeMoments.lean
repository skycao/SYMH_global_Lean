module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Conditional bounds for early restart endpoints

This file proves the inverse-time tail bound (L15561–15582 of `Yang-Mills_Global.tex`)
using Cauchy–Schwarz, Jensen's inequality and conditional linearity. The inputs are
positive step lengths and conditional moments of their inverses.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators MeasureTheory

namespace YangMillsGlobal

/-- A short sum of positive time steps forces a large mean inverse moment. -/
theorem rpow_div_le_mean_inverse_time_steps_of_sum_le {m : ℕ} (hm : 0 < m)
    {T p : ℝ} (hT : 0 < T) (hp : 1 ≤ p) {τ : Fin m → ℝ} (hτ : ∀ j, 0 < τ j)
    (hshort : (∑ j, τ j) ≤ T) :
    ((m : ℝ) / T) ^ p ≤ (∑ j, (τ j)⁻¹ ^ p) / m := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hsum : 0 < ∑ j, τ j := Finset.sum_pos (fun j _ => hτ j) Finset.univ_nonempty
  have hinv : 0 ≤ ∑ j, (τ j)⁻¹ := Finset.sum_nonneg fun j _ => (inv_pos.mpr (hτ j)).le
  have hcs : (m : ℝ) ^ 2 / (∑ j, τ j) ≤ ∑ j, (τ j)⁻¹ := by
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_one,
      one_pow, one_div] using
      (Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun _ : Fin m => (1 : ℝ))
        (g := τ) (fun j _ => hτ j))
  have hmean : (m : ℝ) / T ≤ (∑ j, (τ j)⁻¹) / m := by
    apply (div_le_div_iff₀ hT hm').mpr
    rw [← pow_two]
    exact ((div_le_iff₀ hsum).mp hcs).trans (mul_le_mul_of_nonneg_left hshort hinv)
  have hmass : ∑ _ : Fin m, (m : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
      mul_inv_cancel₀ hm'.ne']
  have hJ := (convexOn_rpow hp).map_sum_le (t := Finset.univ)
    (w := fun _ : Fin m => (m : ℝ)⁻¹) (p := fun j => (τ j)⁻¹)
    (fun _ _ => inv_nonneg.mpr hm'.le) hmass (fun j _ => (inv_pos.mpr (hτ j)).le)
  refine (Real.rpow_le_rpow (div_nonneg hm'.le hT.le) hmean (zero_le_one.trans hp)).trans ?_
  simp only [smul_eq_mul, ← Finset.mul_sum] at hJ
  simpa only [div_eq_inv_mul] using hJ

/-- Conditional probability that the `m`-th endpoint is reached by `T`, from
a common conditional inverse-step moment bound. This is the probabilistic
part of the inverse-time tail estimate, with `Q` kept as a random bound. -/
theorem condExp_indicator_early_endpoint_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (𝓖 : MeasurableSpace Ω)
    {m : ℕ} (hm : 0 < m) {T p : ℝ} (hT : 0 < T) (hp : 1 ≤ p)
    (τ : Fin m → Ω → ℝ) (hτ : ∀ᵐ ω ∂P, ∀ i, 0 < τ i ω)
    (hτm : ∀ i, Measurable[mΩ, borel ℝ] (τ i))
    (hInt : ∀ i, Integrable (fun ω => (τ i ω)⁻¹ ^ p) P) {Q : Ω → ℝ}
    (hQ : ∀ i, P[(fun ω => (τ i ω)⁻¹ ^ p) | 𝓖] ≤ᵐ[P] Q) :
    P[({ω | (∑ i, τ i ω) ≤ T} : Set Ω).indicator (fun _ => (1 : ℝ)) | 𝓖] ≤ᵐ[P]
      fun ω => (T / m) ^ p * Q ω := by
  classical
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  let E : Set Ω := {ω | (∑ i, τ i ω) ≤ T}
  let f (i : Fin m) (ω : Ω) := (τ i ω)⁻¹ ^ p
  let c : ℝ := (T / m) ^ p / m
  have hc : 0 ≤ c := by positivity
  have hE : MeasurableSet[mΩ] E := measurableSet_le
    (Finset.measurable_sum Finset.univ fun i _ => hτm i) measurable_const
  have hsumInt : Integrable (∑ i, f i) P := integrable_finsetSum' _ (fun i _ => hInt i)
  have hscaledInt : Integrable (c • ∑ i, f i) P := hsumInt.smul c
  have hpoint : E.indicator (fun _ => (1 : ℝ)) ≤ᵐ[P] c • ∑ i, f i := by
    filter_upwards [hτ] with ω hω
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    by_cases he : ω ∈ E
    · rw [indicator_of_mem he]
      have hstep := rpow_div_le_mean_inverse_time_steps_of_sum_le hm hT hp hω he
      have hprod : ((m : ℝ) / T) * (T / m) = 1 := by
        field_simp [hT.ne', hm'.ne']
      calc
        1 = ((m : ℝ) / T) ^ p * (T / m) ^ p := by
          rw [← Real.mul_rpow (by positivity) (by positivity), hprod, Real.one_rpow]
        _ ≤ ((∑ i, f i ω) / m) * (T / m) ^ p :=
          mul_le_mul_of_nonneg_right hstep (by positivity)
        _ = c * ∑ i, f i ω := by dsimp [c]; ring
    · rw [indicator_of_notMem he]
      exact mul_nonneg hc (Finset.sum_nonneg fun i _ =>
        Real.rpow_nonneg (inv_nonneg.mpr (hω i).le) p)
  have hEInt : Integrable (E.indicator (fun _ => (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hE
  have hmono := condExp_mono (μ := P) (m := 𝓖) hEInt hscaledInt hpoint
  have hscale := condExp_smul c (∑ i, f i) 𝓖 (μ := P)
  have hsplit := condExp_finsetSum (μ := P) (s := Finset.univ) (f := f) (fun i _ => hInt i) 𝓖
  have hQall : ∀ᵐ ω ∂P, ∀ i, P[f i | 𝓖] ω ≤ Q ω := ae_all_iff.mpr hQ
  filter_upwards [hmono, hscale, hsplit, hQall] with ω hω h₁ h₂ hQω
  calc
    P[E.indicator (fun _ => (1 : ℝ)) | 𝓖] ω ≤ P[c • ∑ i, f i | 𝓖] ω := hω
    _ = c * ∑ i, P[f i | 𝓖] ω := by rw [h₁, Pi.smul_apply, h₂, Finset.sum_apply, smul_eq_mul]
    _ ≤ c * ((m : ℝ) * Q ω) := by
      apply mul_le_mul_of_nonneg_left _ hc
      simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] using
        Finset.sum_le_sum (s := Finset.univ) (fun i _ => hQω i)
    _ = (T / m) ^ p * Q ω := by
      dsimp [c]
      rw [← mul_assoc, div_mul_cancel₀ _ hm'.ne']

end YangMillsGlobal

end
