/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryMehlerDecayModes
public import YangMillsGlobal.Heat.StationaryMehlerRemainderTrace

import YangMillsGlobal.Heat.StationaryMehlerClosedSourceTransport
import YangMillsGlobal.Heat.StationaryMehlerInitialTrace
import YangMillsGlobal.Stochastic.NearYMDecay

/-! # Cutoff Mehler modes in the near–Yang–Mills curvature trace -/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace YangMillsGlobal.Proofs

private theorem continuous_mehlerKernel_plane (lam τ : ℝ) :
    Continuous (mehlerKernel lam τ) := by
  have h : Continuous planeSq := by unfold planeSq; fun_prop
  exact continuous_const.mul (Real.continuous_exp.comp ((continuous_const.mul h).neg))

private theorem integrable_mehlerKernel_sq_plane (lam : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun x : Fin 2 → ℝ => mehlerKernel lam τ x ^ 2) := by
  have hG := (integrable_exp_neg_mul_planeSq
    (show 0 < 1 / (2 * τ) by positivity)).const_mul ((1 / (4 * Real.pi * τ)) ^ 2)
  apply hG.mono' ((continuous_mehlerKernel_plane lam τ).pow 2).aestronglyMeasurable
  filter_upwards with x
  change ‖mehlerKernel lam τ x ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  rw [show 1 / (2 * τ) * planeSq x = planeSq x / (2 * τ) by ring]
  exact mehlerKernel_sq_le_gaussian lam hτ x

private theorem integrable_cutoff_mehlerKernel_sq_plane {χ : (Fin 2 → ℝ) → ℝ} (hχ : Continuous χ)
    (hχN : ∀ x, |χ x| ≤ 1) (lam : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun x : Fin 2 → ℝ => χ x ^ 2 * mehlerKernel lam τ x ^ 2) := by
  apply (integrable_mehlerKernel_sq_plane lam hτ).mono'
    ((hχ.pow 2).mul ((continuous_mehlerKernel_plane lam τ).pow 2)).aestronglyMeasurable
  filter_upwards with x
  change ‖χ x ^ 2 * mehlerKernel lam τ x ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one (χ x)).2 (hχN x))

/-- Removing the plane cutoff from a Mehler mode costs only the Gaussian
tail outside its plateau. -/
theorem exists_integral_cutoff_mehlerKernel_sq_error_le {χ : (Fin 2 → ℝ) → ℝ}
    (hχ : Continuous χ) (hχN : ∀ x, |χ x| ≤ 1) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hχ₁ : ∀ x, planeSq x ≤ r₀ ^ 2 → χ x = 1) :
    ∃ c U₀ : ℝ, 0 < c ∧ 0 < U₀ ∧ ∀ (lam : ℝ) {τ U : ℝ}, 0 < τ → τ ≤ U → U ≤ U₀ →
      (∫ x : Fin 2 → ℝ, χ x ^ 2 * mehlerKernel lam τ x ^ 2) ≤
        (∫ x : Fin 2 → ℝ, mehlerKernel lam τ x ^ 2) ∧
      (∫ x : Fin 2 → ℝ, mehlerKernel lam τ x ^ 2) -
        (∫ x : Fin 2 → ℝ, χ x ^ 2 * mehlerKernel lam τ x ^ 2) ≤ Real.exp (-(c / U)) := by
  obtain ⟨c, U₀, hc, hU₀, hTail⟩ := exists_setIntegral_mehlerKernel_sq_le_exp_neg_div hr₀
  refine ⟨c, U₀, hc, hU₀, ?_⟩
  intro lam τ U hτ hτU hU
  let f (x : Fin 2 → ℝ) := mehlerKernel lam τ x ^ 2
  let g (x : Fin 2 → ℝ) := χ x ^ 2 * f x
  let s := {x : Fin 2 → ℝ | r₀ ^ 2 ≤ planeSq x}
  have hsq : Continuous planeSq := by unfold planeSq; fun_prop
  have hs : MeasurableSet s := measurableSet_le measurable_const hsq.measurable
  have hf : Integrable f := integrable_mehlerKernel_sq_plane lam hτ
  have hg : Integrable g := integrable_cutoff_mehlerKernel_sq_plane hχ hχN lam hτ
  have hgf (x : Fin 2 → ℝ) : g x ≤ f x :=
    mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one (χ x)).2 (hχN x))
  refine ⟨integral_mono hg hf hgf, ?_⟩
  change (∫ x, f x) - ∫ x, g x ≤ _
  rw [← integral_sub hf hg]
  calc
    _ ≤ ∫ x, s.indicator f x := by
      apply integral_mono (hf.sub hg) (hf.indicator hs)
      intro x
      by_cases hx : x ∈ s
      · rw [indicator_of_mem hx]
        exact sub_le_self _ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      · have hχx := hχ₁ x (le_of_lt (lt_of_not_ge hx))
        rw [indicator_of_notMem hx]
        dsimp only [Pi.sub_apply, g]
        rw [hχx, one_pow, one_mul, sub_self]
    _ = ∫ x in s, f x := integral_indicator hs
    _ ≤ _ := hTail lam hτ hτU hU

/-- After integrating the actual cutoff kernel at a fixed source point,
the curvature trace separates into weighted plane integrals of the modes. -/
theorem integral_torus_inner_stationaryMehlerF_rotBlock_eq_modes
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T : E →ₗ[ℝ] E} (hT : ∀ u v : E, inner ℝ (T u) v = -inner ℝ u (T v))
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (OneFormVal E))
    (y : Fin 2 → ℝ) {χ : (Fin 2 → ℝ) → ℝ} (hχ : Continuous χ)
    (hχN : ∀ z, |χ z| ≤ 1)
    (hχs : ∀ z, χ z ≠ 0 → planeSq z ≤ (1 / 10 : ℝ) ^ 2)
    {τ : ℝ} (hτ : 0 < τ) :
    (∫ x : Torus2,
      let z := centredCellLift y x - y
      let A := χ z • stationaryMehlerF T hT τ z
      ∑ i, inner ℝ (A (e i)) (rotBlock T (A (e i)))) =
      ∑ i, rotEigVal T hT i * Real.exp (4 * rotEigVal T hT i * τ) *
        ∫ z : Fin 2 → ℝ, χ z ^ 2 * mehlerKernel (rotEigVal T hT i) τ z ^ 2 := by
  classical
  let ν := rotEigVal T hT
  let g (i : Fin (Module.finrank ℝ (OneFormVal E))) (z : Fin 2 → ℝ) :=
    ν i * Real.exp (4 * ν i * τ) * (χ z ^ 2 * mehlerKernel (ν i) τ z ^ 2)
  let f (z : Fin 2 → ℝ) := ∑ i, g i z
  have hg (i : Fin (Module.finrank ℝ (OneFormVal E))) : Continuous (g i) := by
    exact continuous_const.mul ((hχ.pow 2).mul ((continuous_mehlerKernel_plane (ν i) τ).pow 2))
  have hf : Continuous f := continuous_finsetSum _ fun i _ => hg i
  have hSupp : tsupport f ⊆ Metric.closedBall 0 (1 / 10) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro z hz
    have hcz : χ z ≠ 0 := by
      intro hcz
      exact hz (by simp [f, g, hcz])
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_sq_le_planeSq z, hχs z hcz, norm_nonneg z]
  calc
    _ = ∫ x : Torus2, f (centredCellLift y x - y) := by
      apply integral_congr_ae
      filter_upwards with x
      change (∑ i, _) = f (centredCellLift y x - y)
      rw [sum_inner_stationaryMehlerF_rotBlock_eq_modes hT e]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [g, ν]
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
      norm_num
      ring_nf
    _ = ∫ z, f z := integral_torus_comp_centredCellLift_sub y hf hSupp
    _ = _ := by
      dsimp only [f]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        exact integral_const_mul _ _
      · intro i _
        exact (integrable_cutoff_mehlerKernel_sq_plane hχ hχN (ν i) hτ).const_mul _

end YangMillsGlobal.Proofs
