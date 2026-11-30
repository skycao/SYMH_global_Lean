/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.ActualRayCurvatureNorm

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel

/-! # Pointwise residual bounds for the actual localized transport parametrix -/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem centredCellLift_sub_mem_of_cutoff_support
    {χ : (Fin 2 → ℝ) → ℝ} (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    {y : Fin 2 → ℝ} {x : Torus2} (hs : centredCellLift y x - y ∈ tsupport χ) :
    let δ := centredCellLift y x - y
    (∀ i, |δ i| < Real.pi) ∧ torusProj (y + δ) = x := by
  intro δ
  refine ⟨fun i => ?_, ?_⟩
  · have hb : ‖δ‖ ≤ 1 / 10 := mem_closedBall_zero_iff.mp (hχ hs)
    calc
      |δ i| = ‖δ i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖δ‖ := norm_le_pi_norm δ i
      _ ≤ 1 / 10 := hb
      _ < Real.pi := by linarith [Real.pi_gt_three]
  · dsimp only [δ]
    rw [add_sub_cancel, torusProj_centredCellLift]

/-- Bound the main term of the actual localized parametrix residual
(TeX L5229–5242). The cutoff restricts the transport Laplacian to the plateau. -/
theorem norm_cutoffHeat_smul_covLap_localizedRayTransportField_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ} (hYM : IsYMFlowOn S (Icc s T) B)
    (y : Fin 2 → ℝ) {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s)) (e : E)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1)
    (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    {a f : ℝ → ℝ}
    (ha : IntervalIntegrable a volume s (s + lag))
    (hf : IntervalIntegrable f volume s (s + lag))
    (hf₂ : IntervalIntegrable (fun t => f t ^ 2) volume s (s + lag))
    (hTime : ∀ t ∈ Ioc s (s + lag), ∀ x j, ‖deriv (fun r => B r x) t j‖ ≤ a t)
    (hCurv : ∀ t ∈ Ioc s (s + lag), ∀ x i j, ‖curvature S (B t) x i j‖ ≤ f t)
    (x : Torus2) :
    let δ := centredCellLift y x - y
    let H := torusHeatKernel lag (x - torusProj y)
    let U := localizedRayTransportField act hSkew hYM.1.continuousOn ψ y lag e
    let d := ∑ i : Fin 2, |δ i|
    let A := ∫ t in s..(s + lag), a t
    let F := Real.sqrt (∫ t in s..(s + lag), f t ^ 2)
    ‖(H * χ δ) • covLap act (B (s + lag)) U x‖ ≤
      H * |χ δ| *
        ((6 * ‖act.toContinuousBilinearMap‖ ^ 2 * (A + d / Real.sqrt lag * F) ^ 2 +
          ‖act.toContinuousBilinearMap‖ * d * lag⁻¹ * A) * ‖e‖) := by
  intro δ H U d A F
  by_cases hχ₀ : χ δ = 0
  · simp [hχ₀]
  have hs : δ ∈ tsupport χ := subset_tsupport χ hχ₀
  obtain ⟨hδ, hx⟩ := centredCellLift_sub_mem_of_cutoff_support hχ hs
  have hBound := norm_covLap_localizedRayTransportField_le_time_curvature_majorants
    S act hSkew hBracket hYM y hlag e hδ (hψχ.filter_mono (nhds_le_nhdsSet hs))
    ha hf hf₂ hTime hCurv
  rw [hx] at hBound
  have hH : 0 ≤ H := (torusHeatKernel_pos hlag.1 _).le
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hH]
  exact mul_le_mul_of_nonneg_left hBound (mul_nonneg hH (abs_nonneg _))

/-- After the transport cancellation, the periodic image contribution to the
actual residual has the order-ten lag gain (TeX L5250–5257). -/
theorem exists_norm_cutoff_smul_periodicImage_covD_localizedRayTransportField_le :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
        (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
        (_hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
          (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
            (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
        {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ} (hYM : IsYMFlowOn S (Icc s T) B)
        (y : Fin 2 → ℝ) {lag : ℝ} (_hlag : lag ∈ Ioo 0 (T - s)) (_hlag₁ : lag ≤ 1) (e : E)
        {ψ χ : (Fin 2 → ℝ) → ℝ} (_hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1)
        (_hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
        {a f : ℝ → ℝ} (_ha₀ : ∀ t ∈ Icc s (s + lag), 0 ≤ a t)
        (_hf₀ : ∀ t ∈ Icc s (s + lag), 0 ≤ f t)
        (_ha : IntervalIntegrable a volume s (s + lag))
        (_hf : IntervalIntegrable f volume s (s + lag))
        (_hf₂ : IntervalIntegrable (fun t => f t ^ 2) volume s (s + lag))
        (_hTime : ∀ t ∈ Ioc s (s + lag), ∀ x j, ‖deriv (fun r => B r x) t j‖ ≤ a t)
        (_hCurv : ∀ t ∈ Ioc s (s + lag), ∀ x i j, ‖curvature S (B t) x i j‖ ≤ f t)
        (x : Torus2),
        let δ := centredCellLift y x - y
        let H := fun z => torusHeatKernel lag (z - torusProj y)
        let U := localizedRayTransportField act hSkew hYM.1.continuousOn ψ y lag e
        let d := ∑ i : Fin 2, |δ i|
        let A := ∫ t in s..(s + lag), a t
        let F := Real.sqrt (∫ t in s..(s + lag), f t ^ 2)
        ‖χ δ • ∑ j : Fin 2, (2 * torusPartial j H x + H x * (δ j / lag)) •
            covD act (B (s + lag)) j U x‖ ≤
          C * lag ^ 10 * H x *
            (‖act.toContinuousBilinearMap‖ * (A + d / Real.sqrt (3 * lag) * F) * ‖e‖) * |χ δ| := by
  obtain ⟨C, hC, hRem⟩ := norm_cutoff_smul_periodicImage_le (E := E)
  refine ⟨2 * C, by positivity, ?_⟩
  intro S act hSkew hBracket B s T hYM y lag hlag hlag₁ e ψ χ hψχ hχ a f ha₀ hf₀ ha hf hf₂ hTime
    hCurv x δ H U d A F
  by_cases hχ₀ : χ δ = 0
  · simp [hχ₀]
  have hs : δ ∈ tsupport χ := subset_tsupport χ hχ₀
  obtain ⟨hδ, hx⟩ := centredCellLift_sub_mem_of_cutoff_support hχ hs
  let Q := ‖act.toContinuousBilinearMap‖ * (A + d / Real.sqrt (3 * lag) * F) * ‖e‖
  have hD (j : Fin 2) : ‖covD act (B (s + lag)) j U x‖ ≤ Q := by
    have hBound := norm_covD_localizedRayTransportField_le_time_curvature_majorants
      S act hSkew hBracket hYM.1 y hlag j e hδ (hψχ.filter_mono (nhds_le_nhdsSet hs))
      ha₀ hf₀ ha hf hf₂ (fun t ht z => hTime t ht z j) (fun t ht z i => hCurv t ht z i j)
    rwa [hx] at hBound
  have hSum : (∑ j : Fin 2, ‖covD act (B (s + lag)) j U x‖) ≤ 2 * Q := by
    calc
      _ ≤ ∑ _j : Fin 2, Q := Finset.sum_le_sum fun j _ => hD j
      _ = _ := by simp
  have hH : 0 ≤ H x := (torusHeatKernel_pos hlag.1 _).le
  refine (hRem lag hlag.1 hlag₁ χ ((subset_tsupport χ).trans hχ) y x
    (fun j => covD act (B (s + lag)) j U x)).trans ?_
  calc
    _ ≤ C * lag ^ 10 * H x * (2 * Q) * |χ δ| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSum (by positivity)) (abs_nonneg _)
    _ = _ := by ring

end YangMillsGlobal

end
