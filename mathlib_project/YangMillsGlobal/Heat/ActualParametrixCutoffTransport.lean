/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.ActualParametrixCutoff
public import YangMillsGlobal.Heat.ActualRayCurvatureNorm

import Mathlib.Tactic.Ring
import YangMillsGlobal.Heat.TransportInverse

/-! # Vector bounds for the cutoff terms in the actual parametrix residual -/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The three terms in the localized transport residual where a derivative
falls on the spatial cutoff have an arbitrary natural lag power and retain
the Gaussian in the intrinsic distance (TeX L5257–5265). -/
theorem exists_norm_parametrix_cutoffDerivative_residual_le
    (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
        (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
        (_hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
          (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
            (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
        {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ} (hYM : IsYMFlowOn S (Icc s T) B)
        (y : Fin 2 → ℝ) {lag : ℝ} (_hlag : lag ∈ Ioo 0 (T - s)) (_hlag₁ : lag ≤ 1) (e : E)
        {ψ χ : (Fin 2 → ℝ) → ℝ} (_hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1)
        (_hNear : ∀ δ, ‖δ‖ < c → χ δ = 1)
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
        let cutoff : Torus2 → ℝ := fun z => χ (centredCellLift y z - y)
        let H : Torus2 → ℝ := fun z => torusHeatKernel lag (z - torusProj y)
        let U := localizedRayTransportField act hSkew hYM.1.continuousOn ψ y lag e
        let M := C * lag ^ k * Real.exp (-‖x - torusProj y‖ ^ 2 / (16 * lag))
        let A := ∫ t in s..(s + lag), a t
        let F := Real.sqrt (∫ t in s..(s + lag), f t ^ 2)
        let Q := ‖act.toContinuousBilinearMap‖ *
          (A + (∑ i : Fin 2, |δ i|) / Real.sqrt (3 * lag) * F) * ‖e‖
        let D := ∑ j : Fin 2, |torusPartial j cutoff x|
        ‖(∑ j : Fin 2, (2 * torusPartial j H x * torusPartial j cutoff x) • U x) +
            (H x * flatLap cutoff x) • U x +
            ∑ j : Fin 2, (2 * H x * torusPartial j cutoff x) • covD act (B (s + lag)) j U x‖ ≤
          M * ((2 * D + |flatLap cutoff x|) * ‖e‖ + 2 * D * Q) := by
  obtain ⟨C, hC, hcoef⟩ := exists_abs_parametrix_cutoffDerivative_coefficients_le k hc
  refine ⟨C, hC, ?_⟩
  intro S act hSkew hBracket B s T hYM y lag hlag hlag₁ e ψ χ hψχ hNear hχ a f
    ha₀ hf₀ ha hf hf₂ hTime hCurv x δ cutoff H U M A F Q D
  obtain ⟨hHeatGrad, hHeat, hHeatLap⟩ := hcoef hlag.1 hlag₁ y hNear hχ x
  have hSupport := centredCellLift_sub_mem_tsupport_of_ne_zero_cutoffDerivatives y hχ x
  have hM : 0 ≤ M :=
    mul_nonneg (mul_nonneg hC.le (pow_nonneg hlag.1.le k)) (Real.exp_nonneg _)
  have hU (hs : δ ∈ tsupport χ) : ‖U x‖ = ‖e‖ := by
    have hψ := (hψχ.filter_mono (nhds_le_nhdsSet hs)).self_of_nhds
    change ‖ψ δ • transportAlongRay act hSkew hYM.1.continuousOn y lag δ 1 e‖ = ‖e‖
    rw [hψ, one_smul]
    exact norm_transportAlongRay_apply act hSkew hYM.1.continuousOn y δ
      (Ioo_subset_Icc_self hlag) ⟨zero_le_one, le_rfl⟩ e
  have hD (j : Fin 2) (hj : torusPartial j cutoff x ≠ 0) :
      ‖covD act (B (s + lag)) j U x‖ ≤ Q := by
    obtain ⟨hs, hδ, hx⟩ := hSupport (Or.inl ⟨j, hj⟩)
    have hb := norm_covD_localizedRayTransportField_le_time_curvature_majorants
      S act hSkew hBracket hYM.1 y hlag j e hδ (hψχ.filter_mono (nhds_le_nhdsSet hs))
      ha₀ hf₀ ha hf hf₂ (fun t ht z => hTime t ht z j) (fun t ht z i => hCurv t ht z i j)
    rwa [hx] at hb
  have hFirst (j : Fin 2) :
      ‖(2 * torusPartial j H x * torusPartial j cutoff x) • U x‖ ≤
        (2 * M) * |torusPartial j cutoff x| * ‖e‖ := by
    by_cases hj : torusPartial j cutoff x = 0
    · simp [hj]
    have hs := (hSupport (Or.inl ⟨j, hj⟩)).1
    rw [mul_assoc, mul_smul, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)),
      norm_smul, Real.norm_eq_abs, hU hs]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hHeatGrad j) (norm_nonneg e)) (by norm_num)).trans_eq (by ring)
  have hLap :
      ‖(H x * flatLap cutoff x) • U x‖ ≤ M * |flatLap cutoff x| * ‖e‖ := by
    by_cases hl : flatLap cutoff x = 0
    · simp [hl]
    have hs := (hSupport (Or.inr hl)).1
    rw [norm_smul, Real.norm_eq_abs, hU hs]
    exact mul_le_mul_of_nonneg_right hHeatLap (norm_nonneg e)
  have hLast (j : Fin 2) :
      ‖(2 * H x * torusPartial j cutoff x) • covD act (B (s + lag)) j U x‖ ≤
        (2 * M) * |torusPartial j cutoff x| * Q := by
    by_cases hj : torusPartial j cutoff x = 0
    · simp [hj]
    rw [mul_assoc, mul_smul, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)),
      norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (hHeat j) (hD j hj) (norm_nonneg _)
      (mul_nonneg hM (abs_nonneg _))) (by norm_num)).trans_eq (by ring)
  have hFirstSum := (norm_sum_le (s := Finset.univ) _).trans
    (Finset.sum_le_sum (fun j _ => hFirst j))
  have hLastSum := (norm_sum_le (s := Finset.univ) _).trans
    (Finset.sum_le_sum (fun j _ => hLast j))
  rw [← Finset.sum_mul, ← Finset.mul_sum] at hFirstSum hLastSum
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  exact (add_le_add (add_le_add hFirstSum hLap) hLastSum).trans_eq (by dsimp only [D]; ring)

end YangMillsGlobal

end
