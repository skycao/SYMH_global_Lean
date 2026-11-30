/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.ActualParametrixCutoffTransport
public import YangMillsGlobal.Heat.ActualParametrixResidual

import Mathlib.Tactic.Abel
import YangMillsGlobal.Heat.LocalizedRayTransport

/-! # The combined pointwise residual estimate for the localized parametrix -/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Bound the residual of the flat torus heat kernel times localized ray transport
by the annular cutoff, transport Laplacian, and periodic-image estimates
(TeX L5229–5265). The cutoff terms retain an arbitrary lag power. -/
theorem exists_hasDerivAt_actualLocalizedTransport_residual_norm_le
    (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C P : ℝ, 0 < C ∧ 0 ≤ P ∧
      ∀ (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
        (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
        (_hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
          (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
            (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
        {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ} (hYM : IsYMFlowOn S (Icc s T) B)
        (y : Fin 2 → ℝ) {lag : ℝ} (_hlag : lag ∈ Ioo 0 (T - s)) (_hlag₁ : lag ≤ 1) (e : E)
        {ψ χ : (Fin 2 → ℝ) → ℝ} (_hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
        {ρ : ℝ} (_hρ : ρ < Real.pi)
        (_hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
        (_hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1)
        (_hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (_hNear : ∀ δ, ‖δ‖ < c → χ δ = 1)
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
        let Φ : ℝ → Torus2 → E := fun r z =>
          (torusHeatKernel (r - s) (z - torusProj y) * cutoff z) •
            localizedRayTransportField act hSkew hYM.1.continuousOn ψ y (r - s) e z
        let displacement := ∑ i : Fin 2, |δ i|
        let A := ∫ t in s..(s + lag), a t
        let F := Real.sqrt (∫ t in s..(s + lag), f t ^ 2)
        let Q := ‖act.toContinuousBilinearMap‖ *
          (A + displacement / Real.sqrt (3 * lag) * F) * ‖e‖
        let D := ∑ j : Fin 2, |torusPartial j cutoff x|
        let cutoffBound := C * lag ^ k * Real.exp (-‖x - torusProj y‖ ^ 2 / (16 * lag)) *
          ((2 * D + |flatLap cutoff x|) * ‖e‖ + 2 * D * Q)
        let lapBound := H x * |χ δ| *
          ((6 * ‖act.toContinuousBilinearMap‖ ^ 2 *
            (A + displacement / Real.sqrt lag * F) ^ 2 +
            ‖act.toContinuousBilinearMap‖ * displacement * lag⁻¹ * A) * ‖e‖)
        let imageBound := P * lag ^ 10 * H x * Q * |χ δ|
        ∃ derivValue, HasDerivAt (fun r => Φ r x) derivValue (s + lag) ∧
          ‖derivValue - covLap act (B (s + lag)) (Φ (s + lag)) x‖ ≤
            cutoffBound + lapBound + imageBound := by
  obtain ⟨C, hC, hCutoff⟩ := exists_norm_parametrix_cutoffDerivative_residual_le
    (𝔤 := 𝔤) (V := V) (E := E) (n := n) k hc
  obtain ⟨P, hP, hImage⟩ :=
    exists_norm_cutoff_smul_periodicImage_covD_localizedRayTransportField_le
      (𝔤 := 𝔤) (V := V) (E := E) (n := n)
  refine ⟨C, P, hC, hP, ?_⟩
  intro S act hSkew hBracket B s T hYM y lag hlag hlag₁ e ψ χ hψ ρ hρ hψρ hψχ
    hχs hNear hχ a f ha₀ hf₀ ha hf hf₂ hTime hCurv x δ cutoff H Φ displacement A F Q D
    cutoffBound lapBound imageBound
  obtain ⟨derivValue, hDerivative, hResidual⟩ :=
    exists_hasDerivAt_actualLocalizedTransport_residual act hSkew hYM.1 y hlag e
      hψ hρ hψρ hψχ hχs hχ x
  refine ⟨derivValue, hDerivative, ?_⟩
  let U := localizedRayTransportField act hSkew hYM.1.continuousOn ψ y lag e
  let cutoffTerm : E :=
    (∑ j : Fin 2, (2 * torusPartial j H x * torusPartial j cutoff x) • U x) +
      (H x * flatLap cutoff x) • U x +
      ∑ j : Fin 2, (2 * H x * torusPartial j cutoff x) • covD act (B (s + lag)) j U x
  let lapTerm : E := (H x * χ δ) • covLap act (B (s + lag)) U x
  let imageTerm : E := χ δ • ∑ j : Fin 2,
    (2 * torusPartial j H x + H x * (δ j / lag)) • covD act (B (s + lag)) j U x
  have hCut : ‖cutoffTerm‖ ≤ cutoffBound :=
    hCutoff S act hSkew hBracket hYM y hlag hlag₁ e hψχ hNear hχ
      ha₀ hf₀ ha hf hf₂ hTime hCurv x
  have hLap : ‖lapTerm‖ ≤ lapBound :=
    norm_cutoffHeat_smul_covLap_localizedRayTransportField_le S act hSkew hBracket
      hYM y hlag e hψχ hχ ha hf hf₂ hTime hCurv x
  have hImg : ‖imageTerm‖ ≤ imageBound :=
    hImage S act hSkew hBracket hYM y hlag hlag₁ e hψχ hχ
      ha₀ hf₀ ha hf hf₂ hTime hCurv x
  have hEquality :
      derivValue - covLap act (B (s + lag)) (Φ (s + lag)) x =
        -(cutoffTerm + lapTerm + imageTerm) := by
    calc
      _ = -(∑ j : Fin 2, (2 * torusPartial j H x * torusPartial j cutoff x) • U x) -
          (H x * flatLap cutoff x) • U x - lapTerm -
          ∑ j : Fin 2,
            (2 * H x * torusPartial j cutoff x +
              χ δ * (2 * torusPartial j H x + H x * (δ j / lag))) •
              covD act (B (s + lag)) j U x := by
        simpa only [Φ, H, cutoff, U, δ, lapTerm, add_sub_cancel_left, Pi.smul_apply,
          smul_eq_mul, div_eq_inv_mul] using hResidual
      _ = _ := by
        simp only [cutoffTerm, imageTerm, add_smul, mul_smul, Finset.sum_add_distrib,
          Finset.smul_sum]
        abel
  rw [hEquality, norm_neg]
  calc
    _ ≤ ‖cutoffTerm + lapTerm‖ + ‖imageTerm‖ := norm_add_le _ _
    _ ≤ cutoffBound + lapBound + imageBound :=
      add_le_add ((norm_add_le _ _).trans (add_le_add hCut hLap)) hImg

end YangMillsGlobal

end
